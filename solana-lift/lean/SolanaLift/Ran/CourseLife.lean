-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CourseRun
import SolanaLift.Ran.CleanCareful
import SolanaLift.Ran.Input
import SolanaLift.Ran.Output

/-!
# One run of the program is one step of its life

`course_life`: after a run of the emitted file, which the specification carried out with success, there is one more run in the program's life (`Vault.Life.ran`), and the accounts there are afterwards are those of the transaction's table.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.Kit SolanaLift.Vault.Crossing SolanaLift.Vault.Life
open SolanaLift.Refine (idxOf)

set_option autoImplicit false

section
variable {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}

/-- The version of the emitted file. -/
theorem built_v3 {fs : List Stm} {o : Assembled} (h : buildOf fs = .ok o) : o.prog.version = .v3 := (buildOf_loaded h).version

/-- The run, from its outcome. -/
structure Went (x : Event) (s' : Svm.VmState) (e' : Svm.InvokeCtx) : Prop where
  older : x.course.Older
  ran : x.course.out = ⟨.ok (), s', e'⟩
  zero : s'.getReg 0 = 0
  keys : x.course.done.txn.keys = x.course.table.keys
  size : x.course.done.txn.accounts.size = x.course.table.accounts.size
  given_ : ∀ A : Nat → Nat, One s'.mem → (inputOf_ s'.mem).size = x.course.sr.buffer.size → (∀ i, i < x.course.instr.accounts.size → (x.course.sr.metas.getD i default).vmKeyAddr = A i + 8) →
    ∀ i a, i < x.course.instr.accounts.size → x.course.done.txn.accounts[idxOf x.course.instr i]? = some a → ShowsA ⟨guest s'.mem, A i⟩ a
  rest : ∀ k, (∀ i, i < x.course.instr.accounts.size → idxOf x.course.instr i ≠ k) → x.course.done.txn.accounts[k]? = x.course.table.accounts[k]?

theorem went {x : Event} (v3 : out.prog.version = .v3) (fc : Fair out Q I Vs x) (set : x.course.Set) (ok : x.course.done.result = .ok ()) : ∃ s' e', Went x s' e' := by
  obtain ⟨-, -, -, -, -, big, -⟩ := bpf_back set.laid ok
  have o := older fc set big v3
  obtain ⟨s', e', h1, h2, -, h3, h4, h5, h6⟩ := written x.course o fc.clean rfl ok
  exact ⟨s', e', o, h1, h2, h3, h4, h5, h6⟩

theorem idx_there {c : Course} (l : c.Clean) {i : Nat} (hi : i < c.instr.accounts.size) : ∃ k a, c.table.keys[idxOf c.instr i]? = some k ∧ c.table.accounts[idxOf c.instr i]? = some a := by
  obtain ⟨a, k, ha, hk, -⟩ := account_there l hi
  exact ⟨k, a, hk, ha⟩

/-- The account of the table at one of the instruction's addresses. -/
theorem look_at {c : Course} (l : c.Clean) {T : Svm.TxnCtx} (hT : T.keys = c.table.keys) {B : Svm.Pubkey → Svm.Account} {j : Nat} {k : Svm.Pubkey} (hk : c.table.keys[j]? = some k) {a : Svm.Account} (ha : T.accounts[j]? = some a) : look T B k = a := by
  unfold look
  rw [hT]
  cases hi : c.table.keys.findIdx? (· = k) with
  | none =>
    have := Array.findIdx?_eq_none_iff.1 hi k (Array.mem_of_getElem? hk)
    simp at this
  | some i =>
    obtain ⟨b, e, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
    obtain rfl := l.once i j k (by rw [Array.getElem?_eq_getElem b, of_decide_eq_true e]) hk
    dsimp only
    rw [ha]; rfl

/-- What the program left, at an address that it was given and at one that it was not. -/
theorem leaves_at {c : Course} (l : c.Clean) {W : World} {g : Sbpf.GuestMem} {i : Nat} (hi : i < c.instr.accounts.size) {k : Svm.Pubkey} (hk : c.table.keys[idxOf c.instr i]? = some k)
    (one : ∀ i j, i < c.instr.accounts.size → j < c.instr.accounts.size → idxOf c.instr i = idxOf c.instr j → c.placeOf i = c.placeOf j) : c.leaves W g (dgK k) = ⟨g, c.placeOf i⟩ := by
  have h : ∃ i, i < c.instr.accounts.size ∧ c.table.keys[idxOf c.instr i]? = some (keyOfDg (dgK k)) := ⟨i, hi, by rw [keyOf_dgK]; exact hk⟩
  unfold Course.leaves
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  rw [one _ i h1 hi (l.once _ _ k (h2.trans (congrArg some (keyOf_dgK k))) hk)]

theorem leaves_not {c : Course} {W : World} {g : Sbpf.GuestMem} {d : Dg} (h : ∀ i k, i < c.instr.accounts.size → c.table.keys[idxOf c.instr i]? = some k → d ≠ dgK k) : c.leaves W g d = W d := by
  unfold Course.leaves
  rw [dif_neg]
  rintro ⟨i, hi, hk⟩
  exact h i _ hi hk (dgK_keyOf d).symm

/-- On the emitted custody image the static proof supplies the invocation
invariants for the successful SVM run. Other images can supply a replay
of their own invocation inputs. Neither argument assumes a callee result
different from the one recorded by the SVM. -/
theorem Fair.careful {x : Event} (fc : Fair out Q I Vs x) (o : x.course.Older)
    (ok : x.course.done.result = .ok ()) : x.course.Careful := by
  rcases fc.invocations with image | checked
  · exact clean_careful (out := out) ⟨image, o, fc.clean, fc.file, fc.alike, fc.hashed,
      fc.tokenSteady, fc.preflight, fc.returns, fc.clock.1, fc.rent.1⟩ fc.tokens ok
  · exact (Course.inspect_iff o fc.clean fc.hashed).mp checked

#assert_std_axioms Fair.careful

/-- **One more run.** -/
theorem course_life_v3 (x : Event) (v3 : out.prog.version = .v3) (fitB : Fit x.bank) (fc : Fair out Q I Vs x) (set : x.course.Set) (own : x.course.table.programKey? x.course.instr = some I) (ok : x.course.done.result = .ok ()) {rs : List Past_} {clock : Nat}
    (was : Life anyDay keccak Q (dgK I) Vs out rs clock (worldOf (look x.course.table x.bank))) (on : clock ≤ x.course.clock.slot) :
    Life anyDay keccak Q (dgK I) Vs out (x.past :: rs) x.course.clock.slot x.past.after ∧ ShowsW x.past.after (look x.course.done.txn x.bank) := by
  obtain ⟨s', e', w⟩ := went v3 fc set ok
  have o := w.older
  have l := fc.clean
  obtain ⟨pk, B⟩ := x.course.buffer_is o l
  obtain ⟨one, buf, one', size', vm, k, v, En, hm, acc, hv⟩ := course_run fc o (by rw [B.regions]; simp [Cpi.flatRegions, Refine.wholeRegion]) w.ran w.zero
  have T := x.course.tidy
  -- The places, without a walk.
  have F0 := found_at B o l (guest_flat one) (by rw [← buf]; exact guest_holds one) (start_roomy o)
  have a5 : ∀ i, i < x.course.instr.accounts.size → x.course.placeOf i = input + placeOf x.course.table x.course.instr i := fun i hi => by
    have := (F0.metas i hi).1
    unfold Course.placeOf; rw [this]; rfl
  have same : ∀ i j, i < x.course.instr.accounts.size → j < x.course.instr.accounts.size → idxOf x.course.instr i = idxOf x.course.instr j → x.course.placeOf i = x.course.placeOf j := fun i j hi hj e => by
    rw [a5 i hi, a5 j hj]; exact (F0.one i j hi hj).2 e
  have hp : x.past.after = x.course.leaves (worldOf (look x.course.table x.bank)) (guest s'.mem) := by
    show x.course.leaves _ (guest x.course.out.vm.mem) = _; rw [w.ran]
  have fit : Fit (look x.course.table x.bank) := fun k => by
    unfold look
    cases x.course.table.keys.findIdx? (· = k) with
    | none => exact fitB k
    | some i =>
      dsimp only
      cases hx : x.course.table.accounts[i]? with
      | none => exact fitB k
      | some a => exact l.fits i a hx
  have shB := worldOf_shows fit
  -- Afterwards every account is shown.
  have after : ShowsW x.past.after (look x.course.done.txn x.bank) := by
    rw [hp]
    have each : ∀ k, Sound (x.course.leaves (worldOf (look x.course.table x.bank)) (guest s'.mem) (dgK k)) ∧ ShowsA (x.course.leaves (worldOf (look x.course.table x.bank)) (guest s'.mem) (dgK k)) (look x.course.done.txn x.bank k) := fun k => by
      by_cases h : ∃ i, i < x.course.instr.accounts.size ∧ x.course.table.keys[idxOf x.course.instr i]? = some k
      · obtain ⟨i, hi, hk⟩ := h
        rw [leaves_at l hi hk same]
        obtain ⟨-, a0, -, ha0⟩ := idx_there l hi
        have lt : idxOf x.course.instr i < x.course.done.txn.accounts.size := by rw [w.size]; exact (Array.getElem?_eq_some_iff.1 ha0).1
        have ha := Array.getElem?_eq_getElem lt
        rw [look_at l w.keys hk ha]
        refine ⟨⟨guest_flat one', ?_, ?_⟩, w.given_ x.course.placeOf one' size' (fun i hi => ?_) i _ hi ha⟩
        · show input ≤ x.course.placeOf i; rw [a5 i hi]; exact (F0.low i hi).1
        · show x.course.placeOf i < _; rw [a5 i hi]; exact (F0.low i hi).2
        · rw [a5 i hi]; exact (F0.metas i hi).1
      · rw [leaves_not fun i k' hi hk e => h ⟨i, hi, by rw [dgK_inj e]; exact hk⟩]
        refine ⟨shB.sound _, ?_⟩
        have : look x.course.done.txn x.bank k = look x.course.table x.bank k := by
          unfold look
          rw [w.keys]
          cases hi : x.course.table.keys.findIdx? (· = k) with
          | none => rfl
          | some j =>
            obtain ⟨b, e, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
            dsimp only
            rw [w.rest j fun i hi c => h ⟨i, hi, by rw [c, Array.getElem?_eq_getElem b, of_decide_eq_true e]⟩]
        rw [this]; exact shB.shows_ k
    exact ⟨fun d => by rw [← dgK_keyOf d]; exact (each _).1, fun k => (each k).2⟩
  refine ⟨?_, after⟩
  have F : Flat vm.mem := by rw [hm]; exact guest_flat one
  have hin : x.past.input = vm.mem := hm.symm
  have ran := Life.ran (S := x.course.runtime) (h := handlerOf x.course.runtime fun _ _ => 0) (k := k) (vm := vm) (v := v) (W' := x.past.after) was on
    ⟨T, system_does x.course o l fc.tokens (fc.careful o ok) fun _ _ => runtime_invoke (clock := x.course.clock) (rent := x.course.rent) (inv := x.course.recorded), runtime_hashes (clock := x.course.clock) (rent := x.course.rent) (inv := x.course.recorded),
      answers_handlerOf _ _, runtime_tells (rent := x.course.rent) (inv := x.course.recorded) fc.clock.2,
      runtime_priced (clock := x.course.clock) (inv := x.course.recorded) fc.rent.2,
      fun seeds addr => runtime_derived (clock := x.course.clock) (rent := x.course.rent) (inv := x.course.recorded) _ seeds addr⟩
    En F acc (fun {m c D n A L} wk Bg => ?_) fc.words.begun
  · rw [← hin] at ran; exact ran
  rw [hm] at wk Bg
  have f := found x.course o l T one buf wk Bg
  have cn := f.count
  have place : ∀ i, i < c → x.course.placeOf i = A i := fun i hi => by unfold Course.placeOf; rw [(f.metas i hi).1]; rfl
  have name : ∀ i, i < c → ∃ k a, x.course.table.keys[idxOf x.course.instr i]? = some k ∧ x.course.table.accounts[idxOf x.course.instr i]? = some a ∧ keyOf_ m A i = dgK k := fun i hi => by
    obtain ⟨k, a, hk, ha⟩ := idx_there l (cn ▸ hi); exact ⟨k, a, hk, ha, f.key i k hi hk⟩
  have Sm : ∀ i, i < c → Sound ⟨m, A i⟩ := fun i hi => ⟨Bg.flat, (f.low i hi).1, (f.low i hi).2⟩
  refine ⟨f.prog I own, f.whole, fun i j hi hj e => ?_, fun i hi => ?_, fun i hi lt y hy => ?_, fun u lv i hi no own' V hV t n a => ?_, fun i hi s hs ne => ?_, fc.words.asked wk, fun i hi => ?_, fun d no => ?_, after.sound⟩
  · obtain ⟨k1, a1, h1, -, e1⟩ := name i hi
    obtain ⟨k2, a2, h2, -, e2⟩ := name j hj
    rw [e1, e2] at e
    rw [dgK_inj e] at h1
    exact (f.one i j hi hj).2 (l.once _ _ _ h1 h2)
  · obtain ⟨k1, a1, h1, h2, e1⟩ := name i hi
    have s1 := shB.shows_ k1
    rw [look_at l rfl h1 h2] at s1
    have s2 := f.shows_ i a1 hi h2
    rw [e1]
    refine ⟨shows_like (shB.sound _) (Sm i hi) s1 s2 rfl rfl, ?_⟩
    obtain ⟨z, h3, h4⟩ := s1.lamports
    obtain ⟨z', h3', h4'⟩ := s2.lamports
    rw [h3, h3', UInt64.toNat_inj.mp (h4'.trans h4.symm)]
  · obtain ⟨k1, a1, h1, h2, e1⟩ := name i hi
    have s2 := f.shows_ i a1 hi h2
    rw [s2.len_eq] at lt
    have z := f.zeros i a1 hi h2 7 (by omega) (by have : growth = 10240 := rfl; omega)
    have e := (load_some Bg.flat (show m.load .b8 (.ofNat (A i + (aData + 0))) = some y from hy)).2
    rw [e, word_nat]
    have z' : (memOf m).byte (.ofNat (A i + (aData + 0)) + 7) = 0 := by
      rw [show (7 : UInt64) = .ofNat 7 from rfl, ofNat_add, show A i + (aData + 0) + 7 = A i + (aData + 7) by omega]; exact z
    rw [z', show (0 : UInt8).toNat = 0 from rfl]
    have := ((memOf m).byte (.ofNat (A i + (aData + 0)))).toNat_lt; have := ((memOf m).byte (.ofNat (A i + (aData + 0)) + 1)).toNat_lt
    have := ((memOf m).byte (.ofNat (A i + (aData + 0)) + 2)).toNat_lt; have := ((memOf m).byte (.ofNat (A i + (aData + 0)) + 3)).toNat_lt
    have := ((memOf m).byte (.ofNat (A i + (aData + 0)) + 4)).toNat_lt; have := ((memOf m).byte (.ofNat (A i + (aData + 0)) + 5)).toNat_lt
    have := ((memOf m).byte (.ofNat (A i + (aData + 0)) + 6)).toNat_lt
    omega
  · exact fc.words.made (r := x.past) wk Bg lv i hi no own' V hV a
  · obtain ⟨k1, a1, h1, h2, e1⟩ := name i hi
    obtain ⟨j, ia, -, g1, g2, g3, -⟩ := f.flags i hi
    rw [e1]
    have := hs.symm.trans g3
    cases hx : ia.isSigner with
    | true => exact Classical.not_not.1 (fc.signs j ia k1 g1 hx (by rw [g2]; exact h1))
    | false => rw [hx] at this; exact absurd (Option.some.inj this) ne
  · obtain ⟨k1, a1, h1, h2, e1⟩ := name i hi
    rw [e1, hp, leaves_at l (cn ▸ hi) h1 same, place i hi, hv]
  · rw [hp]
    refine leaves_not fun i k hi hk e => no i (cn ▸ hi) ?_
    rw [e, f.key i k (cn ▸ hi) hk]

theorem course_life (x : Event) (built : build = .ok out) (fitB : Fit x.bank) (fc : Fair out Q I Vs x) (set : x.course.Set) (own : x.course.table.programKey? x.course.instr = some I) (ok : x.course.done.result = .ok ()) {rs : List Past_} {clock : Nat}
    (was : Life anyDay keccak Q (dgK I) Vs out rs clock (worldOf (look x.course.table x.bank))) (on : clock ≤ x.course.clock.slot) :
    Life anyDay keccak Q (dgK I) Vs out (x.past :: rs) x.course.clock.slot x.past.after ∧ ShowsW x.past.after (look x.course.done.txn x.bank) :=
  course_life_v3 x (built_v3 built) fitB fc set own ok was on

theorem done_keys {x : Event} (v3 : out.prog.version = .v3) (fc : Fair out Q I Vs x) (set : x.course.Set) (ok : x.course.done.result = .ok ()) : x.course.done.txn.keys = x.course.table.keys := by
  obtain ⟨_, _, w⟩ := went v3 fc set ok; exact w.keys
theorem done_size {x : Event} (v3 : out.prog.version = .v3) (fc : Fair out Q I Vs x) (set : x.course.Set) (ok : x.course.done.result = .ok ()) : x.course.done.txn.accounts.size = x.course.table.accounts.size := by
  obtain ⟨_, _, w⟩ := went v3 fc set ok; exact w.size
end
end SolanaLift.Ran

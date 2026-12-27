-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSysvarRecord
import PanZk.Zkvm.Ed25519Square

/-!
# A program's address, looked for by a record

A program finds the address of its account with `sol_try_find_program_address`: the runtime hashes the seeds with 255, 254, … after them until the digest
is no point of the curve, and tells the program the digest and the number. Anchor's `seeds, bump` is that call. The execution book computes no hash: the
call is answered by a record, as an invocation is, and what the record says is checked beside the proof. So is `sol_create_program_address`, one trial.

* `AnswersAddress`: the record is what the runtime does for these seeds. A digest that the search passed is shown to be a point, and the one it took to
  be none, each by one square (`Ed25519Square.shows`). There is no record of a search that finds nothing.
* `answer_is_builtin`: then it is what `sol_try_find_program_address` computes (`builtinSys`), the first number from 255 down whose digest is no point. A
  prover cannot skip one, nor stop early.
-/

namespace PanZk.Zkvm.SbpfAddressRecord

open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfSysvarRecord
open PanZk.Zkvm.Ed25519Square (shows shows_sound isPoint)

set_option autoImplicit false

/-- What a derivation is given, as a record has it: where each part was read and what was there. A part of no bytes is not in the record. -/
structure Given (cfg : Cfg) (sc : SysCfg) (r : CallRecord) (most : Nat) (descs : ByteList) (parts : List ByteList) (pid : ByteList) : Prop where
  aligned : r.args.getD 1 0#64 = 0#64 ∨ hostAligned cfg sc (r.args.getD 0 0#64) (r.args.getD 1 0#64 * 16#64).toNat 8 = true
  few : (r.args.getD 1 0#64).toNat ≤ most
  size : descs.length = (r.args.getD 1 0#64 * 16#64).toNat
  seeds : parts.map (·.length) = (sliceDescs descs (r.args.getD 1 0#64).toNat).map (·.2.toNat)
  short : ∀ x ∈ parts, x.length ≤ 32
  key : pid.length = 32
  reads : r.reads = ((r.args.getD 0 0#64, descs) :: ((sliceDescs descs (r.args.getD 1 0#64).toNat).map (·.1)).zip parts ++
    [(r.args.getD 2 0#64, pid)]).filter fun c => !c.2.isEmpty

/-- The digest of a trial. -/
def trial (sc : SysCfg) (seeds pid : ByteList) (i : Nat) : ByteList := sc.sha256 (seeds ++ [BitVec.ofNat 8 (255 - i)] ++ pid ++ pdaMarker)

/-- The record is of a search that passed `passed.length` numbers, each digest a point by its root, and took the next, no point by `took`. -/
structure Found (cfg : Cfg) (sc : SysCfg) (r : CallRecord) (seeds pid : ByteList) (passed : List Nat) (took : Nat) : Prop where
  hash : r.hash = sysTryFindProgramAddress
  some_ : passed.length < 255
  points : ∀ i, (h : i < passed.length) → shows (trial sc seeds pid i) true passed[i] = true
  none_ : shows (trial sc seeds pid passed.length) false took = true
  units : r.units = pdaUnits * BitVec.ofNat 64 (passed.length + 1)
  apart : pdaOutsApart cfg (r.args.getD 3 0#64) (r.args.getD 4 0#64) = true
  writes : r.writes = [(r.args.getD 3 0#64, trial sc seeds pid passed.length), (r.args.getD 4 0#64, [BitVec.ofNat 8 (255 - passed.length)])]
  r0 : r.r0 = 0#64

/-- The record is of one trial, whose digest is a point (`on`) or is the address. -/
structure Tried (sc : SysCfg) (r : CallRecord) (seeds pid : ByteList) (on : Bool) (root : Nat) : Prop where
  hash : r.hash = sysCreateProgramAddress
  shown : shows (sc.sha256 (seeds ++ pid ++ pdaMarker)) on root = true
  units : r.units = pdaUnits
  writes : r.writes = if on then [] else [(r.args.getD 3 0#64, sc.sha256 (seeds ++ pid ++ pdaMarker))]
  r0 : r.r0 = if on then 1#64 else 0#64

def AnswersAddress (cfg : Cfg) (sc : SysCfg) (r : CallRecord) : Prop :=
  (∃ descs parts pid passed took, Given cfg sc r 15 descs parts pid ∧ Found cfg sc r parts.flatten pid passed took) ∨
  (∃ descs parts pid on root, Given cfg sc r 16 descs parts pid ∧ Tried sc r parts.flatten pid on root)

variable {cfg : Cfg} {sc : SysCfg} {ro : Bytes}

theorem readSlice_nil (mem : Bytes) (va : Word) : readSlice cfg mem ro va 0 = some [] := by simp [readSlice]

/-- The seeds are read as the record has them. -/
theorem seeds_read (mem : Bytes) : ∀ (ds : List (Word × Word)) (parts : List ByteList) (acc : ByteList), parts.map (·.length) = ds.map (·.2.toNat) →
    (∀ x ∈ parts, x.length ≤ 32) → (∀ c ∈ (ds.map (·.1)).zip parts, readSlice cfg mem ro c.1 c.2.length = some c.2) →
    pdaSeeds cfg mem ro ds acc = some (acc ++ parts.flatten)
  | [], [], acc, _, _, _ => by simp [pdaSeeds]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | (a, n) :: ds, x :: parts, acc, h, short, rd => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx := short x List.mem_cons_self
    have r := rd (a, x) (by simp)
    unfold pdaSeeds
    dsimp only at r
    rw [ite_eq_right (by omega), ← h.1, r, Option.bind_some,
      seeds_read mem ds parts (acc ++ x) h.2 (fun y m => short y (List.mem_cons_of_mem _ m)) fun c m => rd c (by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ m)]
    simp

/-- What was read is what the runtime derives from. -/
theorem Given.inputs {r : CallRecord} {s : St} {most : Nat} {descs : ByteList} {parts : List ByteList} {pid : ByteList} (g : Given cfg sc r most descs parts pid)
    (args : r.args = [s.regs 1, s.regs 2, s.regs 3, s.regs 4, s.regs 5])
    (reads : ∀ c ∈ r.reads, readSlice cfg s.mem ro c.1 c.2.length = some c.2) : pdaInputs cfg sc ro s most = some (parts.flatten, pid) := by
  have a0 : r.args.getD 0 0#64 = s.regs 1 := by rw [args]; rfl
  have a1 : r.args.getD 1 0#64 = s.regs 2 := by rw [args]; rfl
  have a2 : r.args.getD 2 0#64 = s.regs 3 := by rw [args]; rfl
  obtain ⟨al, few, size, seeds, short, key, rd⟩ := g
  rw [a0, a1] at al; rw [a1] at few size seeds; rw [a0, a1, a2] at rd
  -- A part of no bytes reads as that anywhere.
  have all : ∀ c ∈ (s.regs 1, descs) :: ((sliceDescs descs (s.regs 2).toNat).map (·.1)).zip parts ++ [(s.regs 3, pid)],
      readSlice cfg s.mem ro c.1 c.2.length = some c.2 := by
    intro c m
    by_cases e : c.2 = []
    · rw [e]; exact readSlice_nil _ _
    · exact reads c (by rw [rd]; exact List.mem_filter.2 ⟨m, by simpa using e⟩)
  have d := all (s.regs 1, descs) (by simp)
  have k := all (s.regs 3, pid) (by simp)
  dsimp only at d k
  rw [size] at d; rw [key] at k
  have sd := seeds_read (cfg := cfg) (ro := ro) s.mem (sliceDescs descs (s.regs 2).toNat) parts [] seeds short fun c m => all c (by simp [m])
  unfold pdaInputs
  rw [List.nil_append] at sd
  have no : ¬ (s.regs 2 ≠ 0#64 ∧ (!hostAligned cfg sc (s.regs 1) (s.regs 2 * 16#64).toNat 8) = true) := by
    rintro ⟨x, y⟩; rcases al with q | q
    · exact x q
    · rw [q] at y; cases y
  simp only [ite_eq_right no, ite_eq_right (Nat.not_lt.2 few), d, sd, k, Option.bind_some, Option.map_some]

/-- The search takes the first digest that is no point. -/
theorem find_first (curve : ∀ h, sc.onCurve h = isPoint h) {seeds pid : ByteList} : ∀ (n i k : Nat), i ≤ k → k < i + n →
    (∀ j, i ≤ j → j < k → isPoint (trial sc seeds pid j) = true) → isPoint (trial sc seeds pid k) = false →
    pdaFind sc seeds pid i n = some (k, trial sc seeds pid k)
  | 0, _, _, a, b, _, _ => by omega
  | n + 1, i, k, a, b, on, off => by
    unfold pdaFind
    dsimp only
    rw [curve, show sc.sha256 (seeds ++ [BitVec.ofNat 8 (255 - i)] ++ pid ++ pdaMarker) = trial sc seeds pid i from rfl]
    by_cases e : i = k
    · subst e
      rw [show isPoint _ = false from off]; rfl
    · rw [show isPoint _ = true from on i (Nat.le_refl _) (by omega)]
      exact find_first curve n (i + 1) k (by omega) (by omega) (fun j x y => on j (by omega) y) off

theorem Found.search (curve : ∀ h, sc.onCurve h = isPoint h) {r : CallRecord} {seeds pid : ByteList} {passed : List Nat} {took : Nat}
    (f : Found cfg sc r seeds pid passed took) : pdaFind sc seeds pid 0 255 = some (passed.length, trial sc seeds pid passed.length) :=
  find_first curve 255 0 _ (Nat.zero_le _) (by have := f.some_; omega) (fun j _ h => shows_sound (f.points j h)) (shows_sound f.none_)

/-- **An answer is what the runtime computes**, where it decides points of the curve as Ed25519 has them. -/
theorem answer_is_builtin (curve : ∀ h, sc.onCurve h = isPoint h) {r : CallRecord} {s s' : St} (a : AnswersAddress cfg sc r) (h : recordSys cfg ro r s = some s') :
    builtinSys cfg sc ro r.hash s = some s' := by
  unfold recordSys at h
  split at h
  case isFalse => cases h
  rename_i c
  obtain ⟨args, _, reads⟩ := c
  have args : r.args = [s.regs 1, s.regs 2, s.regs 3, s.regs 4, s.regs 5] := args.symm
  obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, h2, h⟩ := Option.bind_eq_some_iff.1 h
  have reads : ∀ c ∈ r.reads, readSlice cfg s.mem ro c.1 c.2.length = some c.2 := fun c m => eq_of_beq (List.all_eq_true.1 reads c m)
  have a3 : r.args.getD 3 0#64 = s.regs 4 := by rw [args]; rfl
  have a4 : r.args.getD 4 0#64 = s.regs 5 := by rw [args]; rfl
  rcases a with ⟨descs, parts, pid, passed, took, g, f⟩ | ⟨descs, parts, pid, on, root, g, f⟩
  · have e : builtinSys cfg sc ro r.hash s = sysFindPda cfg sc ro s := by rw [f.hash]; rfl
    rw [e]
    unfold sysFindPda
    rw [g.inputs args reads, Option.bind_some]
    dsimp only
    rw [f.search curve]
    dsimp only
    have w := f.writes; have ap := f.apart
    rw [a3, a4] at w ap
    rw [← f.units, h1, Option.bind_some, ap]
    rw [w] at h2
    simp only [writeAll] at h2
    obtain ⟨m1, w1, h2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨m2, w2, e2⟩ := Option.bind_eq_some_iff.1 h2
    cases e2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, w1, w2, Option.bind_some]
    rw [f.r0] at h; exact h
  · have e : builtinSys cfg sc ro r.hash s = sysCreatePda cfg sc ro s := by rw [f.hash]; rfl
    rw [e]
    unfold sysCreatePda
    rw [g.inputs args reads, Option.bind_some]
    dsimp only
    rw [← f.units, h1, Option.bind_some, curve, shows_sound f.shown]
    have w := f.writes; have z := f.r0
    rw [a3] at w
    rw [w] at h2
    rw [z] at h
    cases on with
    | true =>
      simp only [ite_true, writeAll, Option.some.injEq] at h2 h ⊢
      subst h2; exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, writeAll] at h2 h ⊢
      obtain ⟨m1, w1, e2⟩ := Option.bind_eq_some_iff.1 h2
      cases e2
      rw [w1]; exact h

/-- The witness supplies seed bytes and point-test witnesses. Neither
the call's read set nor its result comes from this witness. -/
inductive AddressProof where
  | find (descs : ByteList) (parts : List ByteList) (pid : ByteList) (passed : List Nat) (took : Nat)
  | create (descs : ByteList) (parts : List ByteList) (pid : ByteList) (on : Bool) (root : Nat)

def checkSeeds (cfg : Cfg) (sc : SysCfg) (r : CallRecord) (limit : Nat)
    (descs : ByteList) (parts : List ByteList) (pid : ByteList) : Bool :=
  let n := r.args.getD 1 0#64
  let ptr := r.args.getD 0 0#64
  let slices := sliceDescs descs n.toNat
  let reads := ((ptr, descs) :: (slices.map Prod.fst).zip parts ++ [(r.args.getD 2 0#64, pid)]).filter
    fun c => !c.2.isEmpty
  parts.all (fun part => decide (part.length ≤ 32)) &&
    decide (n.toNat ≤ limit ∧ (n = 0#64 ∨ hostAligned cfg sc ptr (n * 16#64).toNat 8 = true) ∧
      descs.length = (n * 16#64).toNat ∧ parts.map List.length = slices.map (·.2.toNat) ∧
      pid.length = 32 ∧ r.reads = reads)

theorem checkSeeds_sound {r : CallRecord} {limit : Nat} {descs pid : ByteList} {parts : List ByteList}
    (ok : checkSeeds cfg sc r limit descs parts pid = true) : Given cfg sc r limit descs parts pid := by
  simp only [checkSeeds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨short, few, align, size, seeds, key, reads⟩ := ok
  exact ⟨align, few, size, seeds, short, key, reads⟩

def checkAddress (cfg : Cfg) (sc : SysCfg) (r : CallRecord) : AddressProof → Bool
  | .find descs parts pid passed took =>
    let digest := trial sc parts.flatten pid
    checkSeeds cfg sc r 15 descs parts pid &&
      (List.range passed.length).all (fun i => shows (digest i) true (passed.getD i 0)) &&
      shows (digest passed.length) false took &&
      pdaOutsApart cfg (r.args.getD 3 0#64) (r.args.getD 4 0#64) &&
      decide (r.hash = sysTryFindProgramAddress ∧ passed.length < 255 ∧
        r.units = pdaUnits * BitVec.ofNat 64 (passed.length + 1) ∧
        r.writes = [(r.args.getD 3 0#64, digest passed.length),
          (r.args.getD 4 0#64, [BitVec.ofNat 8 (255 - passed.length)])] ∧ r.r0 = 0#64)
  | .create descs parts pid on root =>
    let digest := sc.sha256 (parts.flatten ++ pid ++ pdaMarker)
    checkSeeds cfg sc r 16 descs parts pid && shows digest on root &&
      decide (r.hash = sysCreateProgramAddress ∧ r.units = pdaUnits ∧
        r.writes = (if on then [] else [(r.args.getD 3 0#64, digest)]) ∧
        r.r0 = (if on then 1#64 else 0#64))

theorem checkAddress_sound {r : CallRecord} {proof : AddressProof}
    (ok : checkAddress cfg sc r proof = true) : AnswersAddress cfg sc r := by
  cases proof with
  | find descs parts pid passed took =>
    simp only [checkAddress, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨seeds, points⟩, last⟩, apart⟩, hash, few, cost, writes, result⟩ := ok
    refine .inl ⟨descs, parts, pid, passed, took, checkSeeds_sound seeds,
      hash, few, ?_, last, cost, apart, writes, result⟩
    intro i hi
    simpa [List.getD_eq_getElem?_getD, hi] using points i (List.mem_range.mpr hi)
  | create descs parts pid on root =>
    simp only [checkAddress, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨seeds, shown⟩, hash, cost, writes, result⟩ := ok
    exact .inr ⟨descs, parts, pid, on, root, checkSeeds_sound seeds, hash, shown, cost, writes, result⟩

/-- What the runtime tells a program of itself: what rent is, and its addresses. -/
def Answers (cfg : Cfg) (sc : SysCfg) (rent : ByteList) (r : CallRecord) : Prop := AnswersRent cfg sc rent r ∨ AnswersAddress cfg sc r

/-- **A run with answers is a run of the machine that has the rent and looks for addresses itself.** -/
theorem runRec_answers {code : Word → Word} {base : Sys} {rent : ByteList} (table : sysvarFind sc.sysvars sysvarRentId = some rent) (size : rent.length = 17)
    (curve : ∀ h, sc.onCurve h = isPoint h)
    {fuel : Nat} {s s' : St} {tape : List CallRecord} (good : ∀ r ∈ tape, isInvocation r.hash = true ∨ Answers cfg sc rent r)
    (h : runRec cfg code ro PanZk.Zkvm.SbpfChipletSound.isRecorded base fuel s tape = some s') :
    runRec cfg code ro isInvocation (withRuntime (builtinSys cfg sc ro) base) fuel s (tape.filter fun r => isInvocation r.hash) = some s' :=
  runRec_asks fuel s s' tape (fun r m => (good r m).imp_right fun a _ _ => a.elim
    (fun a => SbpfSysvarRecord.answer_is_builtin a table size) fun a => answer_is_builtin curve a) h

/-- Check the very tape consumed by the recorded execution. A witness
is needed only for address calls. The sysvar table, rent size and
runtime's curve predicate remain configuration obligations. -/
theorem runRec_checked_answers {code : Word → Word} {base : Sys} {rent : ByteList}
    (table : sysvarFind sc.sysvars sysvarRentId = some rent) (size : rent.length = 17)
    (curve : ∀ h, sc.onCurve h = isPoint h) {fuel : Nat} {s s' : St} {tape : List CallRecord}
    (proof : CallRecord → Option AddressProof)
    (ok : tape.all (fun r => isInvocation r.hash || checkRent cfg sc rent r ||
      (proof r).any (checkAddress cfg sc r)) = true)
    (h : runRec cfg code ro PanZk.Zkvm.SbpfChipletSound.isRecorded base fuel s tape = some s') :
    runRec cfg code ro isInvocation (withRuntime (builtinSys cfg sc ro) base) fuel s
      (tape.filter fun r => isInvocation r.hash) = some s' := by
  refine runRec_answers table size curve ?_ h
  intro r hr
  have good := List.all_eq_true.mp ok r hr
  simp only [Bool.or_eq_true] at good
  rcases good with (inv | rentOk) | addr
  · exact .inl inv
  · exact .inr (.inl (checkRent_sound rentOk))
  · cases hp : proof r with
    | none => simp [hp] at addr
    | some witness =>
      rw [hp] at addr
      exact .inr (.inr (checkAddress_sound (proof := witness) addr))

#assert_std_axioms runRec_checked_answers

end PanZk.Zkvm.SbpfAddressRecord

#assert_std_axioms
  PanZk.Zkvm.SbpfAddressRecord.answer_is_builtin
  PanZk.Zkvm.SbpfAddressRecord.runRec_answers

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Defs
import SolanaLift.Vault.Table

/-!
# The functions of the runtime that are not invocations

The vault's proofs run over a `Runtime`, a function of the registers and the memory that are shown to it. `runtimeOf` is one, written from the specification `Svm`: its Keccak-256, its derivation of
program addresses, its test of a point of a curve, and the clock and the rent of its cache. What an invocation answers is left open (`inv`).

Here it is shown to have what the proofs ask of a runtime, whatever `inv` is: it writes where it is told (`runtime_tidy`), its hash is one function (`runtime_hashes`), it tells the clock's slot and no other (`runtime_tells`),
a byte costs something (`runtime_priced`), and the address of some seeds depends on nothing but the seeds and the program (`runtime_derived`). That the specification answers like it is in `Ran/PlainCalls`.
-/

namespace SolanaLift.Ran
open Trjitt Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

/-! ## What the chain is made of -/

/-- A list as an array of bytes. -/
def ba (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- Word `i` of the specification's Keccak-256 of the bytes. -/
def keccak (l : List UInt8) (i : Nat) : UInt64 := wordAt (Svm.Crypto.Keccak256.hash (ba l)) i

/-- **The address that the seeds have** under the program with the address `I`, none where the hash is a point of the curve or the seeds are too many. -/
def derive (I : Dg) (seeds : List (List UInt8)) : Option Dg :=
  (Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray none).map fun x => dg4 (wordAt x)

/-- The first bump from 255 down to 1 with which the seeds have an address. -/
def search (I : Dg) (seeds : List (List UInt8)) : Option (Dg × UInt8) :=
  (List.range 255).findSome? fun i => (derive I (seeds ++ [[.ofNat (255 - i)]])).map (·, .ofNat (255 - i))

/-- The clock's words after the slot. -/
def stampOf (clock : Svm.ClockSysvar) : List UInt8 :=
  leB 8 clock.epochStartTimestamp.toUInt64 ++ (leB 8 (.ofNat clock.epoch) ++ (leB 8 (.ofNat clock.leaderScheduleEpoch) ++ leB 8 clock.unixTimestamp.toUInt64))

theorem stampOf_length (clock : Svm.ClockSysvar) : (stampOf clock).length = 32 := by simp [stampOf, leB_length]

/-- **The chain of the vault's proofs** that has this clock and this rent, with the specification's hash and derivation. -/
def chainOf (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (known : UInt64.ofNat rent.exemptionThresholdBits = 0x3FF0000000000000 ∨ UInt64.ofNat rent.exemptionThresholdBits = 0x4000000000000000)
    (priced : UInt64.ofNat rent.lamportsPerByteYear ≠ 0 ∧ (UInt64.ofNat rent.lamportsPerByteYear).toNat ≤ 2 ^ 32) : Chain where
  hash := keccak
  derive := derive
  slot := .ofNat clock.slot
  stamp := stampOf clock
  stamped := stampOf_length clock
  rate := .ofNat rent.lamportsPerByteYear
  years := .ofNat rent.exemptionThresholdBits
  known := known
  priced := priced

theorem search_is (c : Chain) (h : c.derive = derive) (I : Dg) (seeds : List (List UInt8)) : c.find I seeds = search I seeds := by
  unfold Chain.find search; rw [h]

/-! ## The functions -/

def sysMemmove : UInt32 := 0x434371f8
def sysPoint : UInt32 := 0xaa2607ca

/-- The difference of the first two bytes that differ. -/
def differ : List UInt8 → List UInt8 → Int
  | a :: x, b :: y => if a = b then differ x y else (a.toNat : Int) - (b.toNat : Int)
  | _, _ => 0

/-- A state of nothing, with every feature active. -/
def blank : Svm.SysState where
  vm := { reg := Vector.replicate 16 0, pc := 0, frames := [], mem := .empty, cu := 0 }
  ctx := { features := .all, txn := { keys := #[], accounts := #[] }, instr := { programIdx := 0, accounts := #[], data := .empty }, isDeprecated := false, epochStakes := .unavailable }
  memCfg := { lowerRodata := true, stackGaps := false }

/-- The curve that has this number. Where a feature that a curve needs is not active the specification ends the program, so nothing is asked of it here. -/
def curveOf (id : Nat) : Option Svm.Sys.CurveGroup :=
  match ((Svm.Sys.curveGroup id).run.run blank).1 with
  | .ok g => some g
  | .error _ => none

open Classical in
/-- An address found, with its bump: 0, or 1 and nothing written where there is none. -/
noncomputable def doFind : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [p, n, q, out, bump], g => (slicesAt g p 0 n.toNat).bind fun l =>
    if Readable g q 32 then match search (dgOf g q) (l.map fun y => Vault.bytesAt g y.1 y.2.toNat) with
      | some x => ((write (dgB x.1) out g).bind (write [x.2] bump)).map (0, ·)
      | none => some (1, g)
    else none
  | _, _ => none

open Classical in
/-- An address made of all its seeds: 0, or 1 and nothing written where there is none. -/
noncomputable def doCreate : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [p, n, q, out], g => (slicesAt g p 0 n.toNat).bind fun l =>
    if Readable g q 32 then match derive (dgOf g q) (l.map fun y => Vault.bytesAt g y.1 y.2.toNat) with
      | some x => (write (dgB x) out g).map (0, ·)
      | none => some (1, g)
    else none
  | _, _ => none

def doKeccak : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [p, n, out], g => (slicesAt g p 0 n.toNat).bind fun l => (write (digestB (keccak (l.flatMap fun y => Vault.bytesAt g y.1 y.2.toNat))) out g).map (0, ·)
  | _, _ => none

def doClock (clock : Svm.ClockSysvar) : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [a], g => (write (leB 8 (.ofNat clock.slot) ++ stampOf clock) a g).map (0, ·)
  | _, _ => none

def doRent (rent : Svm.RentSysvar) : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [a], g => (write (leB 8 (.ofNat rent.lamportsPerByteYear) ++ (leB 8 (.ofNat rent.exemptionThresholdBits) ++ leB 8 rent.burnPercent.toUInt64)) a g).map (0, ·)
  | _, _ => none

open Classical in
/-- Bytes copied between two places that do not meet. -/
noncomputable def doCopy : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [a, b, n], g => if Readable g b n.toNat ∧ (a.toNat + n.toNat ≤ b.toNat ∨ b.toNat + n.toNat ≤ a.toNat) then (write (Vault.bytesAt g b n.toNat) a g).map (0, ·) else none
  | _, _ => none

open Classical in
/-- Bytes copied, wherever they lie. -/
noncomputable def doMove : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [a, b, n], g => if Readable g b n.toNat then (write (Vault.bytesAt g b n.toNat) a g).map (0, ·) else none
  | _, _ => none

def doSet : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [a, x, n], g => (write (List.replicate n.toNat x.toUInt8) a g).map (0, ·)
  | _, _ => none

open Classical in
/-- Two places compared: the difference of the first bytes that differ, as 32 bits. -/
noncomputable def doCompare : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [a, b, n, o], g => if Readable g a n.toNat ∧ Readable g b n.toNat then
      (write (leB 4 (.ofNat (differ (Vault.bytesAt g a n.toNat) (Vault.bytesAt g b n.toNat) % 2 ^ 32).toNat)) o g).map (0, ·) else none
  | _, _ => none

open Classical in
/-- Whether some bytes are a point: 0 or 1, and nothing is written. -/
noncomputable def doPoint : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [id, p, _], g => (curveOf id.toNat).bind fun c => if Readable g p c.pointSize then some (if c.validate (ba (Vault.bytesAt g p c.pointSize)) then 0 else 1, g) else none
  | _, _ => none

open Classical in
/-- What is told to who called: at most 1,024 bytes that can be read. -/
noncomputable def doReturn : List UInt64 → GuestMem → Option (UInt64 × GuestMem)
  | [p, n], g => if Readable g p n.toNat ∧ n.toNat ≤ 1024 then some (0, g) else none
  | _, _ => none

/-- The functions that are here. -/
def plainKeys : List UInt32 := [sysKeccak, sysFindPda, sysCreatePda, sysClock, sysRent, Vault.sysMemcpy, sysMemmove, Vault.sysMemset, sysMemcmp, sysPoint, Vault.Calls.sysReturn]

/-- **What each function does.** -/
noncomputable def plain (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar) (name : UInt32) : List UInt64 → GuestMem → Option (UInt64 × GuestMem) :=
  if name = sysKeccak then doKeccak else if name = sysFindPda then doFind else if name = sysCreatePda then doCreate else if name = sysClock then doClock clock else if name = sysRent then doRent rent
  else if name = Vault.sysMemcpy then doCopy else if name = sysMemmove then doMove else if name = Vault.sysMemset then doSet else if name = sysMemcmp then doCompare else if name = sysPoint then doPoint
  else if name = Vault.Calls.sysReturn then doReturn else fun _ _ => none

open Classical in
/-- **The runtime of a run** in which the clock and the rent are these, and an invocation answers `inv`. -/
noncomputable def runtimeOf (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar) (inv : List UInt64 → GuestMem → Option (UInt64 × GuestMem)) : Vault.Runtime := fun name vs g =>
  if name = sysInvoke then inv vs g else if Flat g then plain clock rent name vs g else none

section
variable {clock clock' : Svm.ClockSysvar} {rent rent' : Svm.RentSysvar} {inv inv' : List UInt64 → GuestMem → Option (UInt64 × GuestMem)} {g g' : GuestMem} {vs : List UInt64} {r : UInt64}

theorem plain_keccak : plain clock rent sysKeccak = doKeccak := rfl
theorem plain_find : plain clock rent sysFindPda = doFind := rfl
theorem plain_create : plain clock rent sysCreatePda = doCreate := rfl
theorem plain_clock : plain clock rent sysClock = doClock clock := rfl
theorem plain_rent : plain clock rent sysRent = doRent rent := rfl
theorem plain_copy : plain clock rent Vault.sysMemcpy = doCopy := rfl
theorem plain_move : plain clock rent sysMemmove = doMove := rfl
theorem plain_set : plain clock rent Vault.sysMemset = doSet := rfl
theorem plain_compare : plain clock rent sysMemcmp = doCompare := rfl
theorem plain_point : plain clock rent sysPoint = doPoint := rfl
theorem plain_return : plain clock rent Vault.Calls.sysReturn = doReturn := rfl

/-- What an invocation answers is `inv`. -/
theorem runtime_invoke : runtimeOf clock rent inv sysInvoke vs g = inv vs g := by unfold runtimeOf; rw [ite_eq_left rfl]

theorem runtime_goes {name : UInt32} (ne : name ≠ sysInvoke) (F : Flat g) : runtimeOf clock rent inv name vs g = plain clock rent name vs g := by
  unfold runtimeOf; rw [ite_eq_right ne, ite_eq_left F]

theorem runtime_some {name : UInt32} (ne : name ≠ sysInvoke) (h : runtimeOf clock rent inv name vs g = some (r, g')) : Flat g ∧ plain clock rent name vs g = some (r, g') := by
  unfold runtimeOf at h
  rw [ite_eq_right ne] at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-! ## It writes where it is told -/

theorem wrote {x : UInt64} {l : List UInt8} {a : UInt64} (h : (write l a g).map (x, ·) = some (r, g')) : r = x ∧ write l a g = some g' := by
  obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 h
  cases e; exact ⟨rfl, h⟩

theorem wrote_keeps {x : UInt64} {l : List UInt8} {a : UInt64} (F : Flat g) (h : (write l a g).map (x, ·) = some (r, g')) : Keeps [(a.toNat, l.length)] g g' := (write_ok F (wrote h).2).1

theorem runtime_tidy : Tidy' (runtimeOf clock rent inv) := by
  constructor
  · intro name vs l g r g' F ho h
    have ne : name ≠ sysInvoke := by rintro rfl; cases ho
    obtain ⟨-, h⟩ := runtime_some ne h
    unfold outArgs at ho
    split at ho <;> cases ho
    · match vs, h with
      | [p, n, out], h =>
        obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 h
        have := wrote_keeps F h
        rwa [digestB_length] at this
      | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => cases h
    · match vs, h with
      | [p, n, q, out, bump], h =>
        obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · split at h
          · obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 h
            cases e
            obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
            have K1 := (write_ok F h1).1
            have K2 := (write_ok K1.flat h2).1
            rw [dgB_length] at K1
            exact (K1.mono (by simp)).trans (K2.mono (by simp))
          · cases h; exact .refl F
        · cases h
      | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _, h => cases h
    · match vs, h with
      | [p, n, q, out], h =>
        obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · split at h
          · have := wrote_keeps F h
            rwa [dgB_length] at this
          · cases h; exact .refl F
        · cases h
      | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => cases h
    · match vs, h with
      | [a], h =>
        have := wrote_keeps F h
        rwa [List.length_append, leB_length, stampOf_length] at this
      | [], h | _ :: _ :: _, h => cases h
    · match vs, h with
      | [a], h =>
        have := wrote_keeps F h
        rwa [List.length_append, List.length_append, leB_length, leB_length, leB_length] at this
      | [], h | _ :: _ :: _, h => cases h
    · match vs, h with
      | [p, n], h =>
        replace h : doReturn [p, n] g = some (r, g') := h
        simp only [doReturn] at h
        split at h
        · cases h; exact .refl F
        · cases h
      | [], h | [_], h | _ :: _ :: _ :: _, h => cases h
    · match vs, h with
      | [a, b, n, o], h =>
        replace h : doCompare [a, b, n, o] g = some (r, g') := h
        simp only [doCompare] at h
        split at h
        · have := wrote_keeps F h
          rwa [leB_length] at this
        · cases h
      | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => cases h
  · intro name a b n g r g' hn F h
    rcases hn with rfl | rfl
    · replace h := (runtime_some (by decide) h).2
      rw [plain_set, doSet] at h
      have := wrote_keeps F h
      rwa [List.length_replicate] at this
    · replace h := (runtime_some (by decide) h).2
      rw [plain_copy, doCopy] at h
      split at h
      · have := wrote_keeps F h
        rwa [bytesAt_length] at this
      · cases h
  · intro a b n g r g' F h
    replace h := (runtime_some (name := sysMemmove) (by decide) h).2
    rw [plain_move, doMove] at h
    split at h
    · have := wrote_keeps F h
      rwa [bytesAt_length] at this
    · cases h
  · intro a b n o g r g' F h
    replace h := (runtime_some (name := sysMemcmp) (by decide) h).2
    rw [plain_compare, doCompare] at h
    split at h
    · have := wrote_keeps F h
      rwa [leB_length] at this
    · cases h
  · intro a b c g r g' F h
    replace h := (runtime_some (name := sysPoint) (by decide) h).2
    rw [plain_point, doPoint] at h
    obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact .refl F
    · cases h

/-! ## Its hash, its slot, its rent -/

/-- Some chain with the specification's hash. -/
def base : Chain := chainOf ⟨0, 0, 0, 0, 0⟩ ⟨1, 0x3FF0000000000000, 0⟩ (.inl rfl) ⟨by decide, by decide⟩

/-- **Its hash is one function**, the specification's Keccak-256. -/
theorem runtime_hashes : Hashes (runtimeOf clock rent inv) keccak := by
  intro g g' p out r l F t h i hi
  refine run_hashes (c := base) (I := ⟨0, 0, 0, 0⟩) g g' p out r l F t ?_ i hi
  obtain ⟨-, h⟩ := runtime_some (by decide) h
  obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, h3⟩ := wrote h2
  exact run_goes F (Option.bind_eq_some_iff.2 ⟨u, h1, h3⟩)

/-- **It tells one slot**, the clock's as the 64 bits that a program sees. -/
theorem runtime_tells_low : Tells (runtimeOf clock rent inv) (clock.slot % 2 ^ 64) := by
  rintro t ⟨u, u', x, h, l, rfl⟩
  obtain ⟨F, h⟩ := runtime_some (by decide) h
  obtain ⟨h, s⟩ := write_fill (wrote h).2
  have := fill_word (a := []) F s h
  rw [show (UInt64.ofNat clockAt).toNat + ([] : List UInt8).length = clockAt from rfl] at this
  rw [Option.some.inj (l.symm.trans this), UInt64.toNat_ofNat']

/-- **It tells the clock's slot and no other**, where that is a number of 64 bits. -/
theorem runtime_tells (small : clock.slot < 2 ^ 64) : Tells (runtimeOf clock rent inv) clock.slot := by
  have := runtime_tells_low (clock := clock) (rent := rent) (inv := inv)
  rwa [Nat.mod_eq_of_lt small] at this

/-- **What a byte costs** is the rent's. -/
theorem runtime_priced (priced : UInt64.ofNat rent.lamportsPerByteYear ≠ 0 ∧ (UInt64.ofNat rent.lamportsPerByteYear).toNat ≤ 2 ^ 32) : Priced (runtimeOf clock rent inv) := by
  intro g m x F h hx
  obtain ⟨-, h⟩ := runtime_some (by decide) h
  obtain ⟨h, s⟩ := write_fill (wrote h).2
  cases (fill_word (a := []) F s h).symm.trans hx
  exact priced

/-! ## The address of some seeds -/

/-- The search for an address is the same function, whatever the clock, the rent and the invocations are. -/
theorem runtime_find : runtimeOf clock rent inv sysFindPda vs g = runtimeOf clock' rent' inv' sysFindPda vs g := by
  unfold runtimeOf; rw [ite_eq_right (show sysFindPda ≠ sysInvoke by decide), ite_eq_right (show sysFindPda ≠ sysInvoke by decide), plain_find, plain_find]

/-- **The address of some seeds** depends on nothing but the seeds and the program. -/
theorem runtime_derived (I : Dg) (seeds : List (List UInt8)) (x : Dg) : Derived (runtimeOf clock rent inv) I seeds x ↔ Derived (runtimeOf clock' rent' inv') I seeds x := by
  unfold Derived; simp only [runtime_find (clock := clock) (clock' := clock') (rent := rent) (rent' := rent') (inv := inv) (inv' := inv')]

/-- It is the one that the search finds. -/
theorem runtime_finds {I x : Dg} {seeds : List (List UInt8)} (d : Derived (runtimeOf clock rent inv) I seeds x) : ∃ b, search I seeds = some (x, b) := by
  obtain ⟨u, u', q, l, h1, h2, h3, h4, h5⟩ := d
  obtain ⟨F, h⟩ := runtime_some (by decide) h4
  obtain ⟨l', e, h⟩ := Option.bind_eq_some_iff.1 h
  cases (Tell.read F h2).symm.trans e
  split at h
  · rw [h1, h3] at h
    split at h
    · rename_i y e
      obtain ⟨m, h, e'⟩ := Option.map_eq_some_iff.1 h
      cases e'
      exact ⟨y.2, by rw [e, ← h5, (found_put F pda_apart h).2.1]⟩
    · cases h
  · cases h
end

#assert_std_axioms runtime_invoke runtime_tidy runtime_hashes runtime_tells runtime_tells_low runtime_priced runtime_derived runtime_finds
end SolanaLift.Ran

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectorySeal

/-!
One account, two fixed lanes. A seal pays only for the four permutations
in Seal.circuit. Every other action uses the edit circuit. Its public
observations are opened by the receiver against the native tables and
the verifier it trusts. The Mosaic book returns their digest with the
leg digest. Such a step cannot settle as a zero-claims proof.
-/
namespace PanZk.Zkvm.ObliviousDirectoryAccount.Edit

open Dsig.Compiler Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

/-- The directory program key commits to both canonical SSQMOSVK1 words
in order. The emitter fixes both children, so a proof supplies neither. -/
def programKey {α : Type} {m : Type → Type} [Monad m] (hash : α → α → m α) (tag sealKey editKey : α) : m α := do
  hash tag (← hash sealKey editKey)

def tagWord : BitVec 64 := 0x3159454b524944#64 -- DIRKEY1

/-- Columns 0..15 are opcode, old and new clock, authorization, key in
domain, key taken, fee spent, global mode, lease, old and new record
number, queue or pin check, result, enqueue slot or latest clock, and
old and new counts. 16..19 bind the statement and certificate bytes.
The remaining inputs open the two 397-byte state commitments. -/
private def eq (i n : Nat) : Atom := .eq (.word i) (.const (BitVec.ofNat 64 n))
private def same : Atom := .eq (.word 1) (.word 2)
private def fresh : Atom := .lt (.word 1) (.word 8)

private def accept (op : Nat) : List Atom :=
  [eq 0 op, same, eq 3 1, eq 4 1, eq 5 0, eq 6 0, eq 10 1, eq 11 1, eq 12 0,
   .add (.word 14) (.const 1#64) (.word 15)]

private def refuse (reason : Nat) : List Atom :=
  [eq 0 2, same, eq 11 1, eq 12 reason, .eq (.word 14) (.word 15)]

private def rotate : List Atom :=
  [eq 0 3, same, eq 3 1, eq 5 1, eq 11 1, eq 12 0, .add (.word 9) (.const 1#64) (.word 10),
   .eq (.word 14) (.word 15)]

/-- The five refusal cases are disjoint and in the order of
classifyRegistrationRefusal. In particular, an occupied key cannot be
reported as a spent fee. Masks are SLRN inputs checked by MuxRow. -/
def policy : MuxRow := ⟨[], [
  accept 0 ++ [eq 7 0], accept 0 ++ [eq 7 1, fresh],
  accept 2 ++ [eq 7 0], accept 2 ++ [eq 7 1, fresh],
  refuse 1 ++ [eq 3 0],
  refuse 2 ++ [eq 3 1, eq 4 0],
  refuse 3 ++ [eq 3 1, eq 4 1, eq 5 1],
  refuse 4 ++ [eq 3 1, eq 4 1, eq 5 0, eq 6 1],
  refuse 5 ++ [eq 3 1, eq 4 1, eq 5 0, eq 6 0, eq 7 1, .le (.word 8) (.word 1)],
  rotate ++ [eq 7 0], rotate ++ [eq 7 1, fresh],
  [eq 0 1, same, eq 11 1, eq 12 0, .eq (.word 1) (.word 13), .eq (.word 14) (.word 15)],
  [eq 0 4, eq 11 1, eq 12 0, .le (.word 1) (.word 2), .le (.word 2) (.word 13),
   .le (.word 15) (.word 14)]]⟩

def inputs := 120 + policy.kinds.length
def start := 120 + policy.width

-- Each item of the preimage has a separate write permission. In particular
-- neither committee, epoch, batch sequence nor force window is writable.
private def write (branch pos : Nat) : Bool :=
  let add := branch < 4
  let global := [1, 3, 10].contains branch
  let rejection := 4 ≤ branch && branch ≤ 8
  let update := branch == 9 || branch == 10
  let tick := branch == 12
  if pos < 15 then false
  else if pos < 65 then add || tick
  else if pos < 115 then add || update || tick
  else if pos < 165 then global || tick
  else if pos < 215 then branch == 11 || (2 ≤ branch && branch ≤ 8)
  else if pos < 281 then false
  else if pos < 331 then add
  else if pos < 381 then rejection
  else if pos < 389 then tick
  else false

/-- A contiguous run of set bits from a selector mask. -/
private def low (sel n : Nat) : SlabLin :=
  if n == 0 then .zero else if n == 8 then .word sel
  else .shift sel (.srl (UInt8.ofNat (64 - 8*n)))

private def keep (b j : Nat) : SlabLin :=
  (List.range 8).foldl (fun l i =>
    let keepHere := !write b (8*j+i)
    let keepNext := i < 7 && !write b (8*j+i+1)
    if keepHere == keepNext then l else l.xor (low (120+b) (i+1))) SlabLin.zero

private def frame : List SlabAndRow :=
  (List.range 50).map fun j =>
    let mask := (List.range policy.kinds.length).foldl (fun a b => a.xor (keep b j)) SlabLin.zero
    ⟨mask, (SlabLin.word (20+j)).xor (.word (70+j)), .zero⟩

private def shape (base : Nat) : List SlabAndRow :=
  [SlabAndRow.eqLin (.word base) (.const 0x532f524944475244#64),
   ⟨.word (base+1), .const 0x00ffffffffffffff#64, .const 0x0033762f45544154#64⟩,
   ⟨.word (base+47), .const 0xffffff0000000000#64, .zero⟩,
   ⟨.word (base+48), .const 0x000000ffffffffff#64, .zero⟩,
   ⟨.word (base+49), .const 0xffffff0000000000#64, .zero⟩]

private def rate (j input clock : Nat) : SlabLin :=
  let data := if j < 50 then SlabLin.word (input+j) else SlabLin.zero
  let pad := if j == 49 then 0x1f0000000000#64 else if j == 50 then 0x8000000000000000#64 else 0#64
  data.xor ⟨pad, SlabKeccak.wordTerms j 381 clock⟩

private def digest (base input clock : Nat) : List SlabAndRow :=
  (List.range 3).flatMap fun k =>
    let p := base + k * 325
    let initial := (List.range 25).map fun i =>
      let old := if k == 0 then SlabLin.zero else SlabLin.word (p - 25 + i)
      let word := if i < 17 then old.xor (rate (17*k+i) input clock) else old
      SlabAndRow.eqLin (.word (p+i)) word
    initial ++ SlabKeccak.emitTurboShake12OneBlock p

def prior := start + 950
def next := prior + 975

def circuit : SlabCircuit where
  numWords := start + 1950
  pubIoWords := List.range 20 ++ (List.range 4).map (prior + ·) ++ (List.range 4).map (next + ·)
  andRows := (policy.compile 120).1 ++ (shape 20 ++ shape 70 ++ frame ++
    digest start 20 1 ++ digest (start + 975) 70 2)

theorem policy_of_sat {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (sat : circuit.Sat pub w) : policy.Holds [] w := by
  have rows := ((sat_iff_pubIo circuit pub w).1 sat).2.1
  apply MuxRow.compile_sound policy 120 [] w
  · intro r hr
    have mem : r ∈ circuit.andRows := List.mem_append_left _ hr
    exact rows r (List.mem_append_right _ mem)
  · intro r hr
    have empty : (policy.compile 120).2 = [] := rfl
    simp [empty] at hr

#assert_std_axioms policy_of_sat

/-! The external opening supplies the authenticated observations below.
No assumption asserts that directoryStep accepted. The write commitments
are checked by replay in the receiver. -/
abbrev Trace := Nat → BitVec 64

def flag (b : Bool) : BitVec 64 := if b then 1#64 else 0#64
@[simp] theorem flag_one {b : Bool} : flag b = 1#64 ↔ b = true := by cases b <;> decide
@[simp] theorem flag_zero {b : Bool} : flag b = 0#64 ↔ b = false := by cases b <;> decide

def result : Option ForcedRefusalReason → BitVec 64
  | none => 0
  | some .invalidZeroRevealProof => 1
  | some .keyOutOfOpenDomain => 2
  | some .keyAlreadyRegistered => 3
  | some .duplicateFeeNullifier => 4
  | some .expiredLeaseAtArrival => 5

structure Reads (s : DirState) (r : Registration) (ok : Bool) (w : Trace) : Prop where
  clock : w 1 = s.currentSlot
  verified : w 3 = flag ok
  domain : w 4 = flag (decide (0 < r.nameKey.toNat ∧ r.nameKey.toNat < maxKey400))
  taken : w 5 = flag (findDirEntry? r.nameKey s.entries).isSome
  spent : w 6 = flag (s.spentNullifiers.contains r.feeNullifier)
  global : w 7 = flag (r.mode == .globalHandle)
  expiry : (w 8).toNat = r.leaseExpiry

-- Read the selected alternative; the rows themselves require a selector.
private theorem selected {w : Trace} (p : policy.Holds [] w) :
    ∃ as ∈ policy.kinds, ∀ a ∈ as, a.Holds [] w :=
  p.2.resolve_left (by simp [policy])

set_option maxHeartbeats 2000000 in
theorem classify {s : DirState} {r : Registration} {ok : Bool} {w : Trace}
    (p : policy.Holds [] w) (rd : Reads s r ok w) (op : w 0 = 0#64 ∨ w 0 = 2#64) :
    let reason := classifyRegistrationRefusal s ok r.nameKey r.mode r.leaseExpiry r.feeNullifier
    w 12 = result reason ∧ (w 0 = 0#64 → reason = none) ∧ w 11 = 1#64 := by
  obtain ⟨as, mem, held⟩ := selected p
  simp only [policy, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [accept, refuse, rotate, fresh, same, eq, Atom.Holds, Op.val, Op.lin,
      rd.clock, rd.verified, rd.domain, rd.taken, rd.spent, rd.global, rd.expiry] at held
  all_goals
    dsimp only [classifyRegistrationRefusal]
    grind [result]

variable {v : Verifier} {s : DirState} {w : Trace} {pub : List (BitVec 64)}

/-- A regular registration is a certified insertion, never a receipt. -/
theorem register_step (r : Registration) (payload : List UInt8) (top : r.toprfKey = s.toprfKeyCommit)
    (sat : circuit.Sat pub w) (op : w 0 = 0#64)
    (rd : Reads s r (certified v r payload) w) :
    directoryStep v s (.register r.nameKey r.mode r.ownerPin r.ctDigest r.blobDigest r.leaseExpiry r.feeNullifier payload) =
      some (insertValidatedRegistration s r.nameKey r.mode r.ownerPin r.ctDigest r.blobDigest r.leaseExpiry r.feeNullifier) := by
  have accepted := (classify (policy_of_sat sat) rd (.inl op)).2.1 op
  cases r
  simp only at top
  dsimp only [directoryStep]
  rw [← top]
  exact (by rw [accepted])

/-- A drain opens the oldest payload and returns the exact first refusal,
or registers it. Both consume exactly one entry. -/
theorem drain_step (f : ForcedRegItem) (rest : List ForcedRegItem) (payload : List UInt8)
    (head : s.forcedQueue = f :: rest)
    (opened : w 11 = flag (decide (forcedPayloadDigest payload = f.payloadDigest)))
    (sat : circuit.Sat pub w) (op : w 0 = 2#64)
    (rd : Reads s (f.statement s) (certified v (f.statement s) payload) w) :
    ∃ t, directoryStep v s (.drainForced payload) = some t ∧ t.forcedQueue = rest ∧
      w 12 = result (classifyRegistrationRefusal s (certified v (f.statement s) payload)
        f.nameKey f.mode f.leaseExpiry f.feeNullifier) := by
  have c := classify (policy_of_sat sat) rd (.inr op)
  have eqn : forcedPayloadDigest payload = f.payloadDigest := by
    simpa [opened] using c.2.2
  dsimp only [directoryStep]
  rw [head]
  dsimp only
  rw [ite_eq_left eqn]
  have why : w 12 = result (classifyRegistrationRefusal s (certified v (f.statement s) payload)
      f.nameKey f.mode f.leaseExpiry f.feeNullifier) := c.1
  cases h : classifyRegistrationRefusal s (certified v (f.statement s) payload) f.nameKey f.mode f.leaseExpiry f.feeNullifier <;>
    exact ⟨_, rfl, rfl, h ▸ why⟩

theorem enqueue_step (f : ForcedRegItem) (sat : circuit.Sat pub w) (op : w 0 = 1#64)
    (clock : w 1 = s.currentSlot) (atSlot : (w 13).toNat = f.enqueuedSlot)
    (bounded : f.leaseExpiry < 2^64) :
    directoryStep v s (.enqueueForced f) = some {s with forcedQueue := s.forcedQueue ++ [f]} := by
  obtain ⟨as, mem, held⟩ := selected (policy_of_sat sat)
  simp only [policy, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [accept, refuse, rotate, fresh, same, eq, Atom.Holds, Op.val, Op.lin, op, clock] at held
  have atNow : f.enqueuedSlot = s.currentSlot.toNat := by grind
  simp [directoryStep, atNow, bounded]

theorem update_step (old : DirEntry) (u : DirEntry) (pk sig : List UInt8)
    (find : findDirEntry? u.nameKey s.entries = some old)
    (sat : circuit.Sat pub w) (op : w 0 = 3#64)
    (clock : w 1 = s.currentSlot) (mode : w 7 = flag (old.mode == .globalHandle))
    (lease : (w 8).toNat = u.leaseExpiry) (prev : (w 9).toNat = old.recordSeq)
    (seq : (w 10).toNat = u.recordSeq) (pin : w 11 = flag (v.pinOf pk == old.ownerPin))
    (auth : w 3 = flag (v.verifyUpdate pk
      (updateDigest v.home u.nameKey u.recordSeq u.ownerPin u.aeadCtDigest u.blobDigest u.leaseExpiry) sig)) :
    ∃ t, directoryStep v s (.updateOrRotate u.nameKey u.recordSeq u.ownerPin
      u.aeadCtDigest u.blobDigest u.leaseExpiry pk sig) = some t := by
  have bounded : u.recordSeq < 2^64 ∧ u.leaseExpiry < 2^64 := ⟨seq ▸ (w 10).isLt, lease ▸ (w 8).isLt⟩
  obtain ⟨as, mem, held⟩ := selected (policy_of_sat sat)
  simp only [policy, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [accept, refuse, rotate, fresh, same, eq, Atom.Holds, Op.val, Op.lin, op,
      clock, mode, lease, prev, seq, pin, auth] at held
  all_goals
    dsimp only [directoryStep]
    rw [find]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at *
      grind

/-- The clock is nondecreasing and cannot reach the deadline of any
pending entry. The actual step removes expired keys, records and leases. -/
theorem advance_step (sat : circuit.Sat pub w) (op : w 0 = 4#64) (clock : w 1 = s.currentSlot)
    (deadline : ∀ f ∈ s.forcedQueue, (w 13).toNat < f.enqueuedSlot + s.forceWindow.toNat) :
    ∃ t, directoryStep v s (.advanceClockWheel (w 2).toNat) = some t ∧
      t.entries = s.entries.filter (fun e => !isExpiredGlobalHandle (w 2).toNat e) := by
  obtain ⟨as, mem, held⟩ := selected (policy_of_sat sat)
  simp only [policy, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [accept, refuse, rotate, fresh, same, eq, Atom.Holds, Op.val, Op.lin, op, clock] at held
  have mono : s.currentSlot.toNat ≤ (w 2).toNat := by grind
  have le : (w 2).toNat ≤ (w 13).toNat := by grind
  have early : s.forcedQueue.all (fun f => decide ((w 2).toNat < f.enqueuedSlot + s.forceWindow.toNat)) := by
    exact List.all_eq_true.mpr fun f hf => decide_eq_true (Nat.lt_of_le_of_lt le (deadline f hf))
  simp [directoryStep, mono, (w 2).isLt, early]

#assert_std_axioms classify register_step drain_step enqueue_step update_step advance_step

/-- A witness for each of the thirteen compiled control paths. These
cover both modes of insertion, all five refusal priorities, replacement
with and without a lease, enqueue and a clock tick removing one name.
Hash openings are exercised with the actual directory in Rust. -/
def exampleTrace (b : Nat) : Trace := fun i =>
  let add := b < 4
  let replace := b == 9 || b == 10
  let occupied := replace || b == 6 || b == 12
  let full := BitVec.allOnes 64
  match i with
  | 0 => if b < 2 then 0 else if b < 9 then 2 else if b < 11 then 3 else if b == 11 then 1 else 4
  | 2 | 13 => flag (b == 12)
  | 3 => flag (b != 4)
  | 4 => flag (b != 5)
  | 5 => flag (b == 6 || replace)
  | 6 => flag (b == 7)
  | 7 => flag ([1, 3, 8, 10].contains b)
  | 8 => flag (b != 8)
  | 9 => flag replace
  | 10 => if replace then 2 else if add then 1 else 0
  | 11 => 1
  | 12 => if 4 ≤ b ∧ b ≤ 8 then BitVec.ofNat 64 (b - 3) else 0
  | 14 => flag occupied
  | 15 => if add ∨ replace then 1 else flag (b == 6)
  | 133 | 134 | 136 | 137 => flag occupied
  | 135 | 138 | 139 | 142 => if b == 8 then full else 0
  | 140 | 141 => flag replace
  | 143 | 144 => full
  | 145 => if add then 0 else full
  | _ => if i == 120 + b then full else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem all_control_paths : ∀ b ∈ List.range 13, ∀ r ∈ (policy.compile 120).1,
    r.Sat (exampleTrace b) := by
  have ok : (List.range 13).all fun b => (policy.compile 120).1.all fun r =>
      decide ((r.a.eval (exampleTrace b) &&& r.b.eval (exampleTrace b)) ^^^ r.c.eval (exampleTrace b) = 0#64) := by
    decide +kernel
  intro b hb r hr
  unfold SlabAndRow.Sat
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok b hb) r hr)

#assert_std_axioms all_control_paths

end PanZk.Zkvm.ObliviousDirectoryAccount.Edit

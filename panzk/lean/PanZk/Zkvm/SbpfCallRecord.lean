-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfWordSys
import Dsig.Tactics.StdAxioms

/-!
# Syscalls as call records

A syscall the execution book does not compute (a cross-program invocation, a curve operation, a
hash the book has no region for) is a `CallRecord`: its number and arguments, the slices of guest
memory it read and what they held, the units it charged, the slices it wrote and what it left in
`r0`. The machine checks that memory holds what the record says was read, charges the units and
writes the slices (`recordSys`). Whether the record is one the runtime could have made is a separate
statement about the record alone, proved outside the machine; for invocations it is
`SolanaLift.Cpi.Join`.

`runRec` is `run` with a tape of records, taken in order, one per recorded call, all of them used.

`transcript` is a hash chain over the tape. Two tapes with one transcript are equal, or give a
collision of the compression function (`transcript_binds`), so a digest in the statement of a run
names the records the outside proof is about.
-/

namespace PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

abbrev Chunk := Word × ByteList

structure CallRecord where
  /-- The syscall's number. -/
  hash : BitVec 32
  /-- `r1 .. r5`. -/
  args : List Word
  /-- The units the run had consumed when the syscall started, the call instruction's own included. -/
  spent : Word
  /-- The units charged beyond the call instruction's own. -/
  units : Word
  reads : List Chunk
  writes : List Chunk
  r0 : Word
  deriving DecidableEq

def argsOf (s : St) : List Word := [s.regs 1, s.regs 2, s.regs 3, s.regs 4, s.regs 5]

/-- Memory holds the chunk. -/
def holds (cfg : Cfg) (mem ro : Bytes) (c : Chunk) : Bool :=
  readSlice cfg mem ro c.1 c.2.length == some c.2

/-- The chunks written, in order. -/
def writeAll (cfg : Cfg) : Bytes → List Chunk → Option Bytes
  | mem, [] => some mem
  | mem, c :: cs => (writeSlice cfg mem c.1 c.2).bind fun m => writeAll cfg m cs

/-- What a recorded call does. -/
def recordSys (cfg : Cfg) (ro : Bytes) (r : CallRecord) (s : St) : Option St :=
  if argsOf s = r.args ∧ s.cu = r.spent ∧ r.reads.all (holds cfg s.mem ro) = true then
    (consume cfg s r.units).bind fun s1 =>
      (writeAll cfg s1.mem r.writes).bind fun m => ret0 { s1 with mem := m } r.r0
  else none

/-- The syscalls of one step: a recorded number is answered by the next record. -/
def tapeSys (cfg : Cfg) (ro : Bytes) (recorded : BitVec 32 → Bool) (base : Sys) (next : Option CallRecord) :
    Sys := fun h s =>
  if recorded h then
    match next with
    | some r => if r.hash = h then recordSys cfg ro r s else none
    | none => none
  else base h s

/-- Whether the instruction at `s.pc` is a recorded call. -/
def atRecorded (cfg : Cfg) (code : Word → Word) (recorded : BitVec 32 → Bool) (s : St) : Bool :=
  match decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) with
  | some (.callSyscall h) => recorded h
  | _ => false

/-- The state at the top-level `exit`, reached in at most `fuel` steps with every record used. -/
def runRec (cfg : Cfg) (code : Word → Word) (ro : Bytes) (recorded : BitVec 32 → Bool) (base : Sys) :
    Nat → St → List CallRecord → Option St
  | 0, _, _ => none
  | fuel + 1, s, tape =>
    match step cfg code ro (tapeSys cfg ro recorded base tape.head?) s with
    | some (.cont s') =>
      runRec cfg code ro recorded base fuel s' (if atRecorded cfg code recorded s then tape.tail else tape)
    | some (.exit s') => if tape.isEmpty then some s' else none
    | none => none

/-! ## The transcript -/

abbrev Dig := Word × Word × Word × Word

/-- The word some bytes spell, little-endian. -/
def spell (bs : ByteList) : Word := bs.foldr (fun b acc => b.setWidth 64 ||| (acc <<< 8)) 0#64

theorem spell_cons (b : BitVec 8) (bs : ByteList) :
    spell (b :: bs) = b.setWidth 64 ||| (spell bs <<< 8) := rfl

/-- `n` bytes as words, the last padded with zeros. -/
def packBytes : Nat → ByteList → List Word
  | 0, _ => []
  | n + 1, bs => spell (bs.take 8) :: packBytes n (bs.drop 8)

def chunkWords (c : Chunk) : List Word :=
  c.1 :: BitVec.ofNat 64 c.2.length :: packBytes ((c.2.length + 7) / 8) c.2

/-- A record as words: every list is preceded by its length. -/
def CallRecord.words (r : CallRecord) : List Word :=
  [r.hash.setWidth 64, r.spent, r.units, r.r0] ++ BitVec.ofNat 64 r.args.length :: r.args ++
    [BitVec.ofNat 64 r.reads.length, BitVec.ofNat 64 r.writes.length] ++
    (r.reads ++ r.writes).flatMap chunkWords

/-- Four words at a time, the last block padded with zeros. -/
def blocks : Nat → List Word → List Dig
  | 0, _ => []
  | n + 1, ws => (ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64) :: blocks n (ws.drop 4)

/-- A record's blocks. -/
def CallRecord.blocks (r : CallRecord) : List Dig :=
  SbpfWordSem.blocks ((r.words.length + 3) / 4) r.words

/-- The chain over the tape's blocks, closed by the number of blocks. `H` compresses a digest and a
block. -/
def transcript (H : Dig → Dig → Dig) (init : Dig) (tape : List CallRecord) : Dig :=
  let bs := tape.flatMap CallRecord.blocks
  H (bs.foldl H init) (BitVec.ofNat 64 bs.length, 0#64, 0#64, 0#64)

/-! ### Decoding -/

/-- What the runtime's addresses and lengths keep to, and what makes the words of a record decode:
lengths below `2 ^ 64`. -/
structure CallRecord.Small (r : CallRecord) : Prop where
  args : r.args.length < 2 ^ 64
  reads : r.reads.length < 2 ^ 64
  writes : r.writes.length < 2 ^ 64
  chunks : ∀ c ∈ r.reads ++ r.writes, c.2.length < 2 ^ 64

theorem spell_inj : ∀ (n : Nat) {a b : ByteList}, n ≤ 8 → a.length = n → b.length = n →
    spell a =
      spell b → a = b
  | 0, a, b, _, ha, hb, _ => by
    rw [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb]
  | n + 1, [], _, _, ha, _, _ => by cases ha
  | n + 1, _ :: _, [], _, _, hb, _ => by cases hb
  | n + 1, x :: a, y :: b, hn, ha, hb, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    simp only [spell_cons] at h
    have small : ∀ (l : ByteList), l.length = n →
        (spell l).toNat < 2 ^ (8 * n) := by
      clear h ha hb
      intro l hl
      subst hl
      induction l with
      | nil => simp [spell]
      | cons z l ih =>
        have ih := ih (by simp only [List.length_cons] at hn; omega)
        simp only [List.length_cons] at hn ⊢
        rw [spell_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft]
        have hz := z.isLt
        refine Nat.or_lt_two_pow ?_ ?_
        · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          exact Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega))
        · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
          rw [Nat.shiftLeft_eq, show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right ih (by decide)
    have sa := small a ha
    have sb := small b hb
    generalize hA : spell a = A at h sa
    generalize hB : (spell b : Word) = B at h sb
    have bound : (2 : Nat) ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have hxy : x = y := by
      have := congrArg (BitVec.setWidth 8) h
      have z8 : ∀ w : Word, BitVec.setWidth 8 (w <<< 8) = 0#8 := by
        intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
      simpa [BitVec.setWidth_or, z8] using this
    have hAB : A = B := by
      have e := congrArg (fun w : Word => w >>> 8) h
      have up : ∀ (u : BitVec 8) (w : Word), w.toNat < 2 ^ 56 → ((u.setWidth 64 ||| (w <<< 8)) >>> 8) = w := by
        intro u w hw
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_shiftLeft]
        have h1 : u.getLsbD (8 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        rw [h1]
        by_cases h2 : 8 + i < 64
        · simp [h2, show ¬ 8 + i < 8 by omega]
        · have : w.getLsbD i = false := by
            rw [← BitVec.testBit_toNat]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [h2, this]
      simpa [up _ A (by omega), up _ B (by omega)] using e
    rw [hxy, spell_inj n (by omega) ha hb (by rw [hA, hB, hAB])]

theorem packBytes_length : ∀ (n : Nat) (bs : ByteList), (packBytes n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => by simp [packBytes, packBytes_length n]

theorem packBytes_inj : ∀ (n : Nat) {a b : ByteList}, a.length = b.length → a.length ≤ 8 * n →
    packBytes n a = packBytes n b → a = b
  | 0, a, b, h, hn, _ => by
    rw [List.length_eq_zero_iff.mp (by omega : a.length = 0), List.length_eq_zero_iff.mp (by omega : b.length = 0)]
  | n + 1, a, b, h, hn, e => by
    simp only [packBytes, List.cons.injEq] at e
    have h1 : a.take 8 = b.take 8 :=
      spell_inj (a.take 8).length (by simp; omega) rfl (by simp [h]) e.1
    have h2 : a.drop 8 = b.drop 8 := packBytes_inj n (by simp [h]) (by simp; omega) e.2
    rw [← List.take_append_drop 8 a, h1, h2, List.take_append_drop]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem chunkWords_inj {c d : Chunk} {x y : List Word} (hc : c.2.length < 2 ^ 64) (hd : d.2.length < 2 ^ 64)
    (h : chunkWords c ++ x = chunkWords d ++ y) : c = d ∧ x = y := by
  simp only [chunkWords, List.cons_append, List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hl := ofNat_inj hc hd h2
  obtain ⟨h4, h5⟩ := List.append_inj h3 (by simp [packBytes_length, hl])
  rw [← hl] at h4
  exact ⟨Prod.ext h1 (packBytes_inj _ hl (by omega) h4), h5⟩

theorem chunksWords_inj : ∀ {cs ds : List Chunk} {x y : List Word}, cs.length = ds.length →
    (∀ c ∈ cs, c.2.length < 2 ^ 64) → (∀ d ∈ ds, d.2.length < 2 ^ 64) →
    cs.flatMap chunkWords ++ x = ds.flatMap chunkWords ++ y → cs = ds ∧ x = y
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, h, _, _, _ => by cases h
  | _ :: _, [], _, _, h, _, _, _ => by cases h
  | c :: cs, d :: ds, x, y, hl, hc, hd, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := chunkWords_inj (hc c (List.mem_cons_self ..)) (hd d (List.mem_cons_self ..)) h
    obtain ⟨h3, h4⟩ := chunksWords_inj (by simpa using hl) (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun a ha => hd a (List.mem_cons_of_mem _ ha)) h2
    exact ⟨by rw [h1, h3], h4⟩

/-- The words of a record can be read back from any text they begin. -/
theorem CallRecord.words_inj {r q : CallRecord} {x y : List Word} (hr : r.Small) (hq : q.Small)
    (h : r.words ++ x = q.words ++ y) : r = q ∧ x = y := by
  simp only [CallRecord.words, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨h1, h0', h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7⟩ := List.append_inj h5 (ofNat_inj hr.args hq.args h4)
  simp only [List.cons.injEq] at h7
  obtain ⟨h8, h9, h10⟩ := h7
  have e1 := ofNat_inj hr.reads hq.reads h8
  have e2 := ofNat_inj hr.writes hq.writes h9
  obtain ⟨h11, h12⟩ := chunksWords_inj (by simp [e1, e2]) hr.chunks hq.chunks h10
  obtain ⟨h13, h14⟩ := List.append_inj h11 e1
  have h0 : r.hash = q.hash := by
    have := congrArg (BitVec.setWidth 32) h1
    simpa using this
  cases r; cases q
  simp_all

def flat (d : Dig) : List Word := [d.1, d.2.1, d.2.2.1, d.2.2.2]

theorem blocks_flat : ∀ (n : Nat) (ws : List Word), ws.length ≤ 4 * n →
    (blocks n ws).flatMap flat = ws ++ List.replicate (4 * n - ws.length) 0#64
  | 0, ws, h => by
    rw [List.length_eq_zero_iff.mp (by omega : ws.length = 0)]; rfl
  | n + 1, ws, h => by
    have ih := blocks_flat n (ws.drop 4) (by simp; omega)
    simp only [blocks, List.flatMap_cons, ih, flat]
    match ws, h with
    | [], _ => simp [List.replicate_succ, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
    | [a], _ => simp [List.replicate_succ, show 4 * (n + 1) - 1 = 4 * n + 1 + 1 + 1 by omega]
    | [a, b], _ => simp [List.replicate_succ, show 4 * (n + 1) - 2 = 4 * n + 1 + 1 by omega]
    | [a, b, c], _ => simp [List.replicate_succ, show 4 * (n + 1) - 3 = 4 * n + 1 by omega]
    | a :: b :: c :: d :: ws, _ =>
      simp [show 4 * (n + 1) - (ws.length + 1 + 1 + 1 + 1) = 4 * n - ws.length by omega]

theorem CallRecord.blocks_flat (r : CallRecord) : ∃ k, r.blocks.flatMap flat = r.words ++ List.replicate k 0#64 ∧
    k = 4 * ((r.words.length + 3) / 4) - r.words.length :=
  ⟨_, SbpfWordSem.blocks_flat _ _ (by omega), rfl⟩

theorem CallRecord.words_ne (r : CallRecord) : 0 < r.words.length := by simp [CallRecord.words]

/-- The tape can be read back from its blocks. -/
theorem tape_inj : ∀ {t u : List CallRecord}, (∀ r ∈ t, r.Small) → (∀ r ∈ u, r.Small) →
    t.flatMap CallRecord.blocks = u.flatMap CallRecord.blocks → t = u
  | [], [], _, _, _ => rfl
  | [], r :: u, _, _, h => by
    have := congrArg (fun x => (x.flatMap flat).length) h
    obtain ⟨k, hk, -⟩ := r.blocks_flat
    simp [List.flatMap_append, hk] at this
    have := r.words_ne; omega
  | r :: t, [], _, _, h => by
    have := congrArg (fun x => (x.flatMap flat).length) h
    obtain ⟨k, hk, -⟩ := r.blocks_flat
    simp [List.flatMap_append, hk] at this
    have h0 := r.words_ne
    rw [this.1] at h0; cases h0
  | r :: t, q :: u, ht, hu, h => by
    simp only [List.flatMap_cons] at h
    have hf := congrArg (fun x => x.flatMap flat) h
    obtain ⟨k, hk, -⟩ := r.blocks_flat
    obtain ⟨l, hl, -⟩ := q.blocks_flat
    simp only [List.flatMap_append, hk, hl, List.append_assoc] at hf
    obtain ⟨e, -⟩ := CallRecord.words_inj (ht r (List.mem_cons_self ..)) (hu q (List.mem_cons_self ..)) hf
    subst e
    rw [tape_inj (fun a ha => ht a (List.mem_cons_of_mem _ ha)) (fun a ha => hu a (List.mem_cons_of_mem _ ha))
      (List.append_cancel_left h)]

/-- Two inputs of the compression function with one output. -/
def Collision (H : Dig → Dig → Dig) : Prop := ∃ a b c d, (a, b) ≠ (c, d) ∧ H a b = H c d

theorem snoc_of_length {α : Type} {a : List α} {n : Nat} (h : a.length = n + 1) : ∃ b x, a = b ++ [x] :=
  have ne : a ≠ [] := fun e => by rw [e] at h; cases h
  ⟨a.dropLast, a.getLast ne, (List.dropLast_concat_getLast ne).symm⟩

theorem foldl_binds {H : Dig → Dig → Dig} (init : Dig) : ∀ (n : Nat) {a b : List Dig}, a.length = n →
    b.length = n → a.foldl H init = b.foldl H init → a = b ∨ Collision H
  | 0, a, b, ha, hb, _ => .inl (by rw [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb])
  | n + 1, a, b, ha, hb, h => by
    obtain ⟨a', x, rfl⟩ := snoc_of_length ha
    obtain ⟨b', y, rfl⟩ := snoc_of_length hb
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ha hb h ⊢
    by_cases e : (a'.foldl H init, x) = (b'.foldl H init, y)
    · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      exact (foldl_binds init n ha hb e1).imp (fun e => by rw [e]) id
    · exact .inr ⟨_, _, _, _, e, h⟩

/-- **A transcript names its records**: two tapes with one transcript are the same tape, or give a
collision of the compression function. -/
theorem transcript_binds {H : Dig → Dig → Dig} {init : Dig} {t u : List CallRecord}
    (ht : ∀ r ∈ t, r.Small) (hu : ∀ r ∈ u, r.Small) (lt : (t.flatMap CallRecord.blocks).length < 2 ^ 64)
    (lu : (u.flatMap CallRecord.blocks).length < 2 ^ 64) (h : transcript H init t = transcript H init u) :
    t = u ∨ Collision H := by
  unfold transcript at h
  dsimp only at h
  by_cases e : (((t.flatMap CallRecord.blocks).foldl H init,
      ((BitVec.ofNat 64 (t.flatMap CallRecord.blocks).length, 0#64, 0#64, 0#64) : Dig))) =
      ((u.flatMap CallRecord.blocks).foldl H init,
      ((BitVec.ofNat 64 (u.flatMap CallRecord.blocks).length, 0#64, 0#64, 0#64) : Dig))
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hl := ofNat_inj lt lu (Prod.mk.inj e2).1
    exact (foldl_binds init _ hl rfl e1).imp (tape_inj ht hu) id
  · exact .inr ⟨_, _, _, _, e, h⟩

end PanZk.Zkvm.SbpfWordSem

#assert_std_axioms PanZk.Zkvm.SbpfWordSem.transcript_binds

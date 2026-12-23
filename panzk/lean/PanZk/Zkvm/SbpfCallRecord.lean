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

The tape is laid out in cells of two words (`CallRecord.cells`), and `transcript` is a hash chain over
them, the chain `sbpf_code_hash` computes over the code. Two tapes with one transcript are equal, or give a
collision among the inputs compressed for them (`transcript_binds`), so a digest in the statement of a run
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
abbrev Cell := Word × Word

/-- The word some bytes spell, little-endian. -/
def spell (bs : ByteList) : Word := bs.foldr (fun b acc => b.setWidth 64 ||| (acc <<< 8)) 0#64

theorem spell_cons (b : BitVec 8) (bs : ByteList) :
    spell (b :: bs) = b.setWidth 64 ||| (spell bs <<< 8) := rfl

/-- Sixteen bytes to a cell, the last padded with zeros. -/
def packCells : Nat → ByteList → List Cell
  | 0, _ => []
  | n + 1, bs => (spell (bs.take 8), spell ((bs.drop 8).take 8)) :: packCells n (bs.drop 16)

/-- What a chunk is to its record. -/
inductive Role where
  | read
  | write
  deriving DecidableEq

def Role.code : Role → Nat
  | .read => 1
  | .write => 2

/-- A chunk's address, its length with its role above bit 62, and its bytes. -/
def chunkCells (c : Role × Chunk) : List Cell :=
  (c.2.1, BitVec.ofNat 64 (c.2.2.length + c.1.code * 2 ^ 62)) :: packCells ((c.2.2.length + 15) / 16) c.2.2

def CallRecord.chunks (r : CallRecord) : List (Role × Chunk) := r.reads.map (.read, ·) ++ r.writes.map (.write, ·)

/-- A record's cells: number and position, units and arguments, the chunks read, the chunks written, and
`r0` beside a zero, which is no chunk's second word. -/
def CallRecord.cells (r : CallRecord) : List Cell :=
  let a := fun i => r.args.getD i 0#64
  (r.hash.setWidth 64, r.spent) :: (r.units, a 0) :: (a 1, a 2) :: (a 3, a 4) ::
    (r.chunks.flatMap chunkCells ++ [(r.r0, 0#64)])

/-- The tape's cells, and one of zeros after them. -/
def tapeCells (tape : List CallRecord) : List Cell := tape.flatMap CallRecord.cells ++ [(0#64, 0#64)]

/-- The chain from cell `i` on: each step hashes the digest, the cell and its index. -/
def chain (H : Dig → Dig → Dig) : Nat → Dig → List Cell → Dig
  | _, d, [] => d
  | i, d, c :: cs => chain H (i + 1) (H d (c.1, c.2, BitVec.ofNat 64 i, 1#64)) cs

/-- `"SBPFCALL"`. -/
def domCalls : Word := 0x5342504643414C4C#64

/-- The chain over the tape's cells, closed by their number. `H` compresses a digest and a block. -/
def transcript (H : Dig → Dig → Dig) (init : Dig) (tape : List CallRecord) : Dig :=
  let cs := tapeCells tape
  H (chain H 0 init cs) (BitVec.ofNat 64 cs.length, domCalls, 0#64, 0#64)

/-! ### Decoding -/

/-- What makes the cells of a record decode: five arguments, and lengths below `2 ^ 62`. -/
structure CallRecord.Small (r : CallRecord) : Prop where
  args : r.args.length = 5
  chunks : ∀ c ∈ r.reads ++ r.writes, c.2.length < 2 ^ 62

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

theorem packCells_length : ∀ (n : Nat) (bs : ByteList), (packCells n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => by simp [packCells, packCells_length n]

theorem packCells_inj : ∀ (n : Nat) {a b : ByteList}, a.length = b.length → a.length ≤ 16 * n →
    packCells n a = packCells n b → a = b
  | 0, a, b, h, hn, _ => by
    rw [List.length_eq_zero_iff.mp (by omega : a.length = 0), List.length_eq_zero_iff.mp (by omega : b.length = 0)]
  | n + 1, a, b, h, hn, e => by
    simp only [packCells, List.cons.injEq, Prod.mk.injEq] at e
    have h1 : a.take 8 = b.take 8 :=
      spell_inj (a.take 8).length (by simp; omega) rfl (by simp [h]) e.1.1
    have h2 : (a.drop 8).take 8 = (b.drop 8).take 8 :=
      spell_inj ((a.drop 8).take 8).length (by simp; omega) rfl (by simp [h]) e.1.2
    have h3 : a.drop 16 = b.drop 16 := packCells_inj n (by simp [h]) (by simp; omega) e.2
    have split : ∀ l : ByteList, l = l.take 8 ++ ((l.drop 8).take 8 ++ l.drop 16) := by
      intro l
      have : l.drop 16 = (l.drop 8).drop 8 := by simp
      rw [this, List.take_append_drop, List.take_append_drop]
    rw [split a, split b, h1, h2, h3]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem Role.code_lt (r : Role) : r.code = 1 ∨ r.code = 2 := by cases r <;> simp [Role.code]

theorem chunkCells_inj {c d : Role × Chunk} {x y : List Cell} (hc : c.2.2.length < 2 ^ 62)
    (hd : d.2.2.length < 2 ^ 62) (h : chunkCells c ++ x = chunkCells d ++ y) : c = d ∧ x = y := by
  simp only [chunkCells, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have rc := c.1.code_lt
  have rd := d.1.code_lt
  have hl := ofNat_inj (by omega) (by omega) h2
  have hlen : c.2.2.length = d.2.2.length := by omega
  have hrole : c.1 = d.1 := by
    have : c.1.code = d.1.code := by omega
    revert this
    cases c.1 <;> cases d.1 <;> simp [Role.code]
  obtain ⟨h4, h5⟩ := List.append_inj h3 (by simp [packCells_length, hlen])
  rw [← hlen] at h4
  exact ⟨Prod.ext hrole (Prod.ext h1 (packCells_inj _ hlen (by omega) h4)), h5⟩

theorem tag_ne (c : Role × Chunk) (hc : c.2.2.length < 2 ^ 62) :
    BitVec.ofNat 64 (c.2.2.length + c.1.code * 2 ^ 62) ≠ 0#64 := by
  intro h
  have rc := c.1.code_lt
  have := ofNat_inj (b := 0) (by omega) (by omega) h
  omega

/-- The chunks up to the first cell with a zero second word. -/
theorem chunksCells_inj : ∀ {cs ds : List (Role × Chunk)} {u v : Word} {x y : List Cell},
    (∀ c ∈ cs, c.2.2.length < 2 ^ 62) → (∀ d ∈ ds, d.2.2.length < 2 ^ 62) →
    cs.flatMap chunkCells ++ (u, 0#64) :: x = ds.flatMap chunkCells ++ (v, 0#64) :: y → cs = ds ∧ u = v ∧ x = y
  | [], [], _, _, _, _, _, _, h => by simpa using h
  | [], d :: ds, _, _, _, _, _, hd, h => by
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, chunkCells, List.cons_append,
      List.cons.injEq, Prod.mk.injEq] at h
    exact absurd h.1.2.symm (tag_ne d (hd d (List.mem_cons_self ..)))
  | c :: cs, [], _, _, _, _, hc, _, h => by
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, chunkCells, List.cons_append,
      List.cons.injEq, Prod.mk.injEq] at h
    exact absurd h.1.2 (tag_ne c (hc c (List.mem_cons_self ..)))
  | c :: cs, d :: ds, _, _, _, _, hc, hd, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := chunkCells_inj (hc c (List.mem_cons_self ..)) (hd d (List.mem_cons_self ..)) h
    obtain ⟨h3, h4⟩ := chunksCells_inj (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun a ha => hd a (List.mem_cons_of_mem _ ha)) h2
    exact ⟨by rw [h1, h3], h4⟩

theorem chunks_inj {r q : CallRecord} (h : r.chunks = q.chunks) : r.reads = q.reads ∧ r.writes = q.writes := by
  have pick : ∀ (k : Role) (a b : List Chunk),
      ((a.map (Role.read, ·) ++ b.map (Role.write, ·)).filterMap fun c => if c.1 = k then some c.2 else none) =
        if k = .read then a else b := by
    intro k a b
    rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    cases k <;> simp [Function.comp_def]
  have h1 := congrArg (·.filterMap fun c => if c.1 = Role.read then some c.2 else none) h
  have h2 := congrArg (·.filterMap fun c => if c.1 = Role.write then some c.2 else none) h
  simp only [CallRecord.chunks, pick] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- A record can be read back from any cells it begins. -/
theorem CallRecord.cells_inj {r q : CallRecord} {x y : List Cell} (hr : r.Small) (hq : q.Small)
    (h : r.cells ++ x = q.cells ++ y) : r = q ∧ x = y := by
  simp only [CallRecord.cells, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, a0⟩, ⟨a1, a2⟩, ⟨a3, a4⟩, h4⟩ := h
  have small : ∀ {r : CallRecord}, r.Small → ∀ c ∈ r.chunks, c.2.2.length < 2 ^ 62 := by
    intro r hr c hc
    simp only [CallRecord.chunks, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact hr.chunks k (List.mem_append_left _ hk)
    · exact hr.chunks k (List.mem_append_right _ hk)
  obtain ⟨h5, h6, h7⟩ := chunksCells_inj (small hr) (small hq) h4
  obtain ⟨h8, h9⟩ := chunks_inj h5
  have h0 : r.hash = q.hash := by
    have := congrArg (BitVec.setWidth 32) h1
    simpa using this
  have ha : r.args = q.args := by
    apply List.ext_getElem (hr.args.trans hq.args.symm)
    intro i h1 h2
    have e : ∀ (l : List Word) (hi : i < l.length), l[i] = l.getD i 0#64 := by
      intro l hi; simp [hi]
    rw [e _ h1, e _ h2]
    have : i < 5 := by rw [← hr.args]; exact h1
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨?_, h7⟩
  cases r; cases q
  simp_all

/-- The tape can be read back from its cells. -/
theorem tape_inj : ∀ {t u : List CallRecord}, (∀ r ∈ t, r.Small) → (∀ r ∈ u, r.Small) →
    t.flatMap CallRecord.cells = u.flatMap CallRecord.cells → t = u
  | [], [], _, _, _ => rfl
  | [], r :: u, _, _, h => by simp [CallRecord.cells] at h
  | r :: t, [], _, _, h => by simp [CallRecord.cells] at h
  | r :: t, q :: u, ht, hu, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨rfl, h'⟩ := CallRecord.cells_inj (ht r (List.mem_cons_self ..)) (hu q (List.mem_cons_self ..)) h
    rw [tape_inj (fun a ha => ht a (List.mem_cons_of_mem _ ha)) (fun a ha => hu a (List.mem_cons_of_mem _ ha)) h']

/-- What the chain from `d` at index `i` over `cs` compresses. -/
def chainInputs (H : Dig → Dig → Dig) : Nat → Dig → List Cell → List (Dig × Dig)
  | _, _, [] => []
  | i, d, c :: cs =>
    (d, (c.1, c.2, BitVec.ofNat 64 i, 1#64)) :: chainInputs H (i + 1) (H d (c.1, c.2, BitVec.ofNat 64 i, 1#64)) cs

/-- What the digest of the cells `cs` compresses: the chain and the closing block with their number. -/
def closedInputs (H : Dig → Dig → Dig) (init : Dig) (cs : List Cell) : List (Dig × Dig) :=
  (chain H 0 init cs, (BitVec.ofNat 64 cs.length, domCalls, 0#64, 0#64)) :: chainInputs H 0 init cs

/-- Two different inputs among `qs` that `H` compresses to one digest. -/
def CollisionIn (H : Dig → Dig → Dig) (qs : List (Dig × Dig)) : Prop :=
  ∃ p ∈ qs, ∃ q ∈ qs, p ≠ q ∧ H p.1 p.2 = H q.1 q.2

theorem CollisionIn.mono {H : Dig → Dig → Dig} {qs qs' : List (Dig × Dig)} (h : CollisionIn H qs)
    (hs : ∀ q ∈ qs, q ∈ qs') : CollisionIn H qs' := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  exact ⟨p, hs p hp, q, hs q hq, hpq⟩

theorem chain_binds {H : Dig → Dig → Dig} : ∀ {a b : List Cell} (i : Nat) (d e : Dig), a.length = b.length →
    chain H i d a = chain H i e b →
    (d = e ∧ a = b) ∨ CollisionIn H (chainInputs H i d a ++ chainInputs H i e b)
  | [], [], _, _, _, _, h => .inl ⟨h, rfl⟩
  | [], _ :: _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h
  | x :: a, y :: b, i, d, e, hl, h => by
    simp only [chain] at h
    rcases chain_binds (i + 1) _ _ (by simpa using hl) h with ⟨h1, h2⟩ | c
    · by_cases same : (d, ((x.1, x.2, BitVec.ofNat 64 i, 1#64) : Dig)) = (e, (y.1, y.2, BitVec.ofNat 64 i, 1#64))
      · simp only [Prod.mk.injEq, and_true] at same
        exact .inl ⟨same.1, by rw [h2, Prod.ext same.2.1 same.2.2]⟩
      · exact .inr ⟨_, List.mem_append_left _ List.mem_cons_self, _,
          List.mem_append_right _ List.mem_cons_self, same, h1⟩
    · refine .inr (c.mono fun q hq => ?_)
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)

/-- **A digest of cells names the cells**: two lists of cells with one closed digest are the same
list, or two of the inputs compressed for them collide. -/
theorem closed_binds {H : Dig → Dig → Dig} {init : Dig} {a b : List Cell} (la : a.length < 2 ^ 64)
    (lb : b.length < 2 ^ 64)
    (h : H (chain H 0 init a) (BitVec.ofNat 64 a.length, domCalls, 0#64, 0#64) =
      H (chain H 0 init b) (BitVec.ofNat 64 b.length, domCalls, 0#64, 0#64)) :
    a = b ∨ CollisionIn H (closedInputs H init a ++ closedInputs H init b) := by
  by_cases e : (chain H 0 init a, ((BitVec.ofNat 64 a.length, domCalls, 0#64, 0#64) : Dig)) =
      (chain H 0 init b, (BitVec.ofNat 64 b.length, domCalls, 0#64, 0#64))
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine (chain_binds 0 _ _ (ofNat_inj la lb (Prod.mk.inj e2).1) e1).imp (·.2) fun c => c.mono fun q hq => ?_
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  · exact .inr ⟨_, List.mem_append_left _ List.mem_cons_self, _,
      List.mem_append_right _ List.mem_cons_self, e, h⟩

/-- **A transcript names its records**: two tapes with one transcript are the same tape, or two of
the inputs compressed for the two transcripts collide. -/
theorem transcript_binds {H : Dig → Dig → Dig} {init : Dig} {t u : List CallRecord}
    (ht : ∀ r ∈ t, r.Small) (hu : ∀ r ∈ u, r.Small) (lt : (tapeCells t).length < 2 ^ 64)
    (lu : (tapeCells u).length < 2 ^ 64) (h : transcript H init t = transcript H init u) :
    t = u ∨ CollisionIn H (closedInputs H init (tapeCells t) ++ closedInputs H init (tapeCells u)) :=
  (closed_binds lt lu h).imp (fun h => tape_inj ht hu (List.append_cancel_right h)) id

end PanZk.Zkvm.SbpfWordSem

#assert_std_axioms PanZk.Zkvm.SbpfWordSem.transcript_binds

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallBook
import PanZk.Zkvm.SbpfChipletSound.OpTab

/-!
# `PanZk.Zkvm.SbpfChipletSound.Statement`: what a proof of an sBPF run is about

`Stmt` is what a verifier knows of a run: the program, the layout, the entry registers, the touched words
before and after, the call records, the result. `Stmt.root` is the settled root it computes from them, and
`Stmt.blocks` the inputs of the compression function it computes that root with.

`Clash`: a block of the verifier's and another block, hashed in the trace, with one digest. A trace holds
finitely many hashed blocks and the verifier's are a list, so this is an exhibited collision, not the
existence of one. `ZeroBlock`: one of those blocks has the all-zero digest, which stands for a run that
touches no word. `Broken` is either.

`Proves`: the conclusion about a run of `PanZk.Zkvm.SbpfWordSem`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-! ## The compression function -/

def words (d : Dig) : List Word := [d.1, d.2.1, d.2.2.1, d.2.2.2]

/-- The sponge relation of a book's semantics is the function `H` from two digests' worth of words to one. -/
structure IsHash (H : Dig → Dig → Dig) (sponge : SpongeRel) : Prop where
  out : ∀ a b r : Dig, sponge (words a ++ words b ++ words r) → r = H a b

/-- The block `(a, b)` was hashed in the trace. -/
def Queried (H : Dig → Dig → Dig) (sponge : SpongeRel) (x : Dig × Dig) : Prop :=
  sponge (words x.1 ++ words x.2 ++ words (H x.1 x.2))

/-- One of the blocks `bs` and a different block hashed in the trace have one digest. -/
def Clash (H : Dig → Dig → Dig) (sponge : SpongeRel) (bs : List (Dig × Dig)) : Prop :=
  ∃ x ∈ bs, ∃ y, Queried H sponge y ∧ y ≠ x ∧ H y.1 y.2 = H x.1 x.2

/-- One of the blocks `bs`, or a block hashed in the trace, has the digest of four zero words. -/
def ZeroBlock (H : Dig → Dig → Dig) (sponge : SpongeRel) (bs : List (Dig × Dig)) : Prop :=
  ∃ x, (x ∈ bs ∨ Queried H sponge x) ∧ H x.1 x.2 = (0#64, 0#64, 0#64, 0#64)

/-- The trace and the verifier's blocks `bs` exhibit a collision, or a block with the zero digest. -/
def Broken (H : Dig → Dig → Dig) (sponge : SpongeRel) (bs : List (Dig × Dig)) : Prop :=
  Clash H sponge bs ∨ ZeroBlock H sponge bs

theorem eq_of_no_clash {H : Dig → Dig → Dig} {sponge : SpongeRel} {bs : List (Dig × Dig)} (h : ¬ Clash H sponge bs)
    {a b c d : Dig} (hq : Queried H sponge (a, b)) (hm : (c, d) ∈ bs) (e : H a b = H c d) : a = c ∧ b = d := by
  by_cases h' : ((a, b) : Dig × Dig) = (c, d)
  · exact Prod.mk.inj h'
  · exact absurd ⟨_, hm, _, hq, h', e⟩ h

/-! ## Chains of cells -/

/-- A chain over cells: each step hashes the digest, the cell, its index and `tag`. -/
def chainT (H : Dig → Dig → Dig) (tag : Word) : Nat → Dig → List Cell → Dig
  | _, d, [] => d
  | i, d, c :: cs => chainT H tag (i + 1) (H d (c.1, c.2, BitVec.ofNat 64 i, tag)) cs

/-- The blocks of `chainT`. -/
def chainBlocks (H : Dig → Dig → Dig) (tag : Word) : Nat → Dig → List Cell → List (Dig × Dig)
  | _, _, [] => []
  | i, d, c :: cs => (d, (c.1, c.2, BitVec.ofNat 64 i, tag)) :: chainBlocks H tag (i + 1) (H d (c.1, c.2, BitVec.ofNat 64 i, tag)) cs

theorem chain_eq_chainT (H : Dig → Dig → Dig) : ∀ (cs : List Cell) (i : Nat) (d : Dig), chain H i d cs = chainT H 1#64 i d cs
  | [], _, _ => rfl
  | _ :: cs, i, _ => chain_eq_chainT H cs (i + 1) _

/-- **Two chains with one digest are over the same cells**, when the blocks of the first were hashed in the
trace and do not clash with the second's. -/
theorem chainT_inj {H : Dig → Dig → Dig} {sponge : SpongeRel} {tag : Word} {bs : List (Dig × Dig)} (h : ¬ Clash H sponge bs) :
    ∀ {a b : List Cell} (i : Nat) (d e : Dig), a.length = b.length →
      (∀ x ∈ chainBlocks H tag i d a, Queried H sponge x) → (∀ x ∈ chainBlocks H tag i e b, x ∈ bs) →
      chainT H tag i d a = chainT H tag i e b → d = e ∧ a = b
  | [], [], _, _, _, _, _, _, e => ⟨e, rfl⟩
  | [], _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by cases hl
  | x :: a, y :: b, i, d, e, hl, hq, hm, he => by
    obtain ⟨h1, h2⟩ := chainT_inj h (i + 1) _ _ (by simpa using hl) (fun z hz => hq z (List.mem_cons_of_mem _ hz))
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) he
    obtain ⟨h3, h4⟩ := eq_of_no_clash h (hq _ List.mem_cons_self) (hm _ List.mem_cons_self) h1
    simp only [Prod.mk.injEq] at h4
    exact ⟨h3, by rw [h2, Prod.ext h4.1 h4.2.1]⟩

theorem chainT_snoc (H : Dig → Dig → Dig) (tag : Word) (c : Cell) : ∀ (a : List Cell) (i : Nat) (d : Dig),
    chainT H tag i d (a ++ [c]) = H (chainT H tag i d a) (c.1, c.2, BitVec.ofNat 64 (i + a.length), tag)
  | [], _, _ => rfl
  | x :: a, i, d => by
    rw [List.cons_append, chainT, chainT, chainT_snoc H tag c a, List.length_cons, show i + 1 + a.length = i + (a.length + 1) by omega]

theorem chainBlocks_snoc (H : Dig → Dig → Dig) (tag : Word) (c : Cell) : ∀ (a : List Cell) (i : Nat) (d : Dig),
    (chainT H tag i d a, ((c.1, c.2, BitVec.ofNat 64 (i + a.length), tag) : Dig)) ∈ chainBlocks H tag i d (a ++ [c])
  | [], _, _ => List.mem_cons_self
  | x :: a, i, d => by
    rw [List.cons_append, chainT, chainBlocks, List.length_cons, show i + (a.length + 1) = i + 1 + a.length by omega]
    exact List.mem_cons_of_mem _ (chainBlocks_snoc H tag c a (i + 1) _)

/-- **Two chains with one digest have one length**: the last block of each holds its index. -/
theorem chainT_length {H : Dig → Dig → Dig} {sponge : SpongeRel} {tag : Word} {bs : List (Dig × Dig)} (h : ¬ Clash H sponge bs)
    {a b : List Cell} (d e : Dig) (ha : a ≠ []) (hb : b ≠ []) (la : a.length < 2 ^ 64) (lb : b.length < 2 ^ 64)
    (hq : ∀ x ∈ chainBlocks H tag 0 d a, Queried H sponge x) (hm : ∀ x ∈ chainBlocks H tag 0 e b, x ∈ bs)
    (he : chainT H tag 0 d a = chainT H tag 0 e b) : a.length = b.length := by
  obtain ⟨a, x, rfl⟩ : ∃ l x, a = l ++ [x] := ⟨_, _, (List.dropLast_concat_getLast ha).symm⟩
  obtain ⟨b, y, rfl⟩ : ∃ l y, b = l ++ [y] := ⟨_, _, (List.dropLast_concat_getLast hb).symm⟩
  rw [chainT_snoc, chainT_snoc] at he
  have h2 := (eq_of_no_clash h (hq _ (chainBlocks_snoc ..)) (hm _ (chainBlocks_snoc ..)) he).2
  simp only [Prod.mk.injEq, Nat.zero_add] at h2
  simp only [List.length_append, List.length_singleton] at la lb ⊢
  rw [ofNat_inj (by omega) (by omega) h2.2.2.1]

/-- A chain over at least one cell has a block with its digest. -/
theorem chainT_last {H : Dig → Dig → Dig} {tag : Word} {a : List Cell} (d : Dig) (ha : a ≠ []) :
    ∃ x ∈ chainBlocks H tag 0 d a, H x.1 x.2 = chainT H tag 0 d a := by
  obtain ⟨a, x, rfl⟩ : ∃ l x, a = l ++ [x] := ⟨_, _, (List.dropLast_concat_getLast ha).symm⟩
  exact ⟨_, chainBlocks_snoc H tag x a 0 d, (chainT_snoc H tag x a 0 d).symm⟩

/-- The `n` cells of the heap from `at_`. -/
def heapCells (mem : Heap) (at_ : Word) (n : Nat) : List Cell := (List.range n).map fun i => mem (at_ + BitVec.ofNat 64 i)

theorem heapCells_length (mem : Heap) (at_ : Word) (n : Nat) : (heapCells mem at_ n).length = n := by simp [heapCells]

theorem heapCells_succ (mem : Heap) (at_ : Word) (n : Nat) :
    heapCells mem at_ (n + 1) = mem at_ :: heapCells mem (at_ + 1#64) n := by
  unfold heapCells
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, BitVec.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  show mem (at_ + BitVec.ofNat 64 (i + 1)) = mem (at_ + 1#64 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-! ## The digests of a run -/

def zeroD : Dig := (0#64, 0#64, 0#64, 0#64)

/-- The block a program's chain starts from. -/
def seedBlock (ver numSlots entry roLen textVaddr roVaddr gaps : Word) : Dig × Dig :=
  ((domSbpfProg, ver, numSlots, entry), (roLen, textVaddr, roVaddr, gaps))

/-- The blocks of the entry state's digest: `r1 .. r10`, the lengths of the stack, the heap and the input,
and the invocation depth. -/
def regsBlocks (H : Dig → Dig → Dig) (r : Nat → Word) (stackLen heapLen inputLen height : Word) : List (Dig × Dig) :=
  let b0 : Dig × Dig := ((domSbpfRegs, r 1, r 2, r 3), (r 4, r 5, r 6, r 7))
  let b1 : Dig × Dig := (H b0.1 b0.2, (r 8, r 9, r 10, 0#64))
  [b0, b1, (H b1.1 b1.2, (stackLen, heapLen, inputLen, height))]

def regsDigest (H : Dig → Dig → Dig) (r : Nat → Word) (stackLen heapLen inputLen height : Word) : Dig :=
  H (H (H (domSbpfRegs, r 1, r 2, r 3) (r 4, r 5, r 6, r 7)) (r 8, r 9, r 10, 0#64)) (stackLen, heapLen, inputLen, height)

/-- `H` as the sponge of `sbpfSettledRoot`. -/
def asSponge (H : Dig → Dig → Dig) : SbpfSponge64 := fun x =>
  H (x.1, x.2.1, x.2.2.1, x.2.2.2.1) (x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2)

/-- The digest of the call records' chain `t` over `n` cells. -/
def callsBlock (t : Dig) (n : Word) : Dig × Dig := (t, (n, domCalls, 0#64, 0#64))

/-- The settled root of a run, from the digests of its parts. -/
def rootOf (H : Dig → Dig → Dig) (prog regs pre post : Dig) (ver exit cu : Word) (bus : SbpfHash384) (calls : Dig) : Dig :=
  H (sbpfSettledRoot (asSponge H) prog regs pre post ver exit cu bus) calls

/-- The blocks of `rootOf`. -/
def rootBlocks (H : Dig → Dig → Dig) (prog regs pre post : Dig) (ver exit cu : Word) (bus : SbpfHash384) (calls : Dig) :
    List (Dig × Dig) :=
  let lo : Dig × Dig := ((domSbpfSettled, ver, exit, cu), (bus.1, bus.2.1, bus.2.2.1, bus.2.2.2.1))
  let hi : Dig × Dig := ((domSbpfSettled ^^^ 1#64, bus.2.2.2.2.1, bus.2.2.2.2.2, 0#64), H lo.1 lo.2)
  [(prog, regs), (pre, post), (H prog regs, H pre post), lo, hi, (H (H prog regs) (H pre post), H hi.1 hi.2),
    (sbpfSettledRoot (asSponge H) prog regs pre post ver exit cu bus, calls)]

/-- **The parts of a root.** -/
theorem rootOf_inj {H : Dig → Dig → Dig} {sponge : SpongeRel} {bs : List (Dig × Dig)} (h : ¬ Clash H sponge bs)
    {p r a z p' r' a' z' c c' : Dig} {v e u v' e' u' : Word} {b b' : SbpfHash384}
    (hq : ∀ x ∈ rootBlocks H p r a z v e u b c, Queried H sponge x) (hm : ∀ x ∈ rootBlocks H p' r' a' z' v' e' u' b' c', x ∈ bs)
    (he : rootOf H p r a z v e u b c = rootOf H p' r' a' z' v' e' u' b' c') :
    p = p' ∧ r = r' ∧ a = a' ∧ z = z' ∧ v = v' ∧ e = e' ∧ u = u' ∧ c = c' := by
  simp only [rootBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq hm
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  obtain ⟨g1, g2⟩ := eq_of_no_clash h q7 m7 he
  obtain ⟨g3, g4⟩ := eq_of_no_clash h q6 m6 g1
  obtain ⟨g5, g6⟩ := eq_of_no_clash h q3 m3 g3
  obtain ⟨g7, g8⟩ := eq_of_no_clash h q1 m1 g5
  obtain ⟨g9, g10⟩ := eq_of_no_clash h q2 m2 g6
  obtain ⟨_, g11⟩ := eq_of_no_clash h q5 m5 g4
  obtain ⟨g12, _⟩ := eq_of_no_clash h q4 m4 g11
  simp only [Prod.mk.injEq] at g12
  exact ⟨g7, g8, g9, g10, g12.2.1, g12.2.2.1, g12.2.2.2, g2⟩

/-! ## The statement -/

/-- A touched word: its address, its value before the run and after it. -/
structure Touched where
  addr : Word
  before : Word
  after : Word
  deriving DecidableEq, Repr

/-- What a verifier knows of a run. `regs` gives `r1 .. r10`; `r0` starts at zero. -/
structure Stmt where
  ver : Version
  code : List Word
  entry : Word
  ro : ByteList
  textVaddr : Word
  roVaddr : Word
  gaps : Bool
  regs : Nat → Word
  stackLen : Word
  heapLen : Word
  inputLen : Word
  height : Word
  dict : List Touched
  tape : List CallRecord
  exitCode : Word
  cuUsed : Word
  bus : SbpfHash384

namespace Stmt

variable (st : Stmt) (H : Dig → Dig → Dig)

def gapsW : Word := if st.gaps then 1#64 else 0#64
def numSlots : Word := BitVec.ofNat 64 st.code.length
def roLen : Word := BitVec.ofNat 64 st.ro.length

/-- The code, two slots to a cell. -/
def codeCells : List Cell :=
  (List.range ((st.code.length + 1) / 2)).map fun i => (st.code.getD (2 * i) 0#64, st.code.getD (2 * i + 1) 0#64)

/-- The code's cells and the read-only bytes'. -/
def progCells : List Cell := st.codeCells ++ packCells ((st.ro.length + 15) / 16) st.ro

def seed : Dig × Dig := seedBlock st.ver.toWord st.numSlots st.entry st.roLen st.textVaddr st.roVaddr st.gapsW
def progDigest : Dig := chainT H 1#64 0 (H st.seed.1 st.seed.2) st.progCells
def regsD : Dig := regsDigest H st.regs st.stackLen st.heapLen st.inputLen st.height
def preCells : List Cell := st.dict.map fun t => (t.addr, t.before)
def postCells : List Cell := st.dict.map fun t => (t.addr, t.after)
def preDigest : Dig := chainT H 1#64 0 zeroD st.preCells
def postDigest : Dig := chainT H 2#64 0 zeroD st.postCells
def callsDigest : Dig := transcript H (domCalls, 0#64, 0#64, 0#64) st.tape

/-- The settled root the verifier computes. -/
def root : Dig := rootOf H (st.progDigest H) (st.regsD H) (st.preDigest H) (st.postDigest H) st.ver.toWord st.exitCode
  st.cuUsed st.bus (st.callsDigest H)

/-- The blocks it hashes for that. -/
def blocks : List (Dig × Dig) :=
  rootBlocks H (st.progDigest H) (st.regsD H) (st.preDigest H) (st.postDigest H) st.ver.toWord st.exitCode st.cuUsed st.bus
      (st.callsDigest H) ++
    (st.seed :: chainBlocks H 1#64 0 (H st.seed.1 st.seed.2) st.progCells) ++
    regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height ++
    chainBlocks H 1#64 0 zeroD st.preCells ++ chainBlocks H 2#64 0 zeroD st.postCells ++
    (callsBlock (chainT H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape)) (BitVec.ofNat 64 (tapeCells st.tape).length) ::
      chainBlocks H 1#64 0 (domCalls, 0#64, 0#64, 0#64) (tapeCells st.tape))

/-- There is code, and the lists have lengths a word can hold. -/
structure Sized : Prop where
  some : 0 < st.code.length
  code : st.code.length < 2 ^ 64
  ro : st.ro.length < 2 ^ 64
  dict : st.dict.length < 2 ^ 64
  tape : (tapeCells st.tape).length < 2 ^ 64
  records : ∀ r ∈ st.tape, r.Small

/-- The word machine's configuration, under a compute budget. -/
def cfg (budget : Word) : Cfg where
  ver := st.ver
  numSlots := st.numSlots
  textVaddr := st.textVaddr
  gaps := st.gaps
  roVaddr := st.roVaddr
  roLen := st.roLen
  stackLen := st.stackLen
  heapLen := st.heapLen
  inputLen := st.inputLen
  budget

/-- The slot words by number. -/
def codeWord (i : Word) : Word := st.code.getD i.toNat 0#64

/-- `ro` has the read-only bytes at their addresses. -/
def RoIs (ro : Bytes) : Prop := ∀ k, (h : k < st.ro.length) → ro (st.roVaddr + BitVec.ofNat 64 k) = st.ro[k]

end Stmt

/-- How many bytes of the word at `a` are mapped: all eight, or those before the end of the input. -/
def wordLen (inputLen a : Word) : Nat :=
  if inputBase.toNat ≤ a.toNat ∧ inputBase.toNat + inputLen.toNat < a.toNat + 8 then inputBase.toNat + inputLen.toNat - a.toNat
  else 8

/-- `m` has the mapped bytes of the word `v` at `a`. -/
def HasWord (inputLen : Word) (m : Bytes) (a v : Word) : Prop :=
  ∀ k < wordLen inputLen a, m (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8

/-- A state the statement's run starts from: its entry registers, memory `m`, nothing consumed, no frames. -/
structure Stmt.Starts (st : Stmt) (m : Bytes) (s : SbpfWordSem.St) : Prop where
  r0 : s.regs 0 = 0#64
  regs : ∀ i, 1 ≤ i → i ≤ 10 → s.regs i = st.regs i
  pc : s.pc = st.entry
  cu : s.cu = 0#64
  frames : s.frames = []
  mem : s.mem = m

/-- What the entry region checks of the layout. -/
structure Stmt.Sane (st : Stmt) : Prop where
  code : st.code.length < 2 ^ 31
  entry : st.entry.toNat < st.code.length
  ro : st.roVaddr.toNat + st.ro.length ≤ 2 ^ 33
  stack : st.stackLen.toNat < 2 ^ 32
  gapped : st.gaps = true → st.stackLen.toNat < 2 ^ 31 ∧ st.stackLen.toNat % 4096 = 0
  heap : st.heapLen.toNat < 2 ^ 32
  input : st.inputLen.toNat < 2 ^ 32
  cu : st.cuUsed.toNat < 2 ^ 31

/-- **What a proof of the statement gives.** For every budget that covers the units used, every read-only
memory with the statement's bytes and every memory that has the touched words' values before the run, the
word machine runs the program, its recorded calls answered by the call records in order, to a clean `exit` with
the statement's result and units; its memory then has the touched words' values after the run and is
unchanged everywhere else. -/
def Stmt.Proves (st : Stmt) : Prop :=
  st.Sane ∧ ∀ (budget : Word) (sc : SysCfg) (ro m : Bytes) (s : SbpfWordSem.St), st.cuUsed.toNat ≤ budget.toNat →
    sc.stackHeight = st.height → sc.inputHostBase % 4 = 0 → st.RoIs ro →
    (∀ t ∈ st.dict, HasWord st.inputLen m t.addr t.before) → st.Starts m s →
    ∃ (fuel : Nat) (s' : SbpfWordSem.St),
      runRec (st.cfg budget) st.codeWord ro isRecorded (servedSys (st.cfg budget) sc ro) fuel s st.tape = some s' ∧
      s'.regs 0 = st.exitCode ∧ s'.cu = st.cuUsed ∧
      (∀ t ∈ st.dict, HasWord st.inputLen s'.mem t.addr t.after) ∧
      ∀ a, (∀ t ∈ st.dict, t.addr ≠ alignW a) → s'.mem a = m a

/-! ## The decoded table -/

/-- The decoded cells of `code`, from the cell `dec`: each is `slotD` of its slot's word, the next slot's
(whatever it is after the last) and the control word of its opcode. -/
def SlotsAt (mem : Heap) (cfg : Cfg) (code : Word → Word) (dec : Word) : Prop :=
  ∀ i : Word, i < cfg.numSlots → ∃ raw2 : Word, (i + 1#64 < cfg.numSlots → raw2 = code (i + 1#64)) ∧
    mem (dec + i) =
      slotD (routeD (BitVec.ofNat 64 (SbpfChiplets.ctlOf cfg.ver.toWord.toNat (code i &&& 0xFF#64).toNat)) (code i)) (code i) raw2 i
        cfg.numSlots dec

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.chainT_inj
  PanZk.Zkvm.SbpfChipletSound.chainT_length
  PanZk.Zkvm.SbpfChipletSound.rootOf_inj

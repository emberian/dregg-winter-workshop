-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Statement
import PanZk.Zkvm.SbpfChipletSound.Ram
import PanZk.Zkvm.SbpfChipletSound.Step
import PanZk.Zkvm.SbpfChipletSound.Sys
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SbpfSparseSound.Evaluate`: a statement is proved by running it on its touched words

`Stmt.Proves` speaks of every memory that has the touched words. `evalRun` is the word machine on those words alone:
eleven registers, the program counter, the units, the frames and the list `(address, value)` of the touched words. It
stops with `none` where the run reads or writes a word that is not among them, names a register above `r10`, or makes a
syscall.

`proves_of_eval`: if `checks st = true` then `st.Proves`. The kernel evaluates `checks` on a deployed program, so a
statement about a real binary and a real input is a theorem without a trace of the book. `proves_of_slots` is the same
of a large program of which only the slots the run fetches are written down: it holds of every program with those slots
and of every read-only image of the length.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-! ## Bytes of a word -/

/-- Byte `k` of `v`. -/
def byteAt (v : Word) (k : Nat) : BitVec 8 := (v >>> (8 * k)).setWidth 8

/-- The word whose low `n` bytes are `f 0 .. f (n - 1)`. -/
def spellF (f : Nat → BitVec 8) : Nat → Word
  | 0 => 0#64
  | n + 1 => (f 0).setWidth 64 ||| (spellF (fun k => f (k + 1)) n <<< 8)

theorem byteAt_spellF : ∀ (n k : Nat) (f : Nat → BitVec 8), n ≤ 8 → k < n → byteAt (spellF f n) k = f k
  | 0, _, _, _, h => by omega
  | n + 1, 0, f, _, _ => by
    unfold byteAt spellF
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  | n + 1, k + 1, f, hn, hk => by
    have ih := byteAt_spellF n k (fun k => f (k + 1)) (by omega) (by omega)
    rw [← ih]
    unfold byteAt
    rw [spellF]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e : 8 * (k + 1) + i - 8 = 8 * k + i := by omega
    have top : (f 0).getLsbD (8 * (k + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi,
      decide_true, Bool.true_and, top, e, Bool.and_false, Bool.false_or,
      show 8 * (k + 1) + i < 64 by omega, show ¬ (8 * (k + 1) + i < 8) by omega, decide_false, Bool.not_false]

/-- Reading `n` bytes that are `f` gives the word they spell. -/
theorem readLE_eq_spellF {m : Bytes} : ∀ (n : Nat) (va : Word) (f : Nat → BitVec 8),
    (∀ k < n, m (va + BitVec.ofNat 64 k) = f k) → readLE m va n = spellF f n
  | 0, _, _, _ => rfl
  | n + 1, va, f, h => by
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [readLE, spellF, h0, readLE_eq_spellF n (va + 1#64) (fun k => f (k + 1)) fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]; exact h (k + 1) (by omega)]

/-! ## The touched words -/

abbrev Cells := List (Word × Word)

def look (a : Word) : Cells → Option Word
  | [] => none
  | c :: cs => if c.1 = a then some c.2 else look a cs

/-- The first cell at `a` gets the value `v`. -/
def put (a v : Word) : Cells → Cells
  | [] => []
  | c :: cs => if c.1 = a then (a, v) :: cs else c :: put a v cs

theorem look_mem {a v : Word} : ∀ {cs : Cells}, look a cs = some v → (a, v) ∈ cs
  | c :: cs, h => by
    unfold look at h
    split at h
    · next e => cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look_mem h)

theorem put_addrs (a v : Word) : ∀ cs : Cells, (put a v cs).map (·.1) = cs.map (·.1)
  | [] => rfl
  | c :: cs => by
    unfold put
    split
    · next e => simp [e]
    · simp [put_addrs a v cs]

theorem mem_put {a v : Word} : ∀ {cs : Cells}, (cs.map (·.1)).Nodup → ∀ c ∈ put a v cs, c = (a, v) ∨ (c ∈ cs ∧ c.1 ≠ a)
  | [], _, c, h => by cases h
  | d :: cs, nd, c, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    unfold put at h
    split at h
    · next e =>
      rcases List.mem_cons.1 h with rfl | h
      · exact .inl rfl
      · refine .inr ⟨List.mem_cons_of_mem _ h, fun q => nd.1 ?_⟩
        rw [e, ← q]; exact List.mem_map_of_mem h
    · next e =>
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨List.mem_cons_self, e⟩
      · exact (mem_put nd.2 c h).imp id fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-! ## The machine on the touched words -/

structure Sparse where
  regs : List Word
  pc : Word
  cu : Word
  frames : List Frame
  cells : Cells

def Sparse.reg (s : Sparse) (i : Nat) : Option Word := s.regs[i]?

/-- `s` with register `i` set and the program counter at `pc`. -/
def Sparse.set (s : Sparse) (i : Nat) (v pc : Word) : Option Sparse :=
  if i < 11 then some { s with regs := s.regs.set i v, pc } else none

/-- The byte at `a`, when its word is touched and the byte is mapped. -/
def byteOf (inputLen : Word) (cells : Cells) (a : Word) : Option (BitVec 8) :=
  if a.toNat % 8 < wordLen inputLen (alignW a) then (look (alignW a) cells).map fun v => byteAt v (a.toNat % 8) else none

/-- `n` bytes from `va`, little-endian. -/
def readB (inputLen : Word) (cells : Cells) (va : Word) : Nat → Option Word
  | 0 => some 0#64
  | n + 1 => (byteOf inputLen cells va).bind fun b => (readB inputLen cells (va + 1#64) n).map fun (w : Word) =>
      b.setWidth 64 ||| (w <<< 8)

/-- `old` with byte `j` set to `b`. -/
def setByte (old : Word) (j : Nat) (b : BitVec 8) : Word := spellF (fun k => if k = j then b else byteAt old k) 8

/-- `cells` with the low `n` bytes of `v` written from `va`. -/
def writeB (cells : Cells) (va v : Word) : Nat → Option Cells
  | 0 => some cells
  | n + 1 => (writeB cells va v n).bind fun cs =>
      let a := va + BitVec.ofNat 64 n
      (look (alignW a) cs).map fun old => put (alignW a) (setByte old (a.toNat % 8) (byteAt v n)) cs

def sLoad (st : Stmt) (c : Cfg) (cells : Cells) (w : MemWidth) (va : Word) : Option Word :=
  if ramOk c va w.bytes then readB st.inputLen cells va w.bytes
  else if roOk c va w.bytes then
    let at_ := (va - st.roVaddr).toNat
    if at_ + w.bytes ≤ st.ro.length then some (spellF (fun k => st.ro.getD (at_ + k) 0#8) w.bytes) else none
  else none

def sStore (c : Cfg) (cells : Cells) (w : MemWidth) (va v : Word) : Option Cells :=
  if ramOk c va w.bytes then writeB cells va v w.bytes else none

inductive SOut where
  | cont (s : Sparse)
  | exit (s : Sparse)

def sExec (st : Stmt) (c : Cfg) (i : Insn) (s : Sparse) : Option SOut :=
  let s := { s with cu := s.cu + 1#64 }
  let next := s.pc + 1#64
  let jump (taken : Bool) (off : BitVec 16) : Option SOut :=
    some (.cont { s with pc := if taken then next + sext16 off else next })
  match i with
  | .alu64Imm op dst imm =>
    (s.reg dst).bind fun a => (evalAlu64 c.ver op true a (sext32 imm)).bind fun v => (s.set dst v next).map .cont
  | .alu64Reg op dst src =>
    (s.reg dst).bind fun a => (s.reg src).bind fun b => (evalAlu64 c.ver op false a b).bind fun v =>
      (s.set dst v next).map .cont
  | .alu32Imm op dst imm =>
    (s.reg dst).bind fun a => (evalAlu32 c.ver op true a (sext32 imm)).bind fun v => (s.set dst v next).map .cont
  | .alu32Reg op dst src =>
    (s.reg dst).bind fun a => (s.reg src).bind fun b => (evalAlu32 c.ver op false a b).bind fun v =>
      (s.set dst v next).map .cont
  | .endian k dst => (s.reg dst).bind fun a => (s.set dst (evalEndian k a) next).map .cont
  | .lddw dst imm => (s.set dst imm (s.pc + 2#64)).map .cont
  | .ldx w dst src off =>
    (s.reg src).bind fun b => (sLoad st c s.cells w (b + sext16 off)).bind fun v => (s.set dst v next).map .cont
  | .stx w dst src off =>
    (s.reg dst).bind fun a => (s.reg src).bind fun b => (sStore c s.cells w (a + sext16 off) b).map fun m =>
      .cont { s with cells := m, pc := next }
  | .stImm w dst off imm =>
    (s.reg dst).bind fun a => (sStore c s.cells w (a + sext16 off) (sext32 imm)).map fun m =>
      .cont { s with cells := m, pc := next }
  | .ja off => jump true off
  | .jcc64Imm cc dst off imm => (s.reg dst).bind fun a => jump (evalJcc64 cc a (sext32 imm)) off
  | .jcc64Reg cc dst src off => (s.reg dst).bind fun a => (s.reg src).bind fun b => jump (evalJcc64 cc a b) off
  | .jcc32Imm cc dst off imm => (s.reg dst).bind fun a => jump (evalJcc32 cc a (sext32 imm)) off
  | .jcc32Reg cc dst src off => (s.reg dst).bind fun a => (s.reg src).bind fun b => jump (evalJcc32 cc a b) off
  | .callImm target => if target < c.numSlots then push s next target else none
  | .callSyscall _ => none
  | .callReg r => (s.reg r).bind fun v =>
    if c.textVaddr ≤ v ∧ (v - c.textVaddr) >>> 3 < c.numSlots then push s next ((v - c.textVaddr) >>> 3) else none
  | .exit =>
    match s.frames with
    | [] => some (.exit s)
    | f :: rest => some (.cont { s with
        regs := ((((s.regs.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).set 10 f.r10, frames := rest, pc := f.retPc })
where
  push (s : Sparse) (next target : Word) : Option SOut :=
    if s.frames.length + 1 < maxCallDepth then
      (s.reg 6).bind fun a => (s.reg 7).bind fun b => (s.reg 8).bind fun d => (s.reg 9).bind fun e => (s.reg 10).map fun f =>
        .cont { s with regs := s.regs.set 10 (f + callBump c), frames := ⟨a, b, d, e, f, next⟩ :: s.frames, pc := target }
    else none

/-- A step, where `code` gives the slot words it knows. -/
def sStep (st : Stmt) (c : Cfg) (code : Word → Option Word) (s : Sparse) : Option SOut :=
  if s.pc < c.numSlots then
    (code s.pc).bind fun raw => (code (s.pc + 1#64)).bind fun raw2 =>
      (decode c.ver c.numSlots s.pc raw raw2).bind fun i => sExec st c i s
  else none

/-- The state at the top-level `exit`, if the run gets there in `fuel` steps on the touched words. -/
def evalRun (st : Stmt) (c : Cfg) (code : Word → Option Word) : Nat → Sparse → Option Sparse
  | 0, _ => none
  | fuel + 1, s =>
    match sStep st c code s with
    | some (.cont s') => evalRun st c code fuel s'
    | some (.exit s') => some s'
    | none => none

def sStart (st : Stmt) : Sparse where
  regs := 0#64 :: (List.range 10).map fun i => st.regs (i + 1)
  pc := st.entry
  cu := 0#64
  frames := []
  cells := st.preCells

/-! ## A sparse state and a state of the word machine -/

/-- `s` is the word machine's state for `x`, in a run that began with the memory `m`. -/
structure Is (st : Stmt) (m : Bytes) (x : Sparse) (s : SbpfWordSem.St) : Prop where
  len : x.regs.length = 11
  regs : ∀ i v, x.regs[i]? = some v → s.regs i = v
  pc : s.pc = x.pc
  cu : s.cu = x.cu
  frames : s.frames = x.frames
  addrs : x.cells.map (·.1) = st.dict.map (·.addr)
  has : ∀ c ∈ x.cells, HasWord st.inputLen s.mem c.1 c.2
  rest : ∀ a, (∀ t ∈ st.dict, t.addr ≠ alignW a) → s.mem a = m a

variable {st : Stmt} {m : Bytes} {x : Sparse} {s : SbpfWordSem.St}

theorem Is.reg (h : Is st m x s) {i : Nat} {v : Word} (e : x.reg i = some v) : s.regs i = v := h.regs i v e

theorem Is.tick (h : Is st m x s) : Is st m { x with cu := x.cu + 1#64 } { s with cu := s.cu + 1#64 } :=
  { h with cu := by simp only [h.cu] }

theorem Is.jump (h : Is st m x s) (pc : Word) : Is st m { x with pc } { s with pc } := { h with pc := rfl }

theorem Is.set (h : Is st m x s) {i : Nat} {v pc : Word} {y : Sparse} (e : x.set i v pc = some y) :
    Is st m y { s.setReg i v with pc } := by
  unfold Sparse.set at e
  split at e
  · next hi =>
    cases e
    refine { h with len := by simp [h.len], regs := fun j w q => ?_, pc := rfl }
    dsimp only at q
    show (if j = i then v else s.regs j) = w
    rw [List.getElem?_set] at q
    by_cases hj : i = j
    · subst hj; simp [h.len, hi] at q; simp [q]
    · simp only [hj, ↓reduceIte] at q
      rw [ite_eq_right (fun e => hj e.symm)]; exact h.regs j w q
  · cases e

theorem byteOf_eq (h : Is st m x s) {a : Word} {b : BitVec 8} (e : byteOf st.inputLen x.cells a = some b) : s.mem a = b := by
  unfold byteOf at e
  split at e
  · next hk =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨k, _, ea, rfl⟩ := byte_split a
    have q := h.has _ (look_mem hv) _ hk
    dsimp only at q
    rw [← ea] at q; exact q
  · cases e

theorem readB_eq (h : Is st m x s) : ∀ (n : Nat) {va v : Word}, readB st.inputLen x.cells va n = some v → readLE s.mem va n = v
  | 0, _, _, e => by cases e; rfl
  | n + 1, va, v, e => by
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [readLE, byteOf_eq h hb, readB_eq h n hw]

theorem Is.load (h : Is st m x s) {c : Cfg} {ro : Bytes} (hro : st.RoIs ro) {w : MemWidth} {va v : Word}
    (e : sLoad st c x.cells w va = some v) : SbpfWordSem.load c s.mem ro w va = some v := by
  unfold sLoad at e
  unfold SbpfWordSem.load
  split at e
  · next hr =>
    rw [ite_eq_left hr, readB_eq h _ e]
  · next hr =>
    rw [ite_eq_right hr]
    split at e
    · next hr' =>
      rw [ite_eq_left hr']
      dsimp only at e
      split at e
      · next hlen =>
        cases e
        refine congrArg some (readLE_eq_spellF _ _ _ fun k hk => ?_)
        have hk' : (va - st.roVaddr).toNat + k < st.ro.length := by omega
        have q := hro _ hk'
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some, ← q]
        congr 1
        rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_comm st.roVaddr,
          BitVec.sub_add_cancel]
      · cases e
    · cases e

/-- `mem` with the byte `b` at `a`. -/
def upd (mem : Bytes) (a : Word) (b : BitVec 8) : Bytes := fun z => if z = a then b else mem z

theorem writeLE_succ (mem : Bytes) (va v : Word) {n : Nat} (hn : n < 2 ^ 64) :
    writeLE mem va (n + 1) v = upd (writeLE mem va n v) (va + BitVec.ofNat 64 n) (byteAt v n) := by
  funext a
  have back : ∀ k : Nat, k < 2 ^ 64 → ((va + BitVec.ofNat 64 k) - va).toNat = k := fun k hk => by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have forth : a = va + BitVec.ofNat 64 (a - va).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold upd writeLE
  by_cases e : a = va + BitVec.ofNat 64 n
  · rw [ite_eq_left e, e, back n hn, ite_eq_left (Nat.lt_succ_self n)]; rfl
  · have ne : (a - va).toNat ≠ n := fun q => e (q ▸ forth)
    rw [ite_eq_right e]
    by_cases lt : (a - va).toNat < n
    · rw [ite_eq_left lt, ite_eq_left (by omega)]
    · rw [ite_eq_right lt, ite_eq_right (by omega)]

theorem Is.upd (h : Is st m x s) (aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr) (nd : (st.dict.map (·.addr)).Nodup)
    {a old : Word} {b : BitVec 8} (hl : look (alignW a) x.cells = some old) :
    Is st m { x with cells := put (alignW a) (setByte old (a.toNat % 8) b) x.cells } { s with mem := upd s.mem a b } := by
  obtain ⟨j, hj, ea, ej⟩ := byte_split a
  have other : ∀ w : Word, alignW w ≠ alignW a → SbpfSparseSound.upd s.mem a b w = s.mem w := fun w ne =>
    ite_eq_right fun e => ne (congrArg alignW e)
  have inDict : ∀ c ∈ x.cells, ∃ t ∈ st.dict, t.addr = c.1 := fun c hc => by
    have := List.mem_map_of_mem (f := (·.1)) hc
    rw [h.addrs] at this
    exact List.mem_map.1 this
  refine { h with addrs := (put_addrs ..).trans h.addrs, has := fun c hc k hk => ?_, rest := fun w hw => ?_ }
  · have h8 : k < 8 := Nat.lt_of_lt_of_le hk (by unfold wordLen; split <;> omega)
    rcases mem_put (by rw [h.addrs]; exact nd) c hc with rfl | ⟨hc, ne⟩
    · refine Eq.trans ?_ (byteAt_spellF 8 k _ (Nat.le_refl _) h8).symm
      show (if alignW a + BitVec.ofNat 64 k = a then b else s.mem (alignW a + BitVec.ofNat 64 k)) =
        (if k = a.toNat % 8 then b else byteAt old k)
      by_cases e : k = a.toNat % 8
      · rw [ite_eq_left e, ite_eq_left (by rw [e, ← ej]; exact ea.symm)]
      · rw [ite_eq_right e, ite_eq_right]
        · exact h.has _ (look_mem hl) k hk
        · intro q
          apply e
          have q := congrArg (fun z : Word => (z - alignW a).toNat) (q.trans ea)
          have back : ∀ k : Nat, k < 8 → ((alignW a + BitVec.ofNat 64 k) - alignW a).toNat = k := fun k hk => by
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [back k h8, back j hj] at q
          exact q.trans ej
    · obtain ⟨t, ht, et⟩ := inDict c hc
      have ac : alignW c.1 = c.1 := et ▸ aligned t ht
      refine (other _ ?_).trans (h.has c hc k hk)
      rw [← ac, alignW_add_small _ h8, ac]; exact ne
  · refine (other w fun q => ?_).trans (h.rest w hw)
    have := List.mem_map_of_mem (f := (·.1)) (look_mem hl)
    rw [h.addrs] at this
    obtain ⟨t, ht, et⟩ := List.mem_map.1 this
    exact hw t ht (et.trans q.symm)

theorem Is.writeB (h : Is st m x s) (aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr) (nd : (st.dict.map (·.addr)).Nodup)
    {va v : Word} : ∀ (n : Nat) {cs : Cells}, n < 2 ^ 64 → SbpfSparseSound.writeB x.cells va v n = some cs →
      Is st m { x with cells := cs } { s with mem := writeLE s.mem va n v }
  | 0, _, _, e => by cases e; exact { h with has := h.has, rest := h.rest }
  | n + 1, cs, hn, e => by
    obtain ⟨cs₁, h₁, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨old, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    have := (Is.writeB h aligned nd n (by omega) h₁).upd aligned nd (b := byteAt v n) hl
    rw [writeLE_succ _ _ _ (by omega)]; exact this

theorem Is.store (h : Is st m x s) (aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr) (nd : (st.dict.map (·.addr)).Nodup)
    {c : Cfg} {w : MemWidth} {va v pc : Word} {cs : Cells} (e : sStore c x.cells w va v = some cs) :
    ∃ mem, SbpfWordSem.store c s.mem w va v = some mem ∧ Is st m { x with cells := cs, pc } { s with mem, pc } := by
  unfold sStore at e
  unfold SbpfWordSem.store
  split at e
  · next hr => exact ⟨_, ite_eq_left hr, (h.writeB aligned nd _ (by cases w <;> decide) e).jump pc⟩
  · cases e

/-- A sparse outcome and an outcome of the word machine. -/
def OutIs (st : Stmt) (m : Bytes) : SOut → Out → Prop
  | .cont x, .cont s => Is st m x s
  | .exit x, .exit s => Is st m x s
  | _, _ => False

theorem Is.push (h : Is st m x s) {c : Cfg} {next target : Word} {o : SOut} (e : sExec.push c x next target = some o) :
    s.frames.length + 1 < maxCallDepth ∧ OutIs st m o (.cont (pushFrame c s next target)) := by
  unfold sExec.push at e
  split at e
  · next hd =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd', e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨f, hf, e⟩ := Option.map_eq_some_iff.1 e
    subst e
    refine ⟨by rw [h.frames]; exact hd, ?_⟩
    have hs := h.set (i := 10) (v := f + callBump c) (pc := target) (by unfold Sparse.set; rw [ite_eq_left (by decide)])
    have hr : ∀ i v, (x.regs.set 10 (f + callBump c))[i]? = some v → (pushFrame c s next target).regs i = v := fun i v q => by
      have := hs.regs i v q
      unfold pushFrame
      rw [h.reg hf]; exact this
    have hf' : (pushFrame c s next target).frames = ⟨a, b, d, g, f, next⟩ :: x.frames := by
      show (⟨s.regs 6, s.regs 7, s.regs 8, s.regs 9, s.regs 10, next⟩ :: s.frames : List Frame) = _
      rw [h.reg ha, h.reg hb, h.reg hd', h.reg hg, h.reg hf, h.frames]
    exact { hs with frames := hf', regs := hr }
  · cases e

theorem Is.pop (h : Is st m x s) (f : Frame) (rest : List Frame) :
    Is st m { x with
      regs := ((((x.regs.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9).set 10 f.r10, frames := rest, pc := f.retPc }
      (popFrame s f rest) := by
  have one : ∀ {x : Sparse} {s : SbpfWordSem.St}, Is st m x s → ∀ (i : Nat) (v : Word), i < 11 →
      Is st m { x with regs := x.regs.set i v } (s.setReg i v) := fun {x s} h i v hi => by
    have := h.set (i := i) (v := v) (pc := x.pc) (by unfold Sparse.set; rw [ite_eq_left hi])
    exact { this with pc := h.pc }
  have := one (one (one (one (one h 6 f.r6 (by decide)) 7 f.r7 (by decide)) 8 f.r8 (by decide)) 9 f.r9 (by decide)) 10 f.r10
    (by decide)
  exact { this with frames := rfl, pc := rfl }

theorem Is.exec (h : Is st m x s) (aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr) (nd : (st.dict.map (·.addr)).Nodup)
    {c : Cfg} {ro : Bytes} (hro : st.RoIs ro) {sys : Sys} {i : Insn} {o : SOut} (e : sExec st c i x = some o) :
    ∃ o', SbpfWordSem.exec c ro sys i s = some o' ∧ OutIs st m o o' := by
  have t := h.tick
  have hpc : s.pc = x.pc := h.pc
  cases i <;> simp only [sExec] at e <;> simp only [SbpfWordSem.exec]
  case alu64Imm op dst imm =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t.reg ha, hv, hpc]; exact ⟨_, rfl, t.set hy⟩
  case alu64Reg op dst src =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t.reg ha, t.reg hb, hv, hpc]; exact ⟨_, rfl, t.set hy⟩
  case alu32Imm op dst imm =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t.reg ha, hv, hpc]; exact ⟨_, rfl, t.set hy⟩
  case alu32Reg op dst src =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t.reg ha, t.reg hb, hv, hpc]; exact ⟨_, rfl, t.set hy⟩
  case endian k dst =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t.reg ha, hpc]; exact ⟨_, rfl, t.set hy⟩
  case lddw dst imm =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [hpc]; exact ⟨_, rfl, t.set hy⟩
  case ldx w dst src off =>
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t.reg hb, t.load hro hv, hpc]; exact ⟨_, rfl, t.set hy⟩
  case stx w dst src off =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨mem, h1, h2⟩ := t.store aligned nd (pc := x.pc + 1#64) hc
    rw [t.reg ha, t.reg hb, h1, hpc]; exact ⟨_, rfl, h2⟩
  case stImm w dst off imm =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨mem, h1, h2⟩ := t.store aligned nd (pc := x.pc + 1#64) hc
    rw [t.reg ha, h1, hpc]; exact ⟨_, rfl, h2⟩
  case ja off => cases e; rw [hpc]; exact ⟨_, rfl, t.jump _⟩
  case jcc64Imm cc dst off imm =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; rw [t.reg ha, hpc]; exact ⟨_, rfl, t.jump _⟩
  case jcc64Reg cc dst src off =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; rw [t.reg ha, t.reg hb, hpc]; exact ⟨_, rfl, t.jump _⟩
  case jcc32Imm cc dst off imm =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; rw [t.reg ha, hpc]; exact ⟨_, rfl, t.jump _⟩
  case jcc32Reg cc dst src off =>
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; rw [t.reg ha, t.reg hb, hpc]; exact ⟨_, rfl, t.jump _⟩
  case callImm target =>
    split at e
    · next ht =>
      obtain ⟨hd, ho⟩ := t.push e
      rw [ite_eq_left ⟨ht, hd⟩, hpc]; exact ⟨_, rfl, ho⟩
    · cases e
  case callSyscall => cases e
  case callReg r =>
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · next ht =>
      obtain ⟨hd, ho⟩ := t.push e
      rw [t.reg hv, ite_eq_left ⟨hd, ht⟩, hpc]; exact ⟨_, rfl, ho⟩
    · cases e
  case exit =>
    have hf := h.frames
    split at e
    · next q =>
      cases e
      have q' : s.frames = [] := hf.trans q
      exact ⟨.exit { s with cu := s.cu + 1#64 }, by simp only [q'], t⟩
    · next f rest q =>
      cases e
      have q' : s.frames = f :: rest := hf.trans q
      exact ⟨.cont (popFrame { s with cu := s.cu + 1#64 } f rest), by simp only [q', popFrame, St.setReg], t.pop f rest⟩

def SOut.cu : SOut → Word
  | .cont y => y.cu
  | .exit y => y.cu

theorem Sparse.set_cu {z y : Sparse} {i : Nat} {v pc : Word} (h : z.set i v pc = some y) : y.cu = z.cu := by
  unfold Sparse.set at h; split at h <;> cases h; rfl

theorem push_cu {c : Cfg} {z : Sparse} {n t : Word} {o : SOut} (h : sExec.push c z n t = some o) : o.cu = z.cu := by
  unfold sExec.push at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · cases h

/-- An instruction takes one unit. -/
theorem sExec_cu {c : Cfg} {i : Insn} {o : SOut} (e : sExec st c i x = some o) : o.cu = x.cu + 1#64 := by
  cases i <;> simp only [sExec] at e
  case alu64Imm | alu32Imm | ldx =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Sparse.set_cu hy
  case alu64Reg | alu32Reg =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Sparse.set_cu hy
  case endian =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Sparse.set_cu hy
  case lddw =>
    obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Sparse.set_cu hy
  case stx =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  case stImm =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  case ja => cases e; rfl
  case jcc64Imm | jcc32Imm =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; rfl
  case jcc64Reg | jcc32Reg =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; rfl
  case callImm =>
    split at e
    · exact push_cu e
    · cases e
  case callReg =>
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · exact push_cu e
    · cases e
  case callSyscall => cases e
  case exit => split at e <;> cases e <;> rfl

/-! ## The run -/

/-- Fuel `n` from `x`: the word machine reaches the same end, when the units never pass the budget. -/
theorem run_of_eval (aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr) (nd : (st.dict.map (·.addr)).Nodup)
    {c : Cfg} {code : Word → Option Word} {code' : Word → Word} (hcode : ∀ i w, code i = some w → code' i = w)
    {ro : Bytes} (hro : st.RoIs ro) {base : Sys} :
    ∀ (n : Nat) (x y : Sparse) (s : SbpfWordSem.St), Is st m x s → x.cu.toNat + n ≤ c.budget.toNat →
      evalRun st c code n x = some y → ∃ s', runRec c code' ro isRecorded base n s [] = some s' ∧ Is st m y s'
  | 0, _, _, _, _, _, e => by cases e
  | n + 1, x, y, s, h, hb, e => by
    unfold evalRun at e
    have hb' := c.budget.isLt
    have lt : s.cu < c.budget := by
      rw [h.cu]; show x.cu.toNat < c.budget.toNat; omega
    split at e
    · next z hz =>
      unfold sStep at hz
      split at hz
      · next hpc =>
        obtain ⟨raw, c₁, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨raw2, c₂, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨i, hi, hz⟩ := Option.bind_eq_some_iff.1 hz
        have hcu := sExec_cu hz
        obtain ⟨o', ho, his⟩ := h.exec aligned nd hro (sys := tapeSys c ro isRecorded base none) hz
        cases o' with
        | exit _ => exact his.elim
        | cont s₁ =>
          have hstep : SbpfWordSem.step c code' ro (tapeSys c ro isRecorded base none) s = some (.cont s₁) := by
            unfold SbpfWordSem.step
            rw [ite_eq_left ⟨lt, h.pc ▸ hpc⟩, h.pc, hcode _ _ c₁, hcode _ _ c₂, hi]; exact ho
          obtain ⟨s', r, hs'⟩ := run_of_eval aligned nd hcode hro n z y s₁ his (by
            have hcu : z.cu = x.cu + 1#64 := hcu
            rw [hcu, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega) e
          refine ⟨s', ?_, hs'⟩
          rw [runRec, List.head?_nil, hstep]
          dsimp only
          rw [show (if atRecorded c code' isRecorded s then ([] : List CallRecord).tail else []) = [] by split <;> rfl]
          exact r
      · cases hz
    · next z hz =>
      cases e
      unfold sStep at hz
      split at hz
      · next hpc =>
        obtain ⟨raw, c₁, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨raw2, c₂, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨i, hi, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨o', ho, his⟩ := h.exec aligned nd hro (sys := tapeSys c ro isRecorded base none) hz
        cases o' with
        | cont _ => exact his.elim
        | exit s₁ =>
          have hstep : SbpfWordSem.step c code' ro (tapeSys c ro isRecorded base none) s = some (.exit s₁) := by
            unfold SbpfWordSem.step
            rw [ite_eq_left ⟨lt, h.pc ▸ hpc⟩, h.pc, hcode _ _ c₁, hcode _ _ c₂, hi]; exact ho
          exact ⟨s₁, by rw [runRec, List.head?_nil, hstep]; rfl, his⟩
      · cases hz
    · cases e

/-- The evaluation reads no budget. -/
theorem evalRun_budget (c : Cfg) (code : Word → Option Word) (b : Word) :
    ∀ (n : Nat) (x : Sparse), evalRun st { c with budget := b } code n x = evalRun st c code n x
  | 0, _ => rfl
  | n + 1, x => by
    have e : sStep st { c with budget := b } code x = sStep st c code x := rfl
    unfold evalRun
    rw [e]
    split
    · exact evalRun_budget c code b n _
    · rfl
    · rfl

/-- `Stmt.Sane`, decided, of a statement with `slots` code slots and `ro` read-only bytes. -/
def saneB (st : Stmt) (slots ro : Nat) : Bool :=
  decide (slots < 2 ^ 31) && decide (st.entry.toNat < slots) &&
    decide (st.roVaddr.toNat + ro ≤ 2 ^ 33) && decide (st.stackLen.toNat < 2 ^ 32) &&
    (!st.gaps || (decide (st.stackLen.toNat < 2 ^ 31) && decide (st.stackLen.toNat % 4096 = 0))) &&
    decide (st.heapLen.toNat < 2 ^ 32) && decide (st.inputLen.toNat < 2 ^ 32) && decide (st.cuUsed.toNat < 2 ^ 31)

theorem sane_of (h : saneB st st.code.length st.ro.length = true) : st.Sane := by
  simp only [saneB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, fun g => h5.elim (fun q => by rw [g] at q; cases q) id, h6, h7, h8⟩

/-- What the kernel evaluates. The statement is sane, has no call record, and its touched words are aligned and rise. Its
run on them under `code`, a step a unit, ends with its result, its units and its words. -/
def checksOf (st : Stmt) (slots ro : Nat) (code : Word → Option Word) : Bool :=
  saneB st slots ro && st.tape.isEmpty && st.dict.all (fun t => alignW t.addr == t.addr) &&
    rises (st.dict.map (·.addr)) &&
    match evalRun st { st.cfg 0#64 with numSlots := BitVec.ofNat 64 slots, roLen := BitVec.ofNat 64 ro } code
        st.cuUsed.toNat (sStart st) with
    | some y => (y.regs[0]? == some st.exitCode) && (y.cu == st.cuUsed) && (y.cells == st.postCells)
    | none => false
where
  rises : List Word → Bool
    | a :: b :: l => decide (a < b) && rises (b :: l)
    | _ => true

/-- `checksOf` with the statement's own code and read-only data. -/
def checks (st : Stmt) : Bool := checksOf st st.code.length st.ro.length fun i => some (st.codeWord i)

theorem nodup_of_rises : ∀ {l : List Word}, checksOf.rises l = true → l.Nodup ∧ ∀ a, l.head? = some a → ∀ b ∈ l, a ≤ b
  | [], _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | [a], _ => ⟨List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun _ h b hb => by cases h; cases List.mem_singleton.1 hb; exact BitVec.le_refl _⟩
  | a :: b :: l, h => by
    simp only [checksOf.rises, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd, low⟩ := nodup_of_rises h.2
    have lt : ∀ c ∈ b :: l, a < c := fun c hc => by
      show a.toNat < c.toNat
      exact Nat.lt_of_lt_of_le h.1 (low b rfl c hc)
    refine ⟨List.nodup_cons.2 ⟨fun hm => BitVec.lt_irrefl a (lt a hm), nd⟩, fun d hd c hc => ?_⟩
    cases hd
    rcases List.mem_cons.1 hc with rfl | hc
    · exact BitVec.le_refl _
    · exact BitVec.le_of_lt (lt c hc)

/-- The statement `st'` is `st` up to the code and the read-only data. `st` may have less read-only data. -/
theorem proves_of_checksOf {st' : Stmt} {code : Word → Option Word}
    (same : st' = { st with code := st'.code, ro := st'.ro })
    (hcode : ∀ i w, code i = some w → st'.codeWord i = w)
    (hro : ∀ k, (h : k < st.ro.length) → ∃ h' : k < st'.ro.length, st'.ro[k] = st.ro[k])
    (h : checksOf st st'.code.length st'.ro.length code = true) : st'.Proves := by
  simp only [checksOf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr := fun t ht => by simpa using List.all_eq_true.1 h3 t ht
  have nd := (nodup_of_rises h4).1
  have tape : st.tape = [] := List.isEmpty_iff.1 h2
  have sane : st'.Sane := by apply sane_of; rw [same]; rw [same] at h1; exact h1
  refine ⟨sane, fun budget sc ro m s hb _ _ hro' hw hs => ?_⟩
  split at h5
  · next y hy =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    obtain ⟨⟨r0, cu⟩, cells⟩ := h5
    have hdict : st'.dict = st.dict := by rw [same]
    have hinput : st'.inputLen = st.inputLen := by rw [same]
    have start : Is st m (sStart st) s := {
      len := by simp [sStart]
      regs := fun i v q => by
        cases i with
        | zero => simp only [sStart, List.getElem?_cons_zero, Option.some.injEq] at q; rw [hs.r0, q]
        | succ i =>
          simp only [sStart, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at q
          obtain ⟨j, hj, e⟩ := q
          obtain ⟨hi, ej⟩ := List.getElem?_eq_some_iff.1 hj
          rw [List.getElem_range] at ej
          rw [List.length_range] at hi
          subst ej
          rw [hs.regs (i + 1) (by omega) (by omega), same, e]
      pc := hs.pc.trans (by rw [same]; rfl)
      cu := hs.cu
      frames := hs.frames
      addrs := by simp [sStart, Stmt.preCells, Function.comp_def]
      has := fun c hc => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
        rw [hs.mem, ← hinput]; exact hw t (hdict ▸ ht)
      rest := fun a _ => by rw [hs.mem] }
    rw [← evalRun_budget _ _ budget] at hy
    have hcfg : st'.cfg budget = { st.cfg 0#64 with
        numSlots := BitVec.ofNat 64 st'.code.length, roLen := BitVec.ofNat 64 st'.ro.length, budget := budget } := by
      rw [same]; rfl
    have ro_ : st.RoIs ro := fun k hk => by
      obtain ⟨hk', e⟩ := hro k hk
      rw [← e, ← hro' k hk', show st'.roVaddr = st.roVaddr by rw [same]]
    have hcu : st'.cuUsed = st.cuUsed := by rw [same]
    obtain ⟨s', run, his⟩ := run_of_eval aligned nd hcode ro_ (base := servedSys (st'.cfg budget) sc ro) _ _ y s start
      (by show 0 + _ ≤ budget.toNat; rw [← hcu]; omega) hy
    rw [← hcfg] at run
    refine ⟨_, s', by rw [show st'.tape = [] by rw [same]; exact tape]; exact run,
      (his.regs 0 _ r0).trans (by rw [same]), (his.cu.trans cu).trans hcu.symm, fun t ht => ?_, fun a ha => ?_⟩
    · rw [hinput]; exact his.has (t.addr, t.after) (by rw [cells]; exact List.mem_map.2 ⟨t, hdict ▸ ht, rfl⟩)
    · exact his.rest a fun t ht => ha t (hdict ▸ ht)
  · cases h5

/-- **A statement whose run evaluates is proved.** -/
theorem proves_of_eval (h : checks st = true) : st.Proves :=
  proves_of_checksOf (st := st) (st' := st) rfl (fun _ _ e => Option.some.inj e) (fun _ hk => ⟨hk, rfl⟩) h

/-- The word of a slot that is written down. -/
def slotOf (slots : List (Nat × Word)) (i : Word) : Option Word := (slots.find? fun s => s.1 == i.toNat).map (·.2)

/-- **A run that fetches the listed slots alone is proved of every program that has them**, whatever its other slots and its
read-only bytes are. -/
theorem proves_of_slots {slots : List (Nat × Word)} {len roLen : Nat} (none_ : st.ro = [])
    (h : checksOf st len roLen (slotOf slots) = true) {code : List Word} {ro : ByteList} (hlen : code.length = len)
    (hro : ro.length = roLen) (has : ∀ s ∈ slots, code[s.1]? = some s.2) : { st with code, ro }.Proves := by
  subst hlen; subst hro
  refine proves_of_checksOf (st := st) (st' := { st with code, ro }) rfl (fun i w e => ?_)
    (fun k hk => absurd hk (by simp [none_])) h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
  have e1 := List.find?_some hs
  have e2 := has s (List.mem_of_find?_eq_some hs)
  simp only [beq_iff_eq] at e1
  show code.getD i.toNat 0#64 = s.2
  rw [List.getD_eq_getElem?_getD, ← e1, e2]; rfl

#assert_std_axioms proves_of_eval proves_of_slots

end PanZk.Zkvm.SbpfSparseSound

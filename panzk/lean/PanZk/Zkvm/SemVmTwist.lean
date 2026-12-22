-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmRefine
import Dsig.Piop.MemTwist
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmTwist` — a region's memory ports: its lanes are one run of the memory

A region may hold mutable memory (`SemVmRegionsEmit.TwistPort`, `SOp.twistRd`, `SOp.twistWr`): a
port of `2 ^ logK` 64-bit words, zero before the region's first lane. An access is a cell of four
words of the lane, and the cycle table of the one-address Twist argument (`dsig-twist`,
`Dsig.Piop.TwistShared*`) is the region's own lane table: cycle `slot + S * lane`.

`SemVmRefine.compile_refines` already says what a satisfying lane computes: the evaluator's log
holds, in program order, a `Query.twistRd p cell addr` with the word the lane read for every access
that ran and a `Query.twistWr cell v` for every write. That theorem leaves the words read free.
This module says what they are.

* `walk`: a log read against a memory. A read of port `P` must return the memory's word at its
  address (the low `P.logK` bits) and opens the access; the write of an open access stores its
  word; every other query passes.
* `TwistFact`: what the Twist argument certifies of a table, in `Dsig.Piop.MemTwist`'s terms. The
  cycles are the port's cells of every lane in order (`tableOps`), a cycle's key the cell's gated
  address word (`tkey`: its low bits and the null flag), its read the cell's read word, its write
  the read word plus the cell's increment; and every cycle reads its key's state from zero
  (`MemTwist.Reads`).
* `twist_table_sound`: for a table of lanes each satisfying the region's circuit, a region whose
  accesses are bracketed (`wfGo`: every read is followed by the write of its cell before any other
  memory effect), and `TwistFact`, the lanes' logs in table order are one run of the memory from
  zero (`LanesRun`), ending in the memory the argument's cycles give (`MemTwist.val`).
* `twist_table_evalSrc`: the same about `evalSrc`'s own logs, for a table of enabled lanes;
  `twist_table_evalSrc_active` for the enabled lanes of a committed table (enabled lanes, then
  padding).
* The concrete lanes are in `PanZk.Zkvm.SemVmTwistCanaries`: a lane that reads the word from before
  its own write satisfies its circuit and is refused only by `TwistFact`; and a lane whose enabled
  access carries the null flag is refused only by that access's gated-address row.

Time is the table's order: lane after lane, and within a lane program order. For a region whose
lanes are one chain of adjacent calls made after its accesses, that is the order the lanes run in. -/

namespace PanZk.Zkvm.SemVmTwist

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open Dsig.Piop.MemTwist (TOp Reads val val_snoc)

set_option autoImplicit false

theorem ite_pos' {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_neg' {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

/-! ## 1. The gated address word -/

theorem tw_null_on : (~~~(BitVec.allOnes 64)) <<< 63 = 0#64 := by decide

theorem tw_gate_bit (a : BitVec 64) : ((BitVec.allOnes 64 >>> 1) &&& a).getLsbD 63 = false := by
  rw [BitVec.getLsbD_and]
  have : (BitVec.allOnes 64 >>> 1).getLsbD 63 = false := by decide
  rw [this, Bool.false_and]

theorem tw_gate_mod (a : BitVec 64) (k : Nat) (hk : k ≤ 63) :
    ((BitVec.allOnes 64 >>> 1) &&& a).toNat % 2 ^ k = a.toNat % 2 ^ k := by
  rw [BitVec.toNat_and]
  have h1 : (BitVec.allOnes 64 >>> 1).toNat = 2 ^ 63 - 1 := by decide
  rw [h1, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)

theorem tw_off_word (a : BitVec 64) :
    ((0#64 >>> 1) &&& a) ^^^ ((~~~(0#64 : BitVec 64)) <<< 63) = BitVec.allOnes 64 <<< 63 := by
  have h0 : (0#64 : BitVec 64) >>> 1 = 0#64 := by decide
  have h1 : (~~~(0#64 : BitVec 64)) <<< 63 = BitVec.allOnes 64 <<< 63 := by decide
  rw [h0, BitVec.zero_and, BitVec.zero_xor, h1]

theorem tw_off_mod (k : Nat) (hk : k ≤ 63) : (BitVec.allOnes 64 <<< 63).toNat % 2 ^ k = 0 := by
  have h1 : (BitVec.allOnes 64 <<< 63).toNat = 2 ^ 63 := by decide
  rw [h1]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)

theorem tw_off_bit : (BitVec.allOnes 64 <<< 63).getLsbD 63 = true := by decide

theorem tw_off_sar : ~~~((BitVec.allOnes 64 <<< 63).sshiftRight 63) = 0#64 := by decide

theorem tw_on_sar (x : BitVec 64) (h : x.getLsbD 63 = false) : ~~~(x.sshiftRight 63) = BitVec.allOnes 64 := by
  have hm : x.msb = false := by rw [BitVec.msb_eq_getLsbD_last]; exact h
  rw [BitVec.sshiftRight_eq_of_msb_false hm]
  have hz : x >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
    have hlt : x.toNat < 2 ^ 63 := by
      have := BitVec.msb_eq_false_iff_two_mul_lt.mp hm
      omega
    exact Nat.div_eq_of_lt hlt
  rw [hz]; decide

/-! ## 2. The argument's view of a table -/

/-- A port's memory: a word per address. -/
abbrev Mem := Nat → BitVec 64

def zeroMem : Mem := fun _ => 0#64

/-- The Twist address of a gated address word: its `k` low bits, and above them the null flag
(bit 63 of the word). A disabled access has the address `2 ^ k`. -/
def tkey (k : Nat) (t : BitVec 64) : Nat := t.toNat % 2 ^ k + (if t.getLsbD 63 then 2 ^ k else 0)

/-- The cycle of a cell at an assignment, as the argument reads it: the key from the gated address
word, the read word, and the written word `rv + inc`. -/
def cellOp (k : Nat) (w : Nat → BitVec 64) (cell : Nat) : TOp Nat 64 :=
  ⟨tkey k (w (twT cell)), w (twRv cell), w (twRv cell) ^^^ w (twInc cell)⟩

/-- The cells of port `P` among a region's effects, in program order. -/
def portCells (P : TwistPort) : List Effect → List Nat
  | [] => []
  | .twistRd p c _ _ :: es => if p = P then c :: portCells P es else portCells P es
  | _ :: es => portCells P es

/-- The cycles of a table: lane after lane, each lane's cells in program order. -/
def tableOps (P : TwistPort) (effs : List Effect) (ws : List (Nat → BitVec 64)) : List (TOp Nat 64) :=
  ws.flatMap fun w => (portCells P effs).map (cellOp P.logK w)

/-- **What the Twist argument on a region's table certifies** for port `P`: from the zero memory,
every cycle reads its key's state (`MemTwist.Reads`; the protocol's statement is
`Dsig.Piop.Twist.Shared.twist_shared_valid_field`). -/
def TwistFact (P : TwistPort) (src : SemSrc) (ws : List (Nat → BitVec 64)) : Prop :=
  Reads zeroMem [] (tableOps P (compile src).effects ws)

/-- An enabled access's cycle, from the read's and the write's rows: the key is the address's low
bits, and the written word is the word the program wrote. -/
theorem cell_on {k : Nat} (hk : k ≤ 63) {w : Nat → BitVec 64} {p : TwistPort} {cell en a v : Nat}
    (hR : EffOk w (.twistRd p cell en a)) (hW : EffOk w (.twistWr cell v)) (hen : w en = BitVec.allOnes 64) :
    cellOp k w cell = ⟨(w a).toNat % 2 ^ k, w (twRv cell), w v⟩ := by
  obtain ⟨_, _, hT⟩ := hR
  rw [hen, tw_null_on, BitVec.xor_zero] at hT
  have hbit : (w (twT cell)).getLsbD 63 = false := by rw [hT]; exact tw_gate_bit _
  have hinc : w (twInc cell) = w (twRv cell) ^^^ w v := by
    have h : w (twInc cell) = ~~~((w (twT cell)).sshiftRight 63) &&& (w (twRv cell) ^^^ w v) := hW
    rw [h, tw_on_sar _ hbit, BitVec.allOnes_and]
  unfold cellOp tkey
  rw [hbit, hinc, hT, tw_gate_mod _ _ hk, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  simp

/-- An enabled access's key, from the read's rows alone. -/
theorem key_on {k : Nat} (hk : k ≤ 63) {w : Nat → BitVec 64} {p : TwistPort} {cell en a : Nat}
    (hR : EffOk w (.twistRd p cell en a)) (hen : w en = BitVec.allOnes 64) :
    (cellOp k w cell).key = (w a).toNat % 2 ^ k := by
  obtain ⟨_, _, hT⟩ := hR
  rw [hen, tw_null_on, BitVec.xor_zero] at hT
  have hbit : (w (twT cell)).getLsbD 63 = false := by rw [hT]; exact tw_gate_bit _
  show tkey k (w (twT cell)) = _
  unfold tkey
  rw [hbit, hT, tw_gate_mod _ _ hk]
  simp

/-- A disabled access's cycle: the null address, reading and writing zero. -/
theorem cell_off {k : Nat} (hk : k ≤ 63) {w : Nat → BitVec 64} {p : TwistPort} {cell en a v : Nat}
    (hR : EffOk w (.twistRd p cell en a)) (hW : EffOk w (.twistWr cell v)) (hen : w en = 0#64) :
    cellOp k w cell = ⟨2 ^ k, 0#64, 0#64⟩ := by
  obtain ⟨_, hrv, hT⟩ := hR
  rw [hen, tw_off_word] at hT
  have hinc : w (twInc cell) = 0#64 := by
    have h : w (twInc cell) = ~~~((w (twT cell)).sshiftRight 63) &&& (w (twRv cell) ^^^ w v) := hW
    rw [h, hT, tw_off_sar, BitVec.zero_and]
  unfold cellOp tkey
  rw [hT, tw_off_bit, tw_off_mod k hk, hrv hen, hinc]
  simp

/-! ## 3. A log read against a memory -/

/-- The walk's state: the memory, and the open access `(cell, address)` if a read is waiting for
its write. -/
structure WSt where
  mem : Mem
  opened : Option (Nat × Nat)

/-- The memory with the word at `x` replaced. -/
def setMem (M : Mem) (x : Nat) (v : BitVec 64) : Mem := fun y => if y = x then v else M y

/-- One logged query against the memory of port `P`. A read of `P` must return the word at its
address and opens the access; the write of the open access stores its word; a write of a cell
with no open access (its read did not run) and every other query pass. `none`: a read returned
another word than the memory holds. -/
def wstep (P : TwistPort) (s : WSt) (qr : Query × Reply) : Option WSt :=
  match qr.1 with
  | .twistRd p cell a =>
    if p = P then
      (if qr.2 = [s.mem (a.toNat % 2 ^ P.logK)] then some ⟨s.mem, some (cell, a.toNat % 2 ^ P.logK)⟩ else none)
    else some s
  | .twistWr cell v =>
    match s.opened with
    | some (c, x) => if c = cell then some ⟨setMem s.mem x v, none⟩ else some s
    | none => some s
  | _ => some s

/-- A log against the memory of port `P`, in order. -/
def walk (P : TwistPort) : WSt → List (Query × Reply) → Option WSt
  | s, [] => some s
  | s, qr :: t =>
    match wstep P s qr with
    | some s' => walk P s' t
    | none => none

theorem walk_cons_some (P : TwistPort) (s s' : WSt) (qr : Query × Reply) (t : List (Query × Reply))
    (h : wstep P s qr = some s') : walk P s (qr :: t) = walk P s' t := by
  show (match wstep P s qr with | some s' => walk P s' t | none => none) = _
  rw [h]

theorem filterMap_cons_some {w : Nat → BitVec 64} {e : Effect} {qr : Query × Reply} (es : List Effect)
    (h : portQR w e = some qr) : (e :: es).filterMap (portQR w) = qr :: es.filterMap (portQR w) := by
  rw [List.filterMap_cons, h]

theorem filterMap_cons_none {w : Nat → BitVec 64} {e : Effect} (es : List Effect)
    (h : portQR w e = none) : (e :: es).filterMap (portQR w) = es.filterMap (portQR w) := by
  rw [List.filterMap_cons, h]

/-- **A table's lanes run the memory**: from `M`, each lane's log in turn is a walk that ends with
no access open, and the last ends at `M'`. -/
def LanesRun (P : TwistPort) (effs : List Effect) : Mem → List (Nat → BitVec 64) → Mem → Prop
  | M, [], M' => M = M'
  | M, w :: ws, M' => ∃ M1, walk P ⟨M, none⟩ (effs.filterMap (portQR w)) = some ⟨M1, none⟩ ∧ LanesRun P effs M1 ws M'

/-! ## 4. Bracketed accesses -/

/-- A region's memory effects are bracketed: every read is followed, before any other memory
effect, by the write of its cell, and no write stands without its read. The state is the read
waiting for its write. -/
def wfGo : Option (TwistPort × Nat) → List Effect → Bool
  | o, [] => o.isNone
  | o, e :: es =>
    match e, o with
    | .twistRd p c _ _, none => wfGo (some (p, c)) es
    | .twistRd .., some _ => false
    | .twistWr c' _, some (_, c) => c == c' && wfGo none es
    | .twistWr .., none => false
    | _, o => wfGo o es

/-- A region whose accesses are bracketed. -/
def twistWF (effs : List Effect) : Bool := wfGo none effs

/-- Whether an effect is a memory read or write. -/
def isTwist : Effect → Bool
  | .twistRd .. => true
  | .twistWr .. => true
  | _ => false

theorem wfGo_skip (o : Option (TwistPort × Nat)) (e : Effect) (es : List Effect) (h : isTwist e = false) :
    wfGo o (e :: es) = wfGo o es := by
  cases e <;> first | rfl | (simp [isTwist] at h)

theorem portCells_skip (P : TwistPort) (e : Effect) (es : List Effect) (h : isTwist e = false) :
    portCells P (e :: es) = portCells P es := by
  cases e <;> first | rfl | (simp [isTwist] at h)

theorem wstep_skip (P : TwistPort) (w : Nat → BitVec 64) (e : Effect) (h : isTwist e = false) (s : WSt)
    (qr : Query × Reply) (hq : portQR w e = some qr) : wstep P s qr = some s := by
  cases e with
  | twistRd _ _ _ _ => simp [isTwist] at h
  | twistWr _ _ => simp [isTwist] at h
  | call p => simp only [portQR] at hq; split at hq <;> first | (cases hq; rfl) | cases hq
  | read _ _ _ _ => simp only [portQR] at hq; split at hq <;> first | (cases hq; rfl) | cases hq
  | alloc _ _ _ => simp only [portQR] at hq; split at hq <;> first | (cases hq; rfl) | cases hq
  | hash _ _ _ => simp only [portQR] at hq; split at hq <;> first | (cases hq; rfl) | cases hq
  | mul _ _ _ _ => simp [portQR] at hq
  | field _ _ => simp [portQR] at hq
  | hashAl _ _ => simp only [portQR] at hq; cases hq; rfl
  | look p =>
    simp only [portQR] at hq
    split at hq
    · split at hq <;> (cases hq; rfl)
    · cases hq
  | tread _ => simp only [portQR] at hq; split at hq <;> first | (cases hq; rfl) | cases hq
  | block _ _ _ => simp only [portQR] at hq; cases hq; rfl

theorem walk_skip (P : TwistPort) (w : Nat → BitVec 64) (e : Effect) (es : List Effect) (h : isTwist e = false)
    (s : WSt) : walk P s ((e :: es).filterMap (portQR w)) = walk P s (es.filterMap (portQR w)) := by
  cases hq : portQR w e with
  | none => rw [filterMap_cons_none es hq]
  | some qr => rw [filterMap_cons_some es hq, walk_cons_some P s s qr _ (wstep_skip P w e h s qr hq)]

/-! ## 5. One lane -/

/-- The walk's memory is the argument's state on the real addresses. -/
def MInv (k : Nat) (M : Mem) (pre : List (TOp Nat 64)) : Prop := ∀ x, x < 2 ^ k → M x = val zeroMem pre x

/-- The cycle of a read waiting for its write, if it is of port `P`. -/
def pendOps (P : TwistPort) (w : Nat → BitVec 64) : Option (TwistPort × Nat) → List (TOp Nat 64)
  | some (p, c) => if p = P then [cellOp P.logK w c] else []
  | none => []

/-- The walk's open access is the waiting read's, when that read is of port `P` and ran. -/
def Pend (P : TwistPort) (w : Nat → BitVec 64) (o : Option (TwistPort × Nat)) (opn : Option (Nat × Nat)) : Prop :=
  match o with
  | none => opn = none
  | some (p, c) =>
    if p = P then ∃ en a, EffOk w (.twistRd p c en a) ∧
      opn = (if w en = BitVec.allOnes 64 then some (c, (w a).toNat % 2 ^ P.logK) else none)
    else opn = none

theorem reads_cons {m0 : Nat → BitVec 64} {pre : List (TOp Nat 64)} {o : TOp Nat 64} {t : List (TOp Nat 64)} :
    Reads m0 pre (o :: t) ↔ o.rd = val m0 pre o.key ∧ Reads m0 (pre ++ [o]) t := Iff.rfl

theorem reads_append {m0 : Nat → BitVec 64} : ∀ (a : List (TOp Nat 64)) (pre b : List (TOp Nat 64)),
    Reads m0 pre (a ++ b) → Reads m0 (pre ++ a) b
  | [], pre, b, h => by simpa using h
  | o :: a, pre, b, h => by
    have := reads_append a (pre ++ [o]) b h.2
    simpa [List.append_assoc] using this

/-- A cycle with a zero increment leaves every state. -/
theorem val_snoc_zero (pre : List (TOp Nat 64)) (o : TOp Nat 64) (h : o.rd = o.wr) (y : Nat) :
    val zeroMem (pre ++ [o]) y = val zeroMem pre y := by
  rw [val_snoc]
  split
  · simp [TOp.inc, h]
  · rfl

/-- **One lane.** From a memory that is the argument's state after `pre`, a lane's log (its
remaining effects `es`, with `o` the read waiting for its write) is a walk; it ends with no access
open, at a memory that is the argument's state after the lane's cycles, and the cycles after the
lane still read their states. -/
theorem lane_walk (P : TwistPort) (hk : P.logK ≤ 63) (w : Nat → BitVec 64) (later : List (TOp Nat 64)) :
    ∀ (es : List Effect) (o : Option (TwistPort × Nat)) (M : Mem) (opn : Option (Nat × Nat))
      (pre : List (TOp Nat 64)),
      (∀ e ∈ es, EffOk w e) → wfGo o es = true → MInv P.logK M pre → Pend P w o opn →
      Reads zeroMem pre (pendOps P w o ++ (portCells P es).map (cellOp P.logK w) ++ later) →
      ∃ M', walk P ⟨M, opn⟩ (es.filterMap (portQR w)) = some ⟨M', none⟩ ∧
        MInv P.logK M' (pre ++ (pendOps P w o ++ (portCells P es).map (cellOp P.logK w))) ∧
        Reads zeroMem (pre ++ (pendOps P w o ++ (portCells P es).map (cellOp P.logK w))) later
  | [], o, M, opn, pre, _, hwf, hM, hP, hR => by
    cases o with
    | some x => simp [wfGo] at hwf
    | none =>
      have hopn : opn = none := hP
      subst hopn
      refine ⟨M, rfl, ?_, ?_⟩
      · simpa [pendOps, portCells] using hM
      · simpa [pendOps, portCells] using hR
  | e :: es, o, M, opn, pre, hE, hwf, hM, hP, hR => by
    have hE' : ∀ e' ∈ es, EffOk w e' := fun e' h => hE e' (List.mem_cons_of_mem _ h)
    by_cases ht : isTwist e = false
    · rw [wfGo_skip o e es ht] at hwf
      rw [portCells_skip P e es ht] at hR ⊢
      rw [walk_skip P w e es ht]
      exact lane_walk P hk w later es o M opn pre hE' hwf hM hP hR
    · cases e with
      | twistRd p c en a =>
        have hRd : EffOk w (.twistRd p c en a) := hE _ List.mem_cons_self
        cases o with
        | some x => simp [wfGo] at hwf
        | none =>
          have hwf' : wfGo (some (p, c)) es = true := hwf
          have hopn : opn = none := hP
          subst hopn
          by_cases hp : p = P
          · -- a read of this port: the cycle waits for the write
            have hRe : Reads zeroMem pre (pendOps P w (some (p, c)) ++ (portCells P es).map (cellOp P.logK w) ++ later) := by
              simpa [pendOps, portCells, hp] using hR
            have hcyc : pre ++ (pendOps P w none ++ (portCells P (Effect.twistRd p c en a :: es)).map (cellOp P.logK w)) =
                pre ++ (pendOps P w (some (p, c)) ++ (portCells P es).map (cellOp P.logK w)) := by
              simp [pendOps, portCells, hp]
            rw [hcyc]
            rcases hRd.1.1 with h0 | h1
            · -- disabled: nothing logged
              have hq : portQR w (Effect.twistRd p c en a) = none := by
                simp only [portQR]
                rw [ite_neg']
                rw [h0]; decide
              have hPend : Pend P w (some (p, c)) none := by
                show (if p = P then _ else _)
                rw [ite_pos' hp]
                refine ⟨en, a, hRd, ?_⟩
                rw [ite_neg']
                rw [h0]; decide
              rw [filterMap_cons_none es hq]
              exact lane_walk P hk w later es (some (p, c)) M none pre hE' hwf' hM hPend hRe
            · -- enabled: the read returns the memory's word
              have hq : portQR w (Effect.twistRd p c en a) = some (.twistRd p c (w a), [w (twRv c)]) := by
                simp only [portQR]
                rw [ite_pos' h1]
              have hhead : (cellOp P.logK w c).rd = val zeroMem pre (cellOp P.logK w c).key := by
                have : Reads zeroMem pre (cellOp P.logK w c :: ((portCells P es).map (cellOp P.logK w) ++ later)) := by
                  simpa [pendOps, hp] using hRe
                exact this.1
              rw [key_on hk hRd h1] at hhead
              have hlt : (w a).toNat % 2 ^ P.logK < 2 ^ P.logK := Nat.mod_lt _ (Nat.two_pow_pos _)
              have hrd : w (twRv c) = M ((w a).toNat % 2 ^ P.logK) := by
                rw [hM _ hlt]; exact hhead
              have hPend : Pend P w (some (p, c)) (some (c, (w a).toNat % 2 ^ P.logK)) := by
                show (if p = P then _ else _)
                rw [ite_pos' hp]
                refine ⟨en, a, hRd, ?_⟩
                rw [ite_pos' h1]
              have hstep : wstep P ⟨M, none⟩ (Query.twistRd p c (w a), [w (twRv c)]) =
                  some ⟨M, some (c, (w a).toNat % 2 ^ P.logK)⟩ := by
                simp only [wstep]
                rw [ite_pos' hp, ite_pos' (by rw [hrd])]
              rw [filterMap_cons_some es hq, walk_cons_some P _ _ _ _ hstep]
              exact lane_walk P hk w later es (some (p, c)) M _ pre hE' hwf' hM hPend hRe
          · -- a read of another port
            have hRe : Reads zeroMem pre (pendOps P w (some (p, c)) ++ (portCells P es).map (cellOp P.logK w) ++ later) := by
              simpa [pendOps, portCells, hp] using hR
            have hcyc : pre ++ (pendOps P w none ++ (portCells P (Effect.twistRd p c en a :: es)).map (cellOp P.logK w)) =
                pre ++ (pendOps P w (some (p, c)) ++ (portCells P es).map (cellOp P.logK w)) := by
              simp [pendOps, portCells, hp]
            rw [hcyc]
            have hPend : Pend P w (some (p, c)) none := by
              show (if p = P then _ else _)
              rw [ite_neg' hp]
            have hwalk : walk P ⟨M, none⟩ ((Effect.twistRd p c en a :: es).filterMap (portQR w)) =
                walk P ⟨M, none⟩ (es.filterMap (portQR w)) := by
              cases hq : portQR w (Effect.twistRd p c en a) with
              | none => rw [filterMap_cons_none es hq]
              | some qr =>
                rw [filterMap_cons_some es hq]
                simp only [portQR] at hq
                split at hq
                · cases hq
                  have : wstep P ⟨M, none⟩ (Query.twistRd p c (w a), [w (twRv c)]) = some ⟨M, none⟩ := by
                    simp only [wstep]; rw [ite_neg' hp]
                  rw [walk_cons_some P _ _ _ _ this]
                · cases hq
            rw [hwalk]
            exact lane_walk P hk w later es (some (p, c)) M none pre hE' hwf' hM hPend hRe
      | twistWr c' v =>
        have hWr : EffOk w (.twistWr c' v) := hE _ List.mem_cons_self
        cases o with
        | none => simp [wfGo] at hwf
        | some x =>
          obtain ⟨p, c⟩ := x
          have hwf2 : (c == c' && wfGo none es) = true := hwf
          simp only [Bool.and_eq_true, beq_iff_eq] at hwf2
          obtain ⟨hc, hwf'⟩ := hwf2
          subst hc
          have hq : portQR w (Effect.twistWr c v) = some (.twistWr c (w v), []) := rfl
          have hpc : portCells P (Effect.twistWr c v :: es) = portCells P es := rfl
          rw [hpc] at hR ⊢
          rw [filterMap_cons_some es hq]
          by_cases hp : p = P
          · have hPd : ∃ en a, EffOk w (.twistRd p c en a) ∧
                opn = (if w en = BitVec.allOnes 64 then some (c, (w a).toNat % 2 ^ P.logK) else none) := by
              have : (if p = P then _ else _) := hP
              rwa [ite_pos' hp] at this
            obtain ⟨en, a, hRd, hopn⟩ := hPd
            have hpo : pendOps P w (some (p, c)) = [cellOp P.logK w c] := by simp [pendOps, hp]
            rw [hpo] at hR ⊢
            have hRc : Reads zeroMem pre (cellOp P.logK w c :: ((portCells P es).map (cellOp P.logK w) ++ later)) := by
              simpa using hR
            obtain ⟨hhead, hrest⟩ := hRc
            have hrest' : Reads zeroMem (pre ++ [cellOp P.logK w c])
                (pendOps P w none ++ (portCells P es).map (cellOp P.logK w) ++ later) := by
              simpa [pendOps] using hrest
            have hcyc : pre ++ ([cellOp P.logK w c] ++ (portCells P es).map (cellOp P.logK w)) =
                (pre ++ [cellOp P.logK w c]) ++ (pendOps P w none ++ (portCells P es).map (cellOp P.logK w)) := by
              simp [pendOps]
            rw [hcyc]
            rcases hRd.1.1 with h0 | h1
            · -- the read did not run: the cycle is the null address with a zero increment
              have hopn' : opn = none := by rw [hopn, ite_neg']; rw [h0]; decide
              subst hopn'
              have hcell := cell_off hk hRd hWr h0
              have hM' : MInv P.logK M (pre ++ [cellOp P.logK w c]) := by
                intro x hx
                rw [val_snoc_zero pre _ (by rw [hcell]) x]
                exact hM x hx
              have hstep : wstep P ⟨M, none⟩ (Query.twistWr c (w v), []) = some ⟨M, none⟩ := rfl
              rw [walk_cons_some P _ _ _ _ hstep]
              exact lane_walk P hk w later es none M none _ hE' hwf' hM' rfl hrest'
            · -- the read ran: the write stores the program's word
              have hopn' : opn = some (c, (w a).toNat % 2 ^ P.logK) := by rw [hopn, ite_pos' h1]
              subst hopn'
              have hcell := cell_on hk hRd hWr h1
              rw [hcell] at hhead
              have hM' : MInv P.logK (setMem M ((w a).toNat % 2 ^ P.logK) (w v)) (pre ++ [cellOp P.logK w c]) := by
                intro x hx
                rw [val_snoc, hcell]
                show (if x = (w a).toNat % 2 ^ P.logK then w v else M x) = _
                by_cases hx' : x = (w a).toNat % 2 ^ P.logK
                · subst hx'
                  simp only [↓reduceIte, TOp.inc]
                  have hh : w (twRv c) = val zeroMem pre ((w a).toNat % 2 ^ P.logK) := hhead
                  rw [← hh, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
                · rw [ite_neg' hx', ite_neg' (fun h => hx' h.symm)]
                  exact hM x hx
              have hstep : wstep P ⟨M, some (c, (w a).toNat % 2 ^ P.logK)⟩ (Query.twistWr c (w v), []) =
                  some ⟨setMem M ((w a).toNat % 2 ^ P.logK) (w v), none⟩ := by
                simp [wstep]
              rw [walk_cons_some P _ _ _ _ hstep]
              exact lane_walk P hk w later es none _ none _ hE' hwf' hM' rfl hrest'
          · -- the write of another port's access
            have hopn : opn = none := by
              have : (if p = P then _ else _) := hP
              rwa [ite_neg' hp] at this
            subst hopn
            have hpo : pendOps P w (some (p, c)) = [] := by simp [pendOps, hp]
            rw [hpo] at hR ⊢
            have hstep : wstep P ⟨M, none⟩ (Query.twistWr c (w v), []) = some ⟨M, none⟩ := rfl
            rw [walk_cons_some P _ _ _ _ hstep]
            exact lane_walk P hk w later es none M none pre hE' hwf' hM rfl (by simpa [pendOps] using hR)
      | call _ => simp [isTwist] at ht
      | read _ _ _ _ => simp [isTwist] at ht
      | alloc _ _ _ => simp [isTwist] at ht
      | hash _ _ _ => simp [isTwist] at ht
      | mul _ _ _ _ => simp [isTwist] at ht
      | field _ _ => simp [isTwist] at ht
      | hashAl _ _ => simp [isTwist] at ht
      | look _ => simp [isTwist] at ht
      | tread _ => simp [isTwist] at ht
      | block _ _ _ => simp [isTwist] at ht

/-! ## 6. A table -/

/-- **A table.** From a memory that is the argument's state after `pre`, the lanes run the memory,
and end at the argument's state after the table's cycles. -/
theorem table_walk (P : TwistPort) (hk : P.logK ≤ 63) (effs : List Effect) (hwf : twistWF effs = true) :
    ∀ (ws : List (Nat → BitVec 64)) (M : Mem) (pre : List (TOp Nat 64)),
      (∀ w ∈ ws, ∀ e ∈ effs, EffOk w e) → MInv P.logK M pre → Reads zeroMem pre (tableOps P effs ws) →
      ∃ M', LanesRun P effs M ws M' ∧ MInv P.logK M' (pre ++ tableOps P effs ws)
  | [], M, pre, _, hM, _ => ⟨M, rfl, by simpa [tableOps] using hM⟩
  | w :: ws, M, pre, hE, hM, hR => by
    have hops : tableOps P effs (w :: ws) = (portCells P effs).map (cellOp P.logK w) ++ tableOps P effs ws := by
      simp [tableOps]
    rw [hops] at hR ⊢
    obtain ⟨M1, hw1, hM1, hR1⟩ := lane_walk P hk w (tableOps P effs ws) effs none M none pre
      (hE w List.mem_cons_self) hwf hM rfl (by simpa [pendOps] using hR)
    have hM1' : MInv P.logK M1 (pre ++ (portCells P effs).map (cellOp P.logK w)) := by simpa [pendOps] using hM1
    have hR1' : Reads zeroMem (pre ++ (portCells P effs).map (cellOp P.logK w)) (tableOps P effs ws) := by
      simpa [pendOps] using hR1
    obtain ⟨M', hrun, hM'⟩ := table_walk P hk effs hwf ws M1 _
      (fun w' h => hE w' (List.mem_cons_of_mem _ h)) hM1' hR1'
    exact ⟨M', ⟨M1, hw1, hrun⟩, by simpa [List.append_assoc] using hM'⟩

/-- **A region's lanes are one run of its memory port.** Take a table of lanes, each satisfying the
region's compiled circuit; let the region's accesses be bracketed, and let the Twist argument hold
of the table's cells (`TwistFact`). Then the lanes' logs, in table order, run the memory of port
`P` from zero: every read that ran returned the word last written at its address (zero if none),
and every write of a read that ran stored its word. The memory at the end is the argument's final
state on the port's `2 ^ logK` addresses. -/
theorem twist_table_sound (P : TwistPort) (hk : P.logK ≤ 63) (src : SemSrc) (h1 : 1 ≤ src.cost)
    (h64 : src.cost < 2 ^ 64) (ws : List (Nat → BitVec 64))
    (hsat : ∀ w ∈ ws, (compile src).circuit.Sat w)
    (hwf : twistWF (compile src).effects = true) (hT : TwistFact P src ws) :
    ∃ M', LanesRun P (compile src).effects zeroMem ws M' ∧
      ∀ x, x < 2 ^ P.logK → M' x = val zeroMem (tableOps P (compile src).effects ws) x := by
  obtain ⟨M', hrun, hM'⟩ := table_walk P hk (compile src).effects hwf ws zeroMem []
    (fun w hw => compile_effOk src h1 h64 w (hsat w hw)) (fun _ _ => rfl) hT
  exact ⟨M', hrun, fun x hx => by simpa using hM' x hx⟩

/-- The lanes of a table as the evaluator's logs: each lane's log is `evalSrc`'s on the lane's
inputs and the replies its ports hold. -/
def EvalRun (P : TwistPort) (src : SemSrc) : Mem → List (Nat → BitVec 64) → Mem → Prop
  | M, [], M' => M = M'
  | M, w :: ws, M' => ∃ M1,
      walk P ⟨M, none⟩ (evalSrc src (w wArg0) (w wArg1) (w wFuelIn) (carryOf src w)
        (((compile src).effects.filterMap (portQR w)).map Prod.snd)).log = some ⟨M1, none⟩ ∧
      EvalRun P src M1 ws M'

theorem evalRun_of_lanesRun (P : TwistPort) (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) :
    ∀ (ws : List (Nat → BitVec 64)) (M M' : Mem),
      (∀ w ∈ ws, (compile src).circuit.Sat w ∧ (compile src).FieldSat w ∧ w wEn = BitVec.allOnes 64) →
      LanesRun P (compile src).effects M ws M' → EvalRun P src M ws M'
  | [], _, _, _, h => h
  | w :: ws, M, M', hs, ⟨M1, hw, hrest⟩ => by
    obtain ⟨hsat, hfield, hen⟩ := hs w List.mem_cons_self
    refine ⟨M1, ?_, evalRun_of_lanesRun P src h1 h64 ws M1 M' (fun w' h => hs w' (List.mem_cons_of_mem _ h)) hrest⟩
    rw [compile_refines src h1 h64 w hsat hfield hen]
    exact hw

/-- **The source programs run the memory.** For a table of enabled lanes, the logs of the source
program itself (`evalSrc`, on each lane's inputs and the replies its ports hold) run the memory of
port `P` from zero, lane after lane. -/
theorem twist_table_evalSrc (P : TwistPort) (hk : P.logK ≤ 63) (src : SemSrc) (h1 : 1 ≤ src.cost)
    (h64 : src.cost < 2 ^ 64) (ws : List (Nat → BitVec 64))
    (hsat : ∀ w ∈ ws, (compile src).circuit.Sat w ∧ (compile src).FieldSat w ∧ w wEn = BitVec.allOnes 64)
    (hwf : twistWF (compile src).effects = true) (hT : TwistFact P src ws) :
    ∃ M', EvalRun P src zeroMem ws M' ∧
      ∀ x, x < 2 ^ P.logK → M' x = val zeroMem (tableOps P (compile src).effects ws) x := by
  obtain ⟨M', hrun, hM'⟩ := twist_table_sound P hk src h1 h64 ws (fun w hw => (hsat w hw).1) hwf hT
  exact ⟨M', evalRun_of_lanesRun P src h1 h64 ws _ _ hsat hrun, hM'⟩

theorem reads_take {m0 : Nat → BitVec 64} : ∀ (a pre b : List (TOp Nat 64)), Reads m0 pre (a ++ b) → Reads m0 pre a
  | [], _, _, _ => trivial
  | o :: a, pre, b, h => ⟨h.1, reads_take a (pre ++ [o]) b h.2⟩

/-- The Twist fact of a table holds of every prefix of its lanes: time is the table's order. -/
theorem twistFact_prefix (P : TwistPort) (src : SemSrc) (ens rest : List (Nat → BitVec 64))
    (h : TwistFact P src (ens ++ rest)) : TwistFact P src ens := by
  unfold TwistFact tableOps at h ⊢
  rw [List.flatMap_append] at h
  exact reads_take _ _ _ h

/-- **A committed table: its enabled lanes, then its padding.** The table the prover commits is
the region's enabled lanes followed by disabled ones (`2 ^ lane_vars` in all), and the Twist
argument runs over all of them. The source program's logs on the enabled lanes run the memory from
zero. -/
theorem twist_table_evalSrc_active (P : TwistPort) (hk : P.logK ≤ 63) (src : SemSrc) (h1 : 1 ≤ src.cost)
    (h64 : src.cost < 2 ^ 64) (ens rest : List (Nat → BitVec 64))
    (hsat : ∀ w ∈ ens, (compile src).circuit.Sat w ∧ (compile src).FieldSat w ∧ w wEn = BitVec.allOnes 64)
    (hwf : twistWF (compile src).effects = true) (hT : TwistFact P src (ens ++ rest)) :
    ∃ M', EvalRun P src zeroMem ens M' ∧
      ∀ x, x < 2 ^ P.logK → M' x = val zeroMem (tableOps P (compile src).effects ens) x :=
  twist_table_evalSrc P hk src h1 h64 ens hsat hwf (twistFact_prefix P src ens rest hT)

end PanZk.Zkvm.SemVmTwist

#assert_std_axioms PanZk.Zkvm.SemVmTwist.twist_table_evalSrc_active
#assert_std_axioms PanZk.Zkvm.SemVmTwist.lane_walk
#assert_std_axioms PanZk.Zkvm.SemVmTwist.twist_table_sound
#assert_std_axioms PanZk.Zkvm.SemVmTwist.twist_table_evalSrc

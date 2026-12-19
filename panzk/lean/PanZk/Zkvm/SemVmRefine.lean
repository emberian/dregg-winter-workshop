import PanZk.Zkvm.ExecLookup
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmRefine` — what a satisfying assignment of a compiled region means

`SemVmRegionsEmit.SemReg.compile` turns a source program (`SemSrc`) into a word circuit. This
module gives the source program a meaning and proves the circuit has no other.

1. **The evaluator (`evalSrc`).** A pure function of a lane's inputs `(arg0, arg1, fuel_in)` and
   an oracle trace: the replies, in order, to the queries the program makes (`Query`: a call
   `(callee, arg0, arg1, fuel)` answered by `(ret0, fuel_out, status)`, an arena read of a cell
   answered by its `(fst, snd)`, an allocation of one or two pair cells answered by the pointer, a
   sponge instance answered by its output words, as many as the query names: four for a one-block
   hash, 25 for a permutation). It returns `ret0`, `fuel_out`, `status` and
   the log of `(query, reply)` pairs it made. An effect runs when its condition's bit 0 is set and
   the status is `0`; a callee's nonzero status becomes the caller's.
2. **Refinement (`compile_refines`).** For every `src` and every assignment satisfying
   `(compile src).circuit` with an enabled lane (`en = !0`): `evalSrc` on the lane's inputs and on
   the replies its enabled ports hold returns exactly the lane's `ret0`, `fuel_out` and `status`
   words, and its log is exactly the enabled ports, in program order, each with the query its
   words name and the reply its oracle words hold.
3. **What an accepted trace means (`book_sound`, `entry_sound`).** A book's semantics over a heap
   (cell to pair) and a sponge (a relation on instance records) is `BookSem`: the records that
   derive, a record deriving when its region `Runs` with calls that derive
   (`ExecLookup.Derives`). If every lane satisfies its region's circuit and field system (what the
   region and field coprocessors prove), every enabled exec port's
   words are some lane's record (the exec link), every enabled arena port reads the heap (the
   arena link), and every enabled hash port is a sponge instance (the hash link and the sponge
   circuit), then every enabled lane's record and the entry's are in `BookSem`. Those three are
   the only hypotheses. The semantics is a relation because an allocation may return any cell
   holding its pairs.
4. **Field values.** A region may compute in `GF(2^320)`: the evaluator gives `SOp.extLin`
   (`c + Σ κ_i x_{a_i}^(2^{f_i})`, a product by a constant `κ_i` a coefficient, not a field row),
   `extMul`, `extFromWords` and `extToWords` their meaning in `BinExt320` (`estepX`), and
   `compile_refines` takes, beside the word circuit, the region's field system (`FieldSat`: every
   field row holds on the lane's slots, and every slot of the block has zero tail words). Its slots
   then hold the canonical encodings of their values (`compile_slots_canonical`), and a lane that
   fails its field system is refused by the field coprocessor's protocol
   (`field_rows_rejected`, `BinExtRecursion.binExtMul_end_to_end_sound_binExt320` on the compiled
   rows).
5. **Teeth.** `tooth_book_sound_satisfiable`: a two-lane trace meets every hypothesis.
   `tooth_heap_load_bearing`: a lane that reads `999` where the heap holds `0` satisfies its
   circuit and is outside the semantics. `tooth_field_satisfiable`, `tooth_field_rows_load_bearing`
   (a lane claiming `X (X + 1) = 7` satisfies its word circuit, fails its field system, and the
   evaluator says `6`) and `tooth_field_tail_load_bearing` (a nonzero tail word passes every field
   row and leaves the slot non-canonical). `tooth_coef_satisfiable`, `tooth_coef_load_bearing`: a
   product by the constant `X` is a coefficient in the output's row (no multiplying row), and a lane
   that drops it satisfies its word circuit and fails its field system.
-/

namespace PanZk.Zkvm.SemVmRefine

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open Dsig.BinField (BinExt320)
open PanZk.Zkvm.BinExtRecursion (BinExtLin BinExtRow BinExtTerm evalLin evalLinTerms evalSlot TailZero frob frob_add
  frob_eq_npow frob_add_char2 frob_zero binExt320_isChar2 canonicalSlot evalSlot_canonicalSlot tailZero_canonicalSlot
  binExtSlot_eq_iff_bits_and_tail evalSlot_eq_fromBits)
open PanZk.Zkvm.BinExtVole (limbOf fromBits packBits testBit_packBits limbOf_ofWords_0 limbOf_ofWords_1
  limbOf_ofWords_2 limbOf_ofWords_3 limbOf_ofWords_4)

set_option autoImplicit false

/-! ## 1. The evaluator -/

/-- A query a region makes of its environment. -/
inductive Query where
  | call (callee arg0 arg1 fuel : BitVec 64) (carry : List (BitVec 64))
  | read (cell : BitVec 64)
  | alloc (cells : List (BitVec 64 × BitVec 64))
  /-- A sponge instance on the input words `ins`, answered by its `nout` output words: four for a
  one-block hash (`SOp.hash`), the port's output count for an aligned one (`SOp.hashAl`; 25 for a
  permutation). The width is part of the query because the links fix it: a lookup hash port holds
  a 12-word sponge record, an aligned port its companion's entry or a 50-word permutation. -/
  | hash (ins : List (BitVec 64)) (nout : Nat)
  /-- A keyed static read: the lane of region `region` that ran on `(arg0, arg1)` and `carry`,
  answered by its record's `fuel_in, ret0, fuel_out, status`. -/
  | look (region arg0 arg1 : BitVec 64) (carry : List (BitVec 64))
  /-- A static read by position of a lane of region `region`, answered by its record's other
  words, its inputs among them. -/
  | peek (region : BitVec 64)
  /-- A read of the row of the public table `tbl` that `key` names, answered by its words. -/
  | table (tbl : List (List (BitVec 64))) (key : BitVec 64)
  /-- A hosted circuit `c` on the input words `ins`, answered by its output words. -/
  | block (c : WordCircuit) (ins : List (BitVec 64))
  deriving DecidableEq, Repr

/-- A reply: `(ret0, fuel_out, status)` to a call, `(fst, snd)` to a read, the pointer to an
allocation, the `nout` output words to a hash. -/
abbrev Reply := List (BitVec 64)

def maskOf (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0#64

/-- The evaluator's state: the values, the status and running fuel, the replies not yet read, and
the log of queries made with their replies. -/
structure ESt where
  vals : List (BitVec 64)
  status : BitVec 64
  fuel : BitVec 64
  rs : List Reply
  log : List (Query × Reply)

namespace ESt

def v (es : ESt) (i : Nat) : BitVec 64 := es.vals.getD i 0#64

def pushAll (xs : List (BitVec 64)) (es : ESt) : ESt := { es with vals := es.vals ++ xs }

def push (x : BitVec 64) (es : ESt) : ESt := es.pushAll [x]

/-- The next reply. -/
def reply (es : ESt) : Reply := es.rs.headD []

/-- Ask `q`: the next reply is read and logged with it. -/
def ask (q : Query) (es : ESt) : ESt := { es with rs := es.rs.tail, log := es.log ++ [(q, es.reply)] }

/-- An effect under condition `c` runs: the status is `0` and bit 0 of `c` is set. -/
def runs (es : ESt) (c : BitVec 64) : Bool := decide (es.status = 0#64) && c.getLsbD 0

end ESt

open ESt

def readOp (en : Bool) (p : BitVec 64) (es : ESt) : ESt :=
  if en then (es.ask (.read p)).pushAll [es.reply.getD 0 0#64, es.reply.getD 1 0#64]
  else es.pushAll [0#64, 0#64]

def allocOp (en : Bool) (cells : List (BitVec 64 × BitVec 64)) (es : ESt) : ESt :=
  if en then (es.ask (.alloc cells)).push (es.reply.getD 0 0#64) else es.push 0#64

/-- A hash record: cells `p` and `p ^ 1`. -/
def hashReadOp (en : Bool) (p : BitVec 64) (es : ESt) : ESt :=
  if en then
    let e1 := es.ask (.read p)
    (e1.ask (.read (p ^^^ 1#64))).pushAll
      [es.reply.getD 0 0#64, es.reply.getD 1 0#64, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64]
  else es.pushAll [0#64, 0#64, 0#64, 0#64]

def hashOp (en : Bool) (ins : List (BitVec 64)) (es : ESt) : ESt :=
  if en then (es.ask (.hash ins 4)).pushAll
      [es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, es.reply.getD 3 0#64]
  else es.pushAll [0#64, 0#64, 0#64, 0#64]

/-- An aligned hash: asked in every lane, whatever the status. -/
def hashAlOp (ins : List (BitVec 64)) (nout : Nat) (es : ESt) : ESt :=
  (es.ask (.hash ins nout)).pushAll ((List.range nout).map fun i => es.reply.getD i 0#64)

/-- A call with the running fuel: the reply's `fuel_out` becomes the running fuel and its status
the caller's. -/
def callOp (en : Bool) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) (es : ESt) : ESt :=
  if en then
    ({ es.ask (.call k a0 a1 es.fuel cs) with fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).push
      (es.reply.getD 0 0#64)
  else es.push 0#64

/-- A keyed static read: the reply is the words `fuel_in, ret0, fuel_out, status` of the record of
region `k` on `(a0, a1)` and the carried inputs `cs`; status and fuel are the reader's own. -/
def lookOp (en : Bool) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) (es : ESt) : ESt :=
  if en then (es.ask (.look k a0 a1 cs)).pushAll
      [es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, es.reply.getD 3 0#64]
  else es.pushAll [0#64, 0#64, 0#64, 0#64]

/-- A static read by position: the reply is the words `arg0, arg1, fuel_in, ret0, fuel_out, status,
carry..` of a record of region `k`; status and fuel are the reader's own. -/
def peekOp (en : Bool) (k : BitVec 64) (n : Nat) (es : ESt) : ESt :=
  if en then (es.ask (.peek k)).pushAll ((List.range (6 + n)).map fun i => es.reply.getD i 0#64)
  else es.pushAll ((List.range (6 + n)).map fun _ => 0#64)

/-- A public table read: the reply is the `n` words of the row of `tbl` that `key` names
(`ReplyOk`); status and fuel are the reader's own. -/
def treadOp (en : Bool) (tbl : List (List (BitVec 64))) (key : BitVec 64) (n : Nat) (es : ESt) : ESt :=
  if en then (es.ask (.table tbl key)).pushAll ((List.range n).map fun i => es.reply.getD i 0#64)
  else es.pushAll ((List.range n).map fun _ => 0#64)

def trapOp (en : Bool) (es : ESt) : ESt := if en then { es with status := 2#64 } else es

/-- A hosted circuit: asked in every lane, whatever the status; the reply is its output words. -/
def blockOp (c : WordCircuit) (ins : List (BitVec 64)) (es : ESt) : ESt :=
  (es.ask (.block c ins)).pushAll ((List.range c.outputWords).map fun i => es.reply.getD i 0#64)

def estep (es : ESt) : SOp → ESt
  | .const c => es.push c
  | .xor a b => es.push (es.v a ^^^ es.v b)
  | .not a => es.push (~~~es.v a)
  | .and a b => es.push (es.v a &&& es.v b)
  | .or a b => es.push (es.v a ||| es.v b)
  | .shift a op => es.push (op.eval (es.v a))
  | .add a b => es.push (es.v a + es.v b)
  | .sub a b => es.push (es.v a - es.v b)
  | .mul a b => es.pushAll [BitVec.ofNat 64 ((es.v a).toNat * (es.v b).toNat),
      BitVec.ofNat 64 ((es.v a).toNat * (es.v b).toNat / 2 ^ 64)]
  | .ltu a b => es.push (maskOf (decide ((es.v a).toNat < (es.v b).toNat)))
  | .isZero a => es.push (maskOf (decide (es.v a = 0#64)))
  | .neZero a => es.push (maskOf (decide (es.v a ≠ 0#64)))
  | .bit0 a => es.push (maskOf ((es.v a).getLsbD 0))
  | .mux m t f => es.push (if (es.v m).getLsbD 0 then es.v t else es.v f)
  | .trap c => trapOp (es.runs (es.v c)) es
  | .consRead c p => readOp (es.runs (es.v c)) (es.v p) es
  | .consAlloc c f g => allocOp (es.runs (es.v c)) [(es.v f, es.v g)] es
  | .hashRead c p => hashReadOp (es.runs (es.v c)) (es.v p) es
  | .hashAlloc c v0 v1 v2 v3 => allocOp (es.runs (es.v c)) [(es.v v0, es.v v1), (es.v v2, es.v v3)] es
  | .hash c ins => hashOp (es.runs (es.v c)) (ins.map es.v) es
  | .call c k a0 a1 cs _ => callOp (es.runs (es.v c)) (es.v k) (es.v a0) (es.v a1) (cs.map es.v) es
  | .callRow0 c src a0 a1 cs => callOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es
  | .hashAl ins nout => hashAlOp (ins.map es.v) nout es
  | .look c src _ a0 a1 cs => lookOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es
  | .peek c src _ n => peekOp (es.runs (es.v c)) (BitVec.ofNat 64 src) n es
  | .tread c key tbl _ n => treadOp (es.runs (es.v c)) (normTbl n tbl) (es.v key) n es
  | .extLin .. => es
  | .extMul .. => es
  | .extFromWords .. => es
  | .extToWords .. => es
  | .block c ins => blockOp c.val ((List.range c.val.inputWords).map fun i => (ins.map es.v).getD i 0#64) es

/-- The five 64-bit limbs of a field element. -/
def limbs (x : BinExt320) : List (BitVec 64) := (List.range 5).map fun k => BitVec.ofNat 64 (limbOf x k)

def xv (xs : List BinExt320) (i : Nat) : BinExt320 := xs.getD i 0

/-- One operation with the field values (`GF(2^320)`, `BinExt320`). -/
def estepX (p : ESt × List BinExt320) : SOp → ESt × List BinExt320
  | .extLin c ts => (p.1, p.2 ++ [ts.foldl (fun acc t => acc + t.2.2 * frob t.2.1 (xv p.2 t.1)) c])
  | .extMul a b => (p.1, p.2 ++ [xv p.2 a * xv p.2 b])
  | .extFromWords ws =>
    (p.1, p.2 ++ [BinExt320.ofWords ((ws.map p.1.v).getD 0 0#64).toNat ((ws.map p.1.v).getD 1 0#64).toNat
      ((ws.map p.1.v).getD 2 0#64).toNat ((ws.map p.1.v).getD 3 0#64).toNat ((ws.map p.1.v).getD 4 0#64).toNat])
  | .extToWords a => (p.1.pushAll (limbs (xv p.2 a)), p.2)
  | op => (estep p.1 op, p.2)

/-- What a lane returns, and the queries it made with their replies. -/
structure Outcome where
  ret : BitVec 64
  fuelOut : BitVec 64
  status : BitVec 64
  log : List (Query × Reply)
  deriving DecidableEq, Repr

/-- The start of a lane: status `1` (out of fuel) when `fuel_in < cost`, running fuel
`fuel_in - cost`; the values `arg0, arg1` and the carried inputs. -/
def einit (src : SemSrc) (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply) : ESt :=
  { vals := [a0, a1] ++ cs, status := if fuelIn.toNat < src.cost then 1#64 else 0#64,
    fuel := fuelIn - BitVec.ofNat 64 src.cost, rs, log := [] }

/-- **The meaning of a source program.** Run its operations on `(arg0, arg1, fuel_in)` and its
carried inputs `cs` with the replies `rs`: `ret0` is the return value when the status is `0`
(else `0`), `fuel_out` is `fuel_in` when the region cannot pay its cost (else the running fuel). -/
def evalSrc (src : SemSrc) (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply) : Outcome :=
  let es := (src.ops.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1
  { ret := if es.status = 0#64 then es.v src.ret else 0#64
    fuelOut := if fuelIn.toNat < src.cost then fuelIn else es.fuel
    status := es.status
    log := es.log }

/-- The query and reply of an effect's port, when its `en` is `!0`. -/
def portQR (w : Nat → BitVec 64) : Effect → Option (Query × Reply)
  | .call p => if w p.en = BitVec.allOnes 64 then
      some (.call (w p.callee) (w p.arg0) (w p.arg1) (w p.fuelIn) (p.carry.map w), [w p.ret, w p.fuelOut, w p.status])
      else none
  | .read en a f s => if w en = BitVec.allOnes 64 then some (.read (w a), [w f, w s]) else none
  | .alloc en ptr cells => if w en = BitVec.allOnes 64 then
      some (.alloc (cells.map fun c => (w c.2.1, w c.2.2)), [w ptr]) else none
  | .hash en ins outs => if w en = BitVec.allOnes 64 then some (.hash (ins.map w) outs.length, outs.map w) else none
  | .mul .. => none
  | .field .. => none
  | .hashAl ins outs => some (.hash (ins.map w) outs.length, outs.map w)
  | .look p => if w p.en = BitVec.allOnes 64 then
      (if p.keyed then
        some (.look (w p.region) ((p.vals.map w).getD 0 0#64) ((p.vals.map w).getD 1 0#64) ((p.vals.map w).drop 6),
          ((p.vals.map w).drop 2).take 4)
      else some (.peek (w p.region), p.vals.map w))
      else none
  | .tread p => if w p.en = BitVec.allOnes 64 then some (.table p.tbl (w p.key), p.vals.map w) else none
  | .block c ins outs => some (.block c (ins.map w), outs.map w)

/-! ## 2. Value facts of the compiler's helpers -/

variable {cost : Nat}

theorem maskOf_and (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> decide

theorem maskOf_eq_allOnes (b : Bool) : maskOf b = BitVec.allOnes 64 ↔ b = true := by
  cases b <;> decide

theorem maskOf_eq_zero (b : Bool) : maskOf b = 0#64 ↔ b = false := by
  cases b <;> decide

theorem mask_eq_maskOf {v : BitVec 64} (h : IsMaskV v) : v = maskOf (v.getLsbD 0) := by
  rcases h with rfl | rfl <;> decide

theorem sar63_sll63 (v : BitVec 64) : (v <<< 63).sshiftRight 63 = maskOf (v.getLsbD 0) := by
  rw [sar63_eq_mask]
  have : (v <<< 63).getLsbD 63 = v.getLsbD 0 := by simp
  rw [this]; rfl

theorem getD_map_eval (l : List WordLin) (w : Nat → BitVec 64) :
    ∀ i, (l.map (fun x => x.eval w)).getD i 0#64 = (l.getD i WordLin.zero).eval w := by
  induction l with
  | nil => intro i; simp
  | cons a l ih =>
    intro i
    cases i with
    | zero => rfl
    | succ n => exact ih n

/-- Helpers keep the values and multiplication rows. -/
def Keep (s s' : RSt) : Prop := s'.env = s.env ∧ s'.muls = s.muls

theorem Keep.trans {a b c : RSt} (h1 : Keep a b) (h2 : Keep b c) : Keep a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem materialize_keep (l : WordLin) (st : RSt) : Keep st (materialize l st).2 := by
  unfold materialize
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem asMask_keep (c : WordLin) (st : RSt) : Keep st (asMask c st).2 := by
  unfold asMask
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact materialize_keep c st

theorem asId_keep (l : WordLin) (st : RSt) : Keep st (asId l st).2 := by
  unfold asId
  split
  · exact ⟨rfl, rfl⟩
  · exact materialize_keep l st

theorem enable_keep (c : WordLin) (st : RSt) : Keep st (enable c st).2 := by
  have h1 := asMask_keep c st
  unfold enable
  generalize asMask c st = r1 at h1 ⊢
  obtain ⟨m, s1⟩ := r1
  simp only at h1 ⊢
  split
  · exact h1.trans (materialize_keep _ _)
  · split
    · exact h1
    · exact h1

theorem matList_keep : ∀ (ls : List WordLin) (st : RSt), Keep st (matList ls st).2
  | [], _ => ⟨rfl, rfl⟩
  | l :: ls, st => (materialize_keep l st).trans (matList_keep ls _)

theorem matList_val : ∀ (ls : List WordLin) (st : RSt), Inv cost st → ∀ w,
    RowsSat (matList ls st).2.rows w → (matList ls st).1.map w = ls.map (fun l => l.eval w)
  | [], _, _, _, _ => rfl
  | l :: ls, st, h, w, hr => by
    obtain ⟨h1, _, h3⟩ := materialize_spec l st h
    have hg := (matList_spec ls _ h1).2
    show w (materialize l st).1 :: (matList ls (materialize l st).2).1.map w = l.eval w :: ls.map _
    rw [h3 w (RowsSat.mono hg hr), matList_val ls _ h1 w hr]

theorem asId_val (l : WordLin) (st : RSt) (hinv : Inv cost st) (w : Nat → BitVec 64)
    (hr : RowsSat (asId l st).2.rows w) : (asId l st).1.eval w = l.eval w := by
  by_cases h : l.allIdB = true
  · simp only [asId, h, ↓reduceIte]
  · simp only [asId, h, ↓reduceIte, Bool.false_eq_true] at hr ⊢
    rw [WordLin.eval_word]
    exact (materialize_spec l st hinv).2.2 w hr

theorem asMask_val (c : WordLin) (st : RSt) (hinv : Inv cost st) (w : Nat → BitVec 64)
    (hr : RowsSat (asMask c st).2.rows w) : (asMask c st).1.eval w = maskOf ((c.eval w).getLsbD 0) := by
  by_cases hm : c.isMask = true
  · simp only [asMask, hm, ↓reduceIte]
    exact mask_eq_maskOf (isMask_eval hm w)
  · by_cases ht : c.terms = []
    · simp only [asMask, hm, ht, ↓reduceIte, Bool.false_eq_true]
      have : c.eval w = c.constWord := by
        obtain ⟨k, ts⟩ := c
        simp only at ht; subst ht; rfl
      rw [this, WordLin.eval_const]; rfl
    · simp only [asMask, hm, ht, ↓reduceIte, Bool.false_eq_true] at hr ⊢
      have hmat := (materialize_spec c st hinv).2.2 w (fun r h => hr r (List.mem_cons_of_mem _ h))
      have hrow := (WordAndRow.sat_eqLin_iff _ _ w).mp (hr _ List.mem_cons_self)
      simp only [WordLin.eval_word, WordLin.eval_shift] at hrow
      rw [WordLin.eval_shift, eval_sar63, hrow, eval_sll63, hmat, sar63_sll63]

/-- In an enabled lane the `ok` mask is set exactly when the status is `0`. -/
theorem ok_val {st : RSt} (hinv : Inv cost st) {w : Nat → BitVec 64} (hr : RowsSat st.rows w)
    (hen : w wEn = BitVec.allOnes 64) : st.ok.eval w = maskOf (decide (st.status.eval w = 0#64)) := by
  have hm := isMask_eval hinv.1 w
  have h4 := (hinv.2.2 w hr).2.2.2.1
  by_cases hs : st.status.eval w = 0#64
  · simp only [hs, decide_true]; exact h4.mpr ⟨hen, hs⟩
  · simp only [hs, decide_false]
    rcases hm with h | h
    · exact h
    · exact absurd (h4.mp h).2 hs

theorem enable_val (c : WordLin) (st : RSt) (hinv : Inv cost st) (w : Nat → BitVec 64)
    (hr : RowsSat (enable c st).2.rows w) :
    w (enable c st).1.1 = (enable c st).1.2.eval w ∧
    (enable c st).1.2.eval w = st.ok.eval w &&& maskOf ((c.eval w).getLsbD 0) := by
  obtain ⟨_, _, hf⟩ := enable_spec c st hinv
  refine ⟨(hf.2 w hr).1, ?_⟩
  have hmv := asMask_val c st hinv w
  obtain ⟨hi1, hg1, hm1⟩ := asMask_spec c st hinv
  unfold enable at hr ⊢
  generalize asMask c st = r1 at hi1 hg1 hm1 hmv hr ⊢
  obtain ⟨m, s1⟩ := r1
  simp only at hi1 hg1 hm1 hmv hr ⊢
  have hok : s1.ok = st.ok := hg1.ok
  by_cases hc : m = WordLin.const (BitVec.allOnes 64)
  · rw [ite_eq_left hc] at hr ⊢
    have hr1 : RowsSat s1.rows w := RowsSat.mono (materialize_spec s1.ok s1 hi1).2.1 hr
    have h := hmv hr1
    rw [hc, WordLin.eval_const] at h
    rw [hok, ← h, BitVec.and_allOnes]
  · rw [ite_eq_right hc] at hr ⊢
    cases he : List.find? (fun e => e.fst == s1.ok && e.snd.fst == m) s1.ens with
    | some e =>
      simp only [he] at hr ⊢
      have hmem := List.mem_of_find?_eq_some he
      have hp := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨_, _, a3, _, _, _⟩ := hi1.2.2 w hr
      have he3 := a3 e hmem
      have hmo : IsMaskV (e.1.eval w) := isMask_eval (hi1.2.1 e hmem).1 w
      have hmm : IsMaskV (e.2.1.eval w) := isMask_eval (hi1.2.1 e hmem).2 w
      have hmask : IsMaskV (w e.2.2) := he3 ▸ isMaskV_and hmo hmm
      simp only [WordLin.eval_shift, eval_sar63, sar63_of_mask hmask]
      rw [he3, hp.1, hp.2, hok, hmv hr]
    | none =>
      simp only [he] at hr ⊢
      have hrow : w s1.next = s1.ok.eval w &&& m.eval w := by
        have := (WordAndRow.sat_iff _ w).mp (hr _ List.mem_cons_self)
        simpa using this.symm
      have hr1 : RowsSat s1.rows w := fun r h => hr r (List.mem_cons_of_mem _ h)
      have hmask : IsMaskV (w s1.next) := hrow ▸ isMaskV_and (isMask_eval hi1.1 w) (isMask_eval hm1 w)
      simp only [WordLin.eval_shift, eval_sar63, sar63_of_mask hmask]
      rw [hrow, hok, hmv hr1]

/-! ## 3. The simulation relation and one step -/

/-- The compiler's state `st` at assignment `w` and the evaluator's state `es` agree: the values,
status and running fuel evaluate to the evaluator's, and the log is the enabled ports so far. -/
structure Rel (w : Nat → BitVec 64) (st : RSt) (es : ESt) : Prop where
  vals : st.env.map (fun l => l.eval w) = es.vals
  status : st.status.eval w = es.status
  fuel : st.fuel.eval w = es.fuel
  log : es.log = st.effects.reverse.filterMap (portQR w)

theorem Rel.val {w : Nat → BitVec 64} {st : RSt} {es : ESt} (h : Rel w st es) (i : Nat) :
    (val st i).eval w = es.v i := by
  unfold SemReg.val ESt.v; rw [← h.vals, getD_map_eval]

def MulsSat (ms : List IntMul64Row) (w : Nat → BitVec 64) : Prop := ∀ m ∈ ms, m.Sat w

/-- `s'` keeps `st`'s rows and multiplication rows. -/
def Mono (st s' : RSt) : Prop := (∀ r ∈ st.rows, r ∈ s'.rows) ∧ (∀ m ∈ st.muls, m ∈ s'.muls)

theorem Mono.trans {a b c : RSt} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  ⟨fun r h => h2.1 r (h1.1 r h), fun m h => h2.2 m (h1.2 m h)⟩

/-- One step simulated: it adds the effects `E`, and from every evaluator state related to `st`
whose next replies are those of `E`'s enabled ports, `f` reads exactly those and reaches a state
related to `s'`. -/
def StepSim (w : Nat → BitVec 64) (st s' : RSt) (f : ESt → ESt) : Prop :=
  ∃ E : List Effect, s'.effects = E ++ st.effects ∧ ∀ (es : ESt) (T : List Reply), Rel w st es →
    es.rs = (E.reverse.filterMap (portQR w)).map Prod.snd ++ T → Rel w s' (f es) ∧ (f es).rs = T

theorem StepSim.congr {w : Nat → BitVec 64} {st s' : RSt} {f g : ESt → ESt} (h : StepSim w st s' f)
    (hfg : ∀ es, Rel w st es → f es = g es) : StepSim w st s' g := by
  obtain ⟨E, he, h⟩ := h
  exact ⟨E, he, fun es T hrel hrs => hfg es hrel ▸ h es T hrel hrs⟩

theorem rel_mk {w : Nat → BitVec 64} {st s' : RSt} {es es' : ESt} (hrel : Rel w st es) (E : List Effect)
    (he : s'.effects = E ++ st.effects) (ys : List (BitVec 64))
    (henv : s'.env.map (fun l => l.eval w) = st.env.map (fun l => l.eval w) ++ ys)
    (hvals : es'.vals = es.vals ++ ys) (hst : s'.status.eval w = es'.status) (hfu : s'.fuel.eval w = es'.fuel)
    (hlog : es'.log = es.log ++ E.reverse.filterMap (portQR w)) : Rel w s' es' := by
  refine ⟨?_, hst, hfu, ?_⟩
  · rw [henv, hrel.vals, hvals]
  · rw [hlog, hrel.log, he, List.reverse_append, List.filterMap_append]

/-- The evaluator's condition for an effect under `c`, read off the compiler's state. -/
def runsW (w : Nat → BitVec 64) (st : RSt) (c : WordLin) : Bool :=
  decide (st.status.eval w = 0#64) && (c.eval w).getLsbD 0

theorem runs_eq {w : Nat → BitVec 64} {st : RSt} {es : ESt} (hrel : Rel w st es) (c : Nat) :
    es.runs (es.v c) = runsW w st (val st c) := by
  unfold ESt.runs runsW; rw [hrel.status, hrel.val]

/-- An effect's enable is the mask of the evaluator's condition. -/
theorem en_runs (c : WordLin) (st : RSt) (hinv : Inv cost st) (w : Nat → BitVec 64)
    (hen : w wEn = BitVec.allOnes 64) (hr : RowsSat (enable c st).2.rows w) :
    w (enable c st).1.1 = maskOf (runsW w st c) ∧ (enable c st).1.2.eval w = maskOf (runsW w st c) := by
  obtain ⟨h1, h2⟩ := enable_val c st hinv w hr
  have hr0 : RowsSat st.rows w := RowsSat.mono (enable_spec c st hinv).2.1 hr
  rw [ok_val hinv hr0 hen, maskOf_and] at h2
  exact ⟨h1.trans h2, h2⟩

theorem runs_status {w : Nat → BitVec 64} {st : RSt} {c : WordLin} (h : runsW w st c = true) :
    st.status.eval w = 0#64 := by
  unfold runsW at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- A step that only pushes a value `x`. -/
theorem sim_push_core (w : Nat → BitVec 64) (st s : RSt) (hk : Keep st s) (hrows : ∀ r ∈ st.rows, r ∈ s.rows)
    (hst : s.status = st.status) (hfu : s.fuel = st.fuel) (he : s.effects = st.effects)
    (l : WordLin) (x : BitVec 64) (hx : RowsSat s.rows w → l.eval w = x) :
    Mono st (pushVal l s) ∧ (RowsSat (pushVal l s).rows w → StepSim w st (pushVal l s) (fun es => es.push x)) := by
  refine ⟨⟨hrows, fun m h => by show m ∈ s.muls; rw [hk.2]; exact h⟩, fun hr => ?_⟩
  refine ⟨[], by simp [pushVal, he], fun es T hrel hrs => ⟨?_, ?_⟩⟩
  · refine rel_mk hrel [] (by simp [pushVal, he]) [x] ?_ rfl (by simp [pushVal, ESt.push, ESt.pushAll, hst, hrel.status])
      (by simp [pushVal, ESt.push, ESt.pushAll, hfu, hrel.fuel]) (by simp [ESt.push, ESt.pushAll])
    simp [pushVal, hk.1, hx hr]
  · simpa [ESt.push, ESt.pushAll] using hrs

theorem or_of_not {x a b : BitVec 64} (h : ~~~a &&& ~~~b = ~~~x) : x = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, hi, decide_true, Bool.true_and] at this ⊢
  revert this
  cases x.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> decide

theorem mux_maskOf (b : Bool) (t f : BitVec 64) : (maskOf b &&& (t ^^^ f)) ^^^ f = if b then t else f := by
  cases b
  · simp [maskOf]
  · simp only [maskOf, ↓reduceIte, BitVec.allOnes_and]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases t.getLsbD i <;> cases f.getLsbD i <;> rfl

theorem mul_words {a b lo hi : BitVec 64} (h : a.toNat * b.toNat = lo.toNat + 2 ^ 64 * hi.toNat) :
    lo = BitVec.ofNat 64 (a.toNat * b.toNat) ∧ hi = BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  have hl := lo.isLt
  have hh := hi.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h]; omega

theorem sim_and (w : Nat → BitVec 64) (a b : WordLin) (st : RSt) :
    Mono st (opAnd a b st) ∧ (RowsSat (opAnd a b st).rows w →
      StepSim w st (opAnd a b st) (fun es => es.push (a.eval w &&& b.eval w))) := by
  unfold opAnd
  exact sim_push_core w st _ (by exact ⟨rfl, rfl⟩) (by exact fun _ h => List.mem_append_right _ h)
    (by exact rfl) (by exact rfl) (by exact rfl) _ _ fun hr => by
    have := (WordAndRow.sat_iff _ w).mp (hr _ List.mem_cons_self)
    simpa using this.symm

theorem sim_or (w : Nat → BitVec 64) (a b : WordLin) (st : RSt) :
    Mono st (opOr a b st) ∧ (RowsSat (opOr a b st).rows w →
      StepSim w st (opOr a b st) (fun es => es.push (a.eval w ||| b.eval w))) := by
  unfold opOr
  exact sim_push_core w st _ (by exact ⟨rfl, rfl⟩) (by exact fun _ h => List.mem_append_right _ h)
    (by exact rfl) (by exact rfl) (by exact rfl) _ _ fun hr => by
    have := (WordAndRow.sat_iff _ w).mp (hr _ List.mem_cons_self)
    simp only [WordLin.eval_notC, WordLin.eval_word] at this
    simpa using or_of_not this

theorem sim_shift (w : Nat → BitVec 64) (a : WordLin) (op : ShiftOp) (st : RSt) (hinv : Inv cost st) :
    Mono st (opShift a op st) ∧ (RowsSat (opShift a op st).rows w →
      StepSim w st (opShift a op st) (fun es => es.push (op.eval (a.eval w)))) := by
  unfold opShift
  split
  · rename_i i hb
    exact sim_push_core w st st ⟨rfl, rfl⟩ (fun _ h => h) rfl rfl rfl _ _ fun _ => by
      rw [WordLin.eval_shift, bareWord?_eval hb w]
  · obtain ⟨_, hg, hv⟩ := materialize_spec a st hinv
    exact sim_push_core w st _ (materialize_keep a st) hg.rows hg.status hg.fuel hg.effects _ _ fun hr => by
      rw [WordLin.eval_shift, hv w hr]

theorem sim_add (w : Nat → BitVec 64) (sub : Bool) (a b : WordLin) (st : RSt) (hinv : Inv cost st) :
    Mono st (opAdd sub a b st) ∧ (RowsSat (opAdd sub a b st).rows w →
      StepSim w st (opAdd sub a b st) (fun es => es.push (if sub then a.eval w - b.eval w else a.eval w + b.eval w))) := by
  obtain ⟨h1, g1, i1⟩ := asId_spec a st hinv
  obtain ⟨_, g2, i2⟩ := asId_spec b _ h1
  have hk := (asId_keep a st).trans (asId_keep b _)
  have g := g1.trans g2
  unfold opAdd
  refine sim_push_core w st _ (by exact hk) (by exact fun r h => List.mem_append_right _ (g.rows r h))
    (by exact g.status) (by exact g.fuel) (by exact g.effects) _ _ fun hr => ?_
  have hs : RowsSat (asId b (asId a st).2).2.rows w := fun r h => hr r (List.mem_append_right _ h)
  have va := asId_val a st hinv w (RowsSat.mono g2 hs)
  have vb := asId_val b _ h1 w hs
  have hrow := hr _ List.mem_cons_self
  cases sub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrow ⊢
    rw [WordLin.eval_word, add64Row_false_sound i1 i2 _ w hrow, va, vb]
  · simp only [↓reduceIte] at hrow ⊢
    rw [WordLin.eval_word, sub64Row_sound i1 i2 _ w hrow, va, vb]

theorem sim_ltu (w : Nat → BitVec 64) (a b : WordLin) (st : RSt) :
    Mono st (opLtu a b st) ∧ (RowsSat (opLtu a b st).rows w →
      StepSim w st (opLtu a b st) (fun es => es.push (maskOf (decide ((a.eval w).toNat < (b.eval w).toNat))))) := by
  unfold opLtu
  exact sim_push_core w st _ (by exact ⟨rfl, rfl⟩) (by exact fun _ h => List.mem_append_right _ h)
    (by exact rfl) (by exact rfl) (by exact rfl) _ _ fun hr => by
    have hB := borrowRow_sat (hr _ List.mem_cons_self)
    rw [WordLin.eval_shift, eval_sar63, borrow_mask hB]
    by_cases h : (a.eval w).toNat < (b.eval w).toNat <;> simp [h, maskOf]

theorem sim_zero (w : Nat → BitVec 64) (neg : Bool) (a : WordLin) (st : RSt) :
    Mono st (opZero neg a st) ∧ (RowsSat (opZero neg a st).rows w →
      StepSim w st (opZero neg a st)
        (fun es => es.push (if neg then maskOf (decide (a.eval w = 0#64)) else maskOf (decide (a.eval w ≠ 0#64))))) := by
  unfold opZero
  exact sim_push_core w st _ (by exact ⟨rfl, rfl⟩) (by exact fun _ h => List.mem_append_right _ h)
    (by exact rfl) (by exact rfl) (by exact rfl) _ _ fun hr => by
    have hB := borrowRow_sat (hr _ List.mem_cons_self)
    simp only [WordLin.eval_zero] at hB
    have hm := nz_mask hB
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, WordLin.eval_shift, eval_sar63, hm]
      by_cases h : a.eval w = 0#64 <;> simp [h, maskOf]
    · simp only [↓reduceIte, WordLin.eval_notC, WordLin.eval_shift, eval_sar63, hm]
      by_cases h : a.eval w = 0#64 <;> simp [h, maskOf]

theorem sim_bit0 (w : Nat → BitVec 64) (a : WordLin) (st : RSt) (hinv : Inv cost st) :
    Mono st (opBit0 a st) ∧ (RowsSat (opBit0 a st).rows w →
      StepSim w st (opBit0 a st) (fun es => es.push (maskOf ((a.eval w).getLsbD 0)))) := by
  obtain ⟨_, g, _⟩ := asMask_spec a st hinv
  unfold opBit0
  exact sim_push_core w st _ (asMask_keep a st) g.rows g.status g.fuel g.effects _ _ fun hr =>
    asMask_val a st hinv w hr

theorem sim_mux (w : Nat → BitVec 64) (m t f : WordLin) (st : RSt) (hinv : Inv cost st) :
    Mono st (opMux m t f st) ∧ (RowsSat (opMux m t f st).rows w →
      StepSim w st (opMux m t f st) (fun es => es.push (if (m.eval w).getLsbD 0 then t.eval w else f.eval w))) := by
  obtain ⟨_, g, _⟩ := asMask_spec m st hinv
  unfold opMux
  refine sim_push_core w st _ (by exact asMask_keep m st) (by exact fun r h => List.mem_append_right _ (g.rows r h))
    (by exact g.status) (by exact g.fuel) (by exact g.effects) _ _ fun hr => ?_
  have hs : RowsSat (asMask m st).2.rows w := fun r h => hr r (List.mem_append_right _ h)
  have hrow := (muxRow_sat_iff _ _ _ _ w).mp (hr _ List.mem_cons_self)
  rw [WordLin.eval_word, hrow, asMask_val m st hinv w hs, mux_maskOf]

theorem sim_mul (w : Nat → BitVec 64) (a b : WordLin) (st : RSt) (hinv : Inv cost st) :
    Mono st (opMul a b st) ∧ (RowsSat (opMul a b st).rows w → MulsSat (opMul a b st).muls w →
      StepSim w st (opMul a b st) (fun es => es.pushAll [BitVec.ofNat 64 ((a.eval w).toNat * (b.eval w).toNat),
        BitVec.ofNat 64 ((a.eval w).toNat * (b.eval w).toNat / 2 ^ 64)])) := by
  obtain ⟨h1, g1, v1⟩ := materialize_spec a st hinv
  obtain ⟨_, g2, v2⟩ := materialize_spec b _ h1
  have hk := (materialize_keep a st).trans (materialize_keep b _)
  have g := g1.trans g2
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => ?_⟩, fun hr hmu => ?_⟩
  · show m ∈ _ :: _; rw [hk.2]; exact List.mem_cons_of_mem _ h
  have hs : RowsSat (materialize b (materialize a st).2).2.rows w := fun r h => hr r (List.mem_append_right _ h)
  have hm := hmu _ List.mem_cons_self
  simp only [IntMul64Row.Sat, WordLin.eval_word] at hm
  rw [v1 w (RowsSat.mono g2 hs), v2 w hs] at hm
  obtain ⟨hlo, hhi⟩ := mul_words hm
  have he : (opMul a b st).effects = [Effect.mul (materialize a st).1 (materialize b (materialize a st).2).1
      (materialize b (materialize a st).2).2.next ((materialize b (materialize a st).2).2.next + 1)] ++ st.effects := by
    simp [opMul, pushVal, g.effects]
  have hq : ∀ x y z u, portQR w (Effect.mul x y z u) = none := fun _ _ _ _ => rfl
  refine ⟨_, he, fun es T hrel hrs => ⟨?_, ?_⟩⟩
  · refine rel_mk hrel _ he _ ?_ rfl
      (by simp [opMul, pushVal, ESt.pushAll, g.status, hrel.status]) (by simp [opMul, pushVal, ESt.pushAll, g.fuel, hrel.fuel])
      (by simp [ESt.pushAll, hq])
    simp [opMul, pushVal, hk.1, hlo, hhi]
  · simpa [ESt.pushAll, hq] using hrs

theorem maskOf_false : maskOf false = 0#64 := rfl
theorem maskOf_true : maskOf true = BitVec.allOnes 64 := rfl

theorem sim_read (w : Nat → BitVec 64) (c p : WordLin) (st : RSt) (hinv : Inv cost st)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opRead c p st) ∧ (RowsSat (opRead c p st).rows w →
      StepSim w st (opRead c p st) (readOp (runsW w st c) (p.eval w))) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨_, g2, v2⟩ := materialize_spec p _ i1
  have hk := (enable_keep c st).trans (materialize_keep p (enable c st).2)
  have g := g1.trans g2
  have hev := en_runs c st hinv w hen
  unfold opRead
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize p s1 = r2 at *
  obtain ⟨pw, S⟩ := r2
  try dsimp only at *
  try dsimp only at g1 g2 v2 hk g hev ⊢
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono g2 hS)
  have hpw := v2 w hS
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p1 : (pinRow enL (S.next + 1) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have he : (pushVal (WordLin.word (S.next + 1)) (pushVal (WordLin.word S.next)
      { S with next := S.next + 2, rows := [pinRow enL S.next WordLin.zero, pinRow enL (S.next + 1) WordLin.zero] ++ S.rows,
               muls := S.muls, effects := [Effect.read en pw S.next (S.next + 1)] ++ S.effects })).effects =
      [Effect.read en pw S.next (S.next + 1)] ++ st.effects := by simp [pushVal, g.effects]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hn := pinRow_sat0 p0 henL
    have hn1 := pinRow_sat0 p1 henL
    have hq : portQR w (Effect.read en pw S.next (S.next + 1)) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel _ he [0#64, 0#64] ?_ (by simp [readOp, ESt.pushAll])
      (by simp [readOp, ESt.pushAll, pushVal, g.status, hrel.status])
      (by simp [readOp, ESt.pushAll, pushVal, g.fuel, hrel.fuel]) (by simp [readOp, ESt.pushAll, hq]), ?_⟩
    · simp [pushVal, hk.1, hn, hn1]
    · simp [readOp, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.read en pw S.next (S.next + 1)) =
        some (.read (p.eval w), [w S.next, w (S.next + 1)]) := by
      simp [portQR, hen1, maskOf_true, hpw]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = [w S.next, w (S.next + 1)] := by simp [ESt.reply, hrs]
    refine ⟨rel_mk hrel _ he [w S.next, w (S.next + 1)] ?_ (by simp [readOp, ESt.pushAll, ESt.ask, hrep])
      (by simp [readOp, ESt.pushAll, ESt.ask, pushVal, g.status, hrel.status])
      (by simp [readOp, ESt.pushAll, ESt.ask, pushVal, g.fuel, hrel.fuel])
      (by simp [readOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [pushVal, hk.1]
    · simp [readOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_alloc (w : Nat → BitVec 64) (c f g' : WordLin) (st : RSt) (hinv : Inv cost st)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opAlloc c f g' st) ∧ (RowsSat (opAlloc c f g' st).rows w →
      StepSim w st (opAlloc c f g' st) (allocOp (runsW w st c) [(f.eval w, g'.eval w)])) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨i2, g2, v2⟩ := materialize_spec f _ i1
  obtain ⟨_, g3, v3⟩ := materialize_spec g' _ i2
  have hk := ((enable_keep c st).trans (materialize_keep f (enable c st).2)).trans
    (materialize_keep g' (materialize f (enable c st).2).2)
  have g := (g1.trans g2).trans g3
  have hev := en_runs c st hinv w hen
  unfold opAlloc
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize f s1 = r2 at *
  obtain ⟨fw, s2⟩ := r2
  try dsimp only at *
  generalize materialize g' s2 = r3 at *
  obtain ⟨gw, S⟩ := r3
  try dsimp only at g1 g2 g3 v2 v3 hk g hev ⊢
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono (g2.trans g3) hS)
  have hfw := v2 w (RowsSat.mono g3 hS)
  have hgw := v3 w hS
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have he : (pushVal (WordLin.word S.next)
      { S with next := S.next + 1, rows := [pinRow enL S.next WordLin.zero] ++ S.rows, muls := S.muls,
               effects := [Effect.alloc en S.next [(S.next, fw, gw)]] ++ S.effects }).effects =
      [Effect.alloc en S.next [(S.next, fw, gw)]] ++ st.effects := by simp [pushVal, g.effects]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hn := pinRow_sat0 p0 henL
    have hq : portQR w (Effect.alloc en S.next [(S.next, fw, gw)]) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel _ he [0#64] ?_ (by simp [allocOp, ESt.push, ESt.pushAll])
      (by simp [allocOp, ESt.push, ESt.pushAll, pushVal, g.status, hrel.status])
      (by simp [allocOp, ESt.push, ESt.pushAll, pushVal, g.fuel, hrel.fuel]) (by simp [allocOp, ESt.push, ESt.pushAll, hq]), ?_⟩
    · simp [pushVal, hk.1, hn]
    · simp [allocOp, ESt.push, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.alloc en S.next [(S.next, fw, gw)]) =
        some (.alloc [(f.eval w, g'.eval w)], [w S.next]) := by
      simp [portQR, hen1, maskOf_true, hfw, hgw]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = [w S.next] := by simp [ESt.reply, hrs]
    refine ⟨rel_mk hrel _ he [w S.next] ?_ (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, hrep])
      (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, pushVal, g.status, hrel.status])
      (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, pushVal, g.fuel, hrel.fuel])
      (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [pushVal, hk.1]
    · simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, hrs]

theorem sim_trap (w : Nat → BitVec 64) (c : WordLin) (st : RSt) (hinv : Inv cost st)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opTrap c st) ∧ (RowsSat (opTrap c st).rows w →
      StepSim w st (opTrap c st) (trapOp (runsW w st c))) := by
  obtain ⟨_, g1, _⟩ := enable_spec c st hinv
  have hk := enable_keep c st
  have hev := en_runs c st hinv w hen
  unfold opTrap trapState
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, S⟩ := r1
  try dsimp only at *
  try dsimp only at g1 hk hev ⊢
  refine ⟨⟨fun r h => List.mem_append_right _ (g1.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨_, henL⟩ := hev hS
  have ht : w S.next = enL.eval w &&& 2#64 := by
    have := (WordAndRow.sat_iff _ w).mp (hr _ List.mem_cons_self)
    simpa using this.symm
  refine ⟨[], by simp [g1.effects], fun es T hrel hrs => ?_⟩
  simp only [List.reverse_nil, List.filterMap_nil, List.map_nil, List.nil_append] at hrs
  cases hb : runsW w st c with
  | false =>
    rw [hb] at henL
    rw [henL, maskOf_false, BitVec.zero_and] at ht
    refine ⟨rel_mk hrel [] (by simp [g1.effects]) [] (by simp [hk.1]) (by simp [trapOp])
      (by simp [trapOp, WordLin.eval_xorC, ht, g1.status, hrel.status]) (by simp [trapOp, g1.fuel, hrel.fuel])
      (by simp [trapOp]), by simp [trapOp, hrs]⟩
  | true =>
    rw [hb] at henL
    rw [henL, maskOf_true, BitVec.allOnes_and] at ht
    have h0 := runs_status hb
    refine ⟨rel_mk hrel [] (by simp [g1.effects]) [] (by simp [hk.1]) (by simp [trapOp])
      (by simp [trapOp, WordLin.eval_xorC, ht, g1.status, h0]) (by simp [trapOp, g1.fuel, hrel.fuel])
      (by simp [trapOp]), by simp [trapOp, hrs]⟩

theorem sim_hashRead (w : Nat → BitVec 64) (c p : WordLin) (st : RSt) (hinv : Inv cost st)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opHashRead c p st) ∧ (RowsSat (opHashRead c p st).rows w →
      StepSim w st (opHashRead c p st) (hashReadOp (runsW w st c) (p.eval w))) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨i2, g2, v2⟩ := materialize_spec p _ i1
  obtain ⟨_, g3, v3⟩ := materialize_spec ((WordLin.word (materialize p (enable c st).2).1).xorC
    (WordLin.const 1#64)) _ i2
  have hk := ((enable_keep c st).trans (materialize_keep p (enable c st).2)).trans
    (materialize_keep ((WordLin.word (materialize p (enable c st).2).1).xorC (WordLin.const 1#64))
      (materialize p (enable c st).2).2)
  have g := (g1.trans g2).trans g3
  have hev := en_runs c st hinv w hen
  unfold opHashRead
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize p s1 = r2 at *
  obtain ⟨pw, s2⟩ := r2
  try dsimp only at *
  generalize materialize ((WordLin.word pw).xorC (WordLin.const 1#64)) s2 = r3 at *
  obtain ⟨p1w, S⟩ := r3
  try dsimp only at *
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono (g2.trans g3) hS)
  have hpw := v2 w (RowsSat.mono g3 hS)
  have hp1w := v3 w hS
  simp only [WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_const, hpw] at hp1w
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p1 : (pinRow enL (S.next + 1) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p2 : (pinRow enL (S.next + 2) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p3 : (pinRow enL (S.next + 3) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have he : (pushVal (WordLin.word (S.next + 3)) <| pushVal (WordLin.word (S.next + 2)) <|
      pushVal (WordLin.word (S.next + 1)) <| pushVal (WordLin.word S.next)
      { S with next := S.next + 4,
               rows := [pinRow enL S.next WordLin.zero, pinRow enL (S.next + 1) WordLin.zero,
                        pinRow enL (S.next + 2) WordLin.zero, pinRow enL (S.next + 3) WordLin.zero] ++ S.rows,
               muls := S.muls,
               effects := [Effect.read en p1w (S.next + 2) (S.next + 3), Effect.read en pw S.next (S.next + 1)] ++
                 S.effects }).effects =
      [Effect.read en p1w (S.next + 2) (S.next + 3), Effect.read en pw S.next (S.next + 1)] ++ st.effects := by
    simp [pushVal, g.effects]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hq : ∀ a f s, portQR w (Effect.read en a f s) = none := by
      intro a f s; simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel _ he [0#64, 0#64, 0#64, 0#64] ?_ (by simp [hashReadOp, ESt.pushAll])
      (by simp [hashReadOp, ESt.pushAll, pushVal, g.status, hrel.status])
      (by simp [hashReadOp, ESt.pushAll, pushVal, g.fuel, hrel.fuel]) (by simp [hashReadOp, ESt.pushAll, hq]), ?_⟩
    · simp [pushVal, hk.1, pinRow_sat0 p0 henL, pinRow_sat0 p1 henL, pinRow_sat0 p2 henL, pinRow_sat0 p3 henL]
    · simp [hashReadOp, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq0 : portQR w (Effect.read en pw S.next (S.next + 1)) =
        some (.read (p.eval w), [w S.next, w (S.next + 1)]) := by simp [portQR, hen1, maskOf_true, hpw]
    have hq1 : portQR w (Effect.read en p1w (S.next + 2) (S.next + 3)) =
        some (.read (p.eval w ^^^ 1#64), [w (S.next + 2), w (S.next + 3)]) := by
      simp [portQR, hen1, maskOf_true, hp1w]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.filterMap_cons, hq0, hq1,
      List.filterMap_nil, List.map_cons, List.map_nil] at hrs
    have hrep : es.reply = [w S.next, w (S.next + 1)] := by simp [ESt.reply, hrs]
    have hrep1 : (es.ask (.read (p.eval w))).reply = [w (S.next + 2), w (S.next + 3)] := by
      simp [ESt.reply, ESt.ask, hrs]
    refine ⟨rel_mk hrel _ he [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)] ?_
      (by simp only [hashReadOp, ↓reduceIte, ESt.pushAll, hrep1]; simp [ESt.ask, hrep])
      (by simp [hashReadOp, ESt.pushAll, ESt.ask, pushVal, g.status, hrel.status])
      (by simp [hashReadOp, ESt.pushAll, ESt.ask, pushVal, g.fuel, hrel.fuel])
      (by simp [hashReadOp, ESt.pushAll, ESt.ask, ESt.reply, hq0, hq1, hrs]), ?_⟩
    · simp [pushVal, hk.1]
    · simp [hashReadOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_hashAlloc (w : Nat → BitVec 64) (c l0 l1 l2 l3 : WordLin) (st : RSt) (hinv : Inv cost st)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opHashAlloc c [l0, l1, l2, l3] st) ∧ (RowsSat (opHashAlloc c [l0, l1, l2, l3] st).rows w →
      StepSim w st (opHashAlloc c [l0, l1, l2, l3] st)
        (allocOp (runsW w st c) [(l0.eval w, l1.eval w), (l2.eval w, l3.eval w)])) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨_, g2⟩ := matList_spec [l0, l1, l2, l3] _ i1
  have hmv := matList_val [l0, l1, l2, l3] _ i1 w
  have hk := (enable_keep c st).trans (matList_keep [l0, l1, l2, l3] (enable c st).2)
  have g := g1.trans g2
  have hev := en_runs c st hinv w hen
  unfold opHashAlloc
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize matList [l0, l1, l2, l3] s1 = r2 at *
  obtain ⟨vw, S⟩ := r2
  try dsimp only at *
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono g2 hS)
  have hv := hmv hS
  have hlen : vw.length = 4 := by simpa using congrArg List.length hv
  rcases vw with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, t⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  obtain ⟨h0, h1, h2, h3⟩ := hv
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have he : (pushVal (WordLin.word S.next)
      { S with next := S.next + 2,
               rows := [pinRow enL S.next WordLin.zero,
                        WordAndRow.eqLin (WordLin.word (S.next + 1)) ((WordLin.word S.next).xorC (WordLin.const 1#64))] ++
                 S.rows,
               muls := S.muls,
               effects := [Effect.alloc en S.next [(S.next, a0, a1), (S.next + 1, a2, a3)]] ++ S.effects }).effects =
      [Effect.alloc en S.next [(S.next, a0, a1), (S.next + 1, a2, a3)]] ++ st.effects := by
    simp [pushVal, g.effects]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.alloc en S.next [(S.next, a0, a1), (S.next + 1, a2, a3)]) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel _ he [0#64] ?_ (by simp [allocOp, ESt.push, ESt.pushAll])
      (by simp [allocOp, ESt.push, ESt.pushAll, pushVal, g.status, hrel.status])
      (by simp [allocOp, ESt.push, ESt.pushAll, pushVal, g.fuel, hrel.fuel]) (by simp [allocOp, ESt.push, ESt.pushAll, hq]), ?_⟩
    · simp [pushVal, hk.1, pinRow_sat0 p0 henL]
    · simp [allocOp, ESt.push, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.alloc en S.next [(S.next, a0, a1), (S.next + 1, a2, a3)]) =
        some (.alloc [(l0.eval w, l1.eval w), (l2.eval w, l3.eval w)], [w S.next]) := by
      simp [portQR, hen1, maskOf_true, h0, h1, h2, h3]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = [w S.next] := by simp [ESt.reply, hrs]
    refine ⟨rel_mk hrel _ he [w S.next] ?_ (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, hrep])
      (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, pushVal, g.status, hrel.status])
      (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, pushVal, g.fuel, hrel.fuel])
      (by simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [pushVal, hk.1]
    · simp [allocOp, ESt.push, ESt.pushAll, ESt.ask, hrs]

theorem sim_hash (w : Nat → BitVec 64) (c : WordLin) (ins : List WordLin) (st : RSt) (hinv : Inv cost st)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opHash c ins st) ∧ (RowsSat (opHash c ins st).rows w →
      StepSim w st (opHash c ins st) (hashOp (runsW w st c) (ins.map fun l => l.eval w))) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨_, g2⟩ := matList_spec ins _ i1
  have hmv := matList_val ins _ i1 w
  have hk := (enable_keep c st).trans (matList_keep ins (enable c st).2)
  have g := g1.trans g2
  have hev := en_runs c st hinv w hen
  unfold opHash
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize matList ins s1 = r2 at *
  obtain ⟨iw, S⟩ := r2
  try dsimp only at *
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono g2 hS)
  have hv := hmv hS
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p1 : (pinRow enL (S.next + 1) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p2 : (pinRow enL (S.next + 2) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p3 : (pinRow enL (S.next + 3) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have he : (pushVal (WordLin.word (S.next + 3)) <| pushVal (WordLin.word (S.next + 2)) <|
      pushVal (WordLin.word (S.next + 1)) <| pushVal (WordLin.word S.next)
      { S with next := S.next + 4,
               rows := [pinRow enL S.next WordLin.zero, pinRow enL (S.next + 1) WordLin.zero,
                        pinRow enL (S.next + 2) WordLin.zero, pinRow enL (S.next + 3) WordLin.zero] ++ S.rows,
               muls := S.muls,
               effects := [Effect.hash en iw [S.next, S.next + 1, S.next + 2, S.next + 3]] ++ S.effects }).effects =
      [Effect.hash en iw [S.next, S.next + 1, S.next + 2, S.next + 3]] ++ st.effects := by
    simp [pushVal, g.effects]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.hash en iw [S.next, S.next + 1, S.next + 2, S.next + 3]) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel _ he [0#64, 0#64, 0#64, 0#64] ?_ (by simp [hashOp, ESt.pushAll])
      (by simp [hashOp, ESt.pushAll, pushVal, g.status, hrel.status])
      (by simp [hashOp, ESt.pushAll, pushVal, g.fuel, hrel.fuel]) (by simp [hashOp, ESt.pushAll, hq]), ?_⟩
    · simp [pushVal, hk.1, pinRow_sat0 p0 henL, pinRow_sat0 p1 henL, pinRow_sat0 p2 henL, pinRow_sat0 p3 henL]
    · simp [hashOp, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.hash en iw [S.next, S.next + 1, S.next + 2, S.next + 3]) =
        some (.hash (ins.map fun l => l.eval w) 4, [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)]) := by
      simp [portQR, hen1, maskOf_true, hv]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)] := by simp [ESt.reply, hrs]
    refine ⟨rel_mk hrel _ he [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)] ?_
      (by simp [hashOp, ESt.pushAll, ESt.ask, hrep])
      (by simp [hashOp, ESt.pushAll, ESt.ask, pushVal, g.status, hrel.status])
      (by simp [hashOp, ESt.pushAll, ESt.ask, pushVal, g.fuel, hrel.fuel])
      (by simp [hashOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [pushVal, hk.1]
    · simp [hashOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_call (w : Nat → BitVec 64) (c k a0 a1 : WordLin) (cs : List WordLin) (adj : Bool) (st : RSt)
    (hinv : Inv cost st) (hen : w wEn = BitVec.allOnes 64) (row0 : Option Nat := none) :
    Mono st (opCall c k a0 a1 cs adj st row0) ∧ (RowsSat (opCall c k a0 a1 cs adj st row0).rows w →
      StepSim w st (opCall c k a0 a1 cs adj st row0)
        (callOp (runsW w st c) (k.eval w) (a0.eval w) (a1.eval w) (cs.map fun l => l.eval w))) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨i2, g2, v2⟩ := materialize_spec k _ i1
  obtain ⟨i3, g3, v3⟩ := materialize_spec a0 _ i2
  obtain ⟨i4, g4, v4⟩ := materialize_spec a1 _ i3
  obtain ⟨ic, gc⟩ := matList_spec cs _ i4
  have vc := matList_val cs _ i4 w
  obtain ⟨_, g5, v5⟩ := materialize_spec
    (matList cs (materialize a1 (materialize a0 (materialize k (enable c st).2).2).2).2).2.fuel _ ic
  have hk := (((((enable_keep c st).trans (materialize_keep k _)).trans (materialize_keep a0 _)).trans
    (materialize_keep a1 _)).trans (matList_keep cs _)).trans
    (materialize_keep (matList cs (materialize a1 (materialize a0 (materialize k (enable c st).2).2).2).2).2.fuel _)
  have g := ((((g1.trans g2).trans g3).trans g4).trans gc).trans g5
  have gf4 := ((((g1.trans g2).trans g3).trans g4).trans gc).fuel
  have hev := en_runs c st hinv w hen
  unfold opCall callState
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize k s1 = r2 at *
  obtain ⟨kw, s2⟩ := r2
  try dsimp only at *
  generalize materialize a0 s2 = r3 at *
  obtain ⟨a0w, s3⟩ := r3
  try dsimp only at *
  generalize materialize a1 s3 = r4 at *
  obtain ⟨a1w, s4⟩ := r4
  try dsimp only at *
  generalize matList cs s4 = rc at *
  obtain ⟨cw, sc⟩ := rc
  try dsimp only at *
  generalize materialize sc.fuel sc = r5 at *
  obtain ⟨fw, S⟩ := r5
  try dsimp only at *
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  have h5c : RowsSat sc.rows w := RowsSat.mono g5 hS
  have h5 : RowsSat s4.rows w := RowsSat.mono gc h5c
  have h4 : RowsSat s3.rows w := RowsSat.mono g4 h5
  have h3 : RowsSat s2.rows w := RowsSat.mono g3 h4
  have h2 : RowsSat s1.rows w := RowsSat.mono g2 h3
  obtain ⟨hen1, henL⟩ := hev h2
  have hkw := v2 w h3
  have ha0 := v3 w h4
  have ha1 := v4 w h5
  have hcw := vc h5c
  have hfw : w fw = st.fuel.eval w := by rw [v5 w hS, gf4]
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have p1 : (pinRow enL (S.next + 1) (WordLin.word fw)).Sat w := hr _ (by simp [pushVal])
  have p2 : (pinRow enL (S.next + 2) WordLin.zero).Sat w := hr _ (by simp [pushVal])
  have he : (pushVal (WordLin.word S.next)
      { S with next := S.next + 6,
               rows := [pinRow enL S.next WordLin.zero, pinRow enL (S.next + 1) (WordLin.word fw),
                        pinRow enL (S.next + 2) WordLin.zero,
                        borrowRow (WordLin.word fw) (WordLin.word (S.next + 1)) (S.next + 3),
                        WordAndRow.eqLin (WordLin.shift (S.next + 3) (.srl 63)) WordLin.zero,
                        borrowRow WordLin.zero (WordLin.word (S.next + 2)) (S.next + 4),
                        WordAndRow.eqLin (WordLin.word (S.next + 5))
                          (S.ok.xorC (WordLin.shift (S.next + 4) (.sar 63)))] ++ S.rows,
               mat := (WordLin.shift (S.next + 5) (.sar 63), S.next + 5) :: S.mat,
               effects := [Effect.call ⟨en, kw, a0w, a1w, fw, S.next, S.next + 1, S.next + 2, cw, adj, row0⟩] ++ S.effects,
               ok := WordLin.shift (S.next + 5) (.sar 63),
               status := S.status.xorC (WordLin.word (S.next + 2)),
               fuel := WordLin.word (S.next + 1) }).effects =
      [Effect.call ⟨en, kw, a0w, a1w, fw, S.next, S.next + 1, S.next + 2, cw, adj, row0⟩] ++ st.effects := by
    simp [pushVal, g.effects]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hr0 := pinRow_sat0 p0 henL
    have hr1 := pinRow_sat p1 henL
    have hr2 := pinRow_sat0 p2 henL
    simp only [WordLin.eval_word] at hr1
    have hq : portQR w (Effect.call ⟨en, kw, a0w, a1w, fw, S.next, S.next + 1, S.next + 2, cw, adj, row0⟩) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel _ he [0#64] ?_ (by simp [callOp, ESt.push, ESt.pushAll])
      (by simp [callOp, ESt.push, ESt.pushAll, pushVal, WordLin.eval_xorC, hr2, g.status, hrel.status])
      (by simp [callOp, ESt.push, ESt.pushAll, pushVal, hr1, hfw, hrel.fuel])
      (by simp [callOp, ESt.push, ESt.pushAll, hq]), ?_⟩
    · simp [pushVal, hk.1, hr0]
    · simp [callOp, ESt.push, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have h0 := runs_status hb
    have hq : portQR w (Effect.call ⟨en, kw, a0w, a1w, fw, S.next, S.next + 1, S.next + 2, cw, adj, row0⟩) =
        some (.call (k.eval w) (a0.eval w) (a1.eval w) es.fuel (cs.map fun l => l.eval w),
          [w S.next, w (S.next + 1), w (S.next + 2)]) := by
      simp [portQR, hen1, maskOf_true, hkw, ha0, ha1, hfw, hrel.fuel, hcw]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = [w S.next, w (S.next + 1), w (S.next + 2)] := by simp [ESt.reply, hrs]
    refine ⟨rel_mk hrel _ he [w S.next] ?_ (by simp [callOp, ESt.push, ESt.pushAll, ESt.ask, hrep])
      (by simp [callOp, ESt.push, ESt.pushAll, ESt.ask, pushVal, WordLin.eval_xorC, g.status, h0, hrep])
      (by simp [callOp, ESt.push, ESt.pushAll, ESt.ask, pushVal, hrep])
      (by simp [callOp, ESt.push, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [pushVal, hk.1]
    · simp [callOp, ESt.push, ESt.pushAll, ESt.ask, hrs]

theorem range_map_getD (f : Nat → BitVec 64) (n : Nat) :
    (List.range n).map (fun i => ((List.range n).map f).getD i 0#64) = (List.range n).map f := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

theorem sim_hashAl (w : Nat → BitVec 64) (ins : List WordLin) (nout : Nat) (st : RSt) (hinv : Inv cost st) :
    Mono st (opHashAl ins nout st) ∧ (RowsSat (opHashAl ins nout st).rows w →
      StepSim w st (opHashAl ins nout st) (hashAlOp (ins.map fun l => l.eval w) nout)) := by
  obtain ⟨_, g1⟩ := matList_spec ins _ hinv
  have hmv := matList_val ins _ hinv w
  have hk := matList_keep ins st
  have hrows : (opHashAl ins nout st).rows = (matList ins st).2.rows := rfl
  have hmuls : (opHashAl ins nout st).muls = (matList ins st).2.muls := rfl
  have he : (opHashAl ins nout st).effects =
      [Effect.hashAl (matList ins st).1 ((List.range nout).map fun i => (matList ins st).2.next + i)] ++ st.effects := by
    simp [opHashAl, g1.effects]
  have henv : (opHashAl ins nout st).env.map (fun l => l.eval w) = st.env.map (fun l => l.eval w) ++
      ((List.range nout).map fun i => (matList ins st).2.next + i).map w := by
    simp [opHashAl, hk.1, Function.comp_def]
  have hst : (opHashAl ins nout st).status = st.status := by simp [opHashAl, g1.status]
  have hfu : (opHashAl ins nout st).fuel = st.fuel := by simp [opHashAl, g1.fuel]
  refine ⟨⟨fun r h => by rw [hrows]; exact g1.rows r h, fun m h => by rw [hmuls, hk.2]; exact h⟩, fun hr => ?_⟩
  have hv := hmv (by rw [← hrows]; exact hr)
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  have hq : portQR w (Effect.hashAl (matList ins st).1 ((List.range nout).map fun i => (matList ins st).2.next + i)) =
      some (.hash (ins.map fun l => l.eval w) nout, ((List.range nout).map fun i => (matList ins st).2.next + i).map w) := by
    simp [portQR, hv]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
    List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
  have hrep : es.reply = ((List.range nout).map fun i => (matList ins st).2.next + i).map w := by
    simp [ESt.reply, hrs]
  have hvals : (List.range nout).map (fun i => es.reply.getD i 0#64) =
      ((List.range nout).map fun i => (matList ins st).2.next + i).map w := by
    rw [hrep, List.map_map]
    exact range_map_getD (fun i => w ((matList ins st).2.next + i)) nout
  refine ⟨rel_mk hrel _ he _ henv (by simp only [hashAlOp, ESt.pushAll, ESt.ask, hvals])
    (by simp [hashAlOp, ESt.pushAll, ESt.ask, hst, hrel.status])
    (by simp [hashAlOp, ESt.pushAll, ESt.ask, hfu, hrel.fuel])
    (by simp [hashAlOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
  simp [hashAlOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_block (w : Nat → BitVec 64) (c : HostedCircuit) (ins : List WordLin) (st : RSt) (hinv : Inv cost st) :
    Mono st (opBlock c ins st) ∧ (RowsSat (opBlock c ins st).rows w →
      StepSim w st (opBlock c ins st)
        (blockOp c.val ((List.range c.val.inputWords).map fun i => (ins.getD i WordLin.zero).eval w))) := by
  obtain ⟨_, g1⟩ := matList_spec ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) _ hinv
  have hmv := matList_val ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) _ hinv w
  have hk := matList_keep ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) st
  generalize hM : matList ((List.range c.val.inputWords).map fun i => ins.getD i WordLin.zero) st = M at g1 hmv hk
  have hop : opBlock c ins st =
      { M.2 with
        next := M.2.next + (c.val.numWords - c.val.inputWords),
        rows := (c.val.andRows.map (WordAndRow.rename (blockWord c.val M.1 M.2.next))).reverse ++ M.2.rows,
        env := M.2.env ++ ((List.range c.val.outputWords).map fun j =>
          blockWord c.val M.1 M.2.next (c.val.outputOffset + j)).map WordLin.word,
        effects := [Effect.block c.val M.1 ((List.range c.val.outputWords).map fun j =>
          blockWord c.val M.1 M.2.next (c.val.outputOffset + j))] ++ M.2.effects } := by
    rw [← hM]; rfl
  rw [hop]
  refine ⟨⟨fun r h => List.mem_append_right _ (g1.rows r h), fun m h => by show m ∈ M.2.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hv := hmv (fun r h => hr r (List.mem_append_right _ h))
  have he : ([Effect.block c.val M.1 ((List.range c.val.outputWords).map fun j =>
        blockWord c.val M.1 M.2.next (c.val.outputOffset + j))] ++ M.2.effects) =
      [Effect.block c.val M.1 ((List.range c.val.outputWords).map fun j =>
        blockWord c.val M.1 M.2.next (c.val.outputOffset + j))] ++ st.effects := by rw [g1.effects]
  have henv : (M.2.env ++ ((List.range c.val.outputWords).map fun j =>
        blockWord c.val M.1 M.2.next (c.val.outputOffset + j)).map WordLin.word).map (fun l => l.eval w) =
      st.env.map (fun l => l.eval w) ++ ((List.range c.val.outputWords).map fun j =>
        blockWord c.val M.1 M.2.next (c.val.outputOffset + j)).map w := by
    simp [hk.1, Function.comp_def]
  refine ⟨_, he, fun es T hrel hrs => ?_⟩
  have hq : portQR w (Effect.block c.val M.1 ((List.range c.val.outputWords).map fun j =>
        blockWord c.val M.1 M.2.next (c.val.outputOffset + j))) =
      some (.block c.val ((List.range c.val.inputWords).map fun i => (ins.getD i WordLin.zero).eval w),
        ((List.range c.val.outputWords).map fun j => blockWord c.val M.1 M.2.next (c.val.outputOffset + j)).map w) := by
    simp [portQR, hv, List.map_map, Function.comp_def]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
    List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
  have hrep : es.reply = ((List.range c.val.outputWords).map fun j =>
      blockWord c.val M.1 M.2.next (c.val.outputOffset + j)).map w := by
    simp [ESt.reply, hrs]
  have hvals : (List.range c.val.outputWords).map (fun i => es.reply.getD i 0#64) =
      ((List.range c.val.outputWords).map fun j => blockWord c.val M.1 M.2.next (c.val.outputOffset + j)).map w := by
    rw [hrep, List.map_map]
    exact range_map_getD (fun j => w (blockWord c.val M.1 M.2.next (c.val.outputOffset + j))) c.val.outputWords
  refine ⟨rel_mk hrel _ he _ henv (by simp only [blockOp, ESt.pushAll, ESt.ask, hvals])
    (by simp [blockOp, ESt.pushAll, ESt.ask, g1.status, hrel.status])
    (by simp [blockOp, ESt.pushAll, ESt.ask, g1.fuel, hrel.fuel])
    (by simp [blockOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
  simp [blockOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_peek (w : Nat → BitVec 64) (c : WordLin) (src : Nat) (pos : StaticAt) (n : Nat) (st : RSt)
    (hinv : Inv cost st) (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opPeek c src pos n st) ∧ (RowsSat (opPeek c src pos n st).rows w →
      StepSim w st (opPeek c src pos n st) (peekOp (runsW w st c) (BitVec.ofNat 64 src) n)) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨i2, g2, v2⟩ := materialize_spec (WordLin.const (BitVec.ofNat 64 src)) _ i1
  obtain ⟨_, g3, _⟩ := materialize_spec
    (materialize (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2).2.fuel _ i2
  have hk := ((enable_keep c st).trans (materialize_keep (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2)).trans
    (materialize_keep (materialize (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2).2.fuel
      (materialize (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2).2)
  have g := (g1.trans g2).trans g3
  have hev := en_runs c st hinv w hen
  unfold opPeek pushVals
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize (WordLin.const (BitVec.ofNat 64 src)) s1 = r2 at *
  obtain ⟨rw2, s2⟩ := r2
  try dsimp only at *
  generalize materialize s2.fuel s2 = r3 at *
  obtain ⟨fw, S⟩ := r3
  try dsimp only at *
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono (g2.trans g3) hS)
  have hreg : w rw2 = BitVec.ofNat 64 src := by
    have := v2 w (RowsSat.mono g3 hS); simpa using this
  have hpin : ∀ i ∈ List.range (6 + n), (pinRow enL (S.next + i) WordLin.zero).Sat w := fun i hi =>
    hr _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩)))
  refine ⟨[Effect.look ⟨en, src, rw2, (List.range (6 + n)).map (S.next + ·), pos, false⟩], by simp [g.effects],
    fun es T hrel hrs => ?_⟩
  have hst : S.status = st.status := g.status
  have hfu : S.fuel = st.fuel := g.fuel
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.look ⟨en, src, rw2, (List.range (6 + n)).map (S.next + ·), pos, false⟩) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    have hz : (List.range (6 + n)).map (fun i => w (S.next + i)) = (List.range (6 + n)).map fun _ => 0#64 :=
      List.map_congr_left fun i hi => pinRow_sat0 (hpin i hi) henL
    refine ⟨rel_mk hrel [Effect.look ⟨en, src, rw2, (List.range (6 + n)).map (S.next + ·), pos, false⟩] (by simp [g.effects]) ((List.range (6 + n)).map fun _ => 0#64) ?_
      (by simp [peekOp, ESt.pushAll])
      (by simp [peekOp, ESt.pushAll, hst, hrel.status])
      (by simp [peekOp, ESt.pushAll, hfu, hrel.fuel]) (by simp [peekOp, ESt.pushAll, hq]), ?_⟩
    · simp only [List.map_append, List.map_map, Function.comp_def, WordLin.eval_word, hk.1]
      rw [hz]
    · simp [peekOp, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.look ⟨en, src, rw2, (List.range (6 + n)).map (S.next + ·), pos, false⟩) =
        some (.peek (BitVec.ofNat 64 src), (List.range (6 + n)).map fun i => w (S.next + i)) := by
      simp [portQR, hen1, maskOf_true, hreg, Function.comp_def]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = (List.range (6 + n)).map fun i => w (S.next + i) := by simp [ESt.reply, hrs]
    have hvals : (List.range (6 + n)).map (fun i => es.reply.getD i 0#64) =
        (List.range (6 + n)).map fun i => w (S.next + i) := by
      rw [hrep]
      exact range_map_getD (fun i => w (S.next + i)) (6 + n)
    refine ⟨rel_mk hrel [Effect.look ⟨en, src, rw2, (List.range (6 + n)).map (S.next + ·), pos, false⟩] (by simp [g.effects]) ((List.range (6 + n)).map fun i => w (S.next + i)) ?_
      (by simp only [peekOp, ↓reduceIte, ESt.pushAll, ESt.ask, hvals])
      (by simp [peekOp, ESt.pushAll, ESt.ask, hst, hrel.status])
      (by simp [peekOp, ESt.pushAll, ESt.ask, hfu, hrel.fuel])
      (by simp [peekOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [List.map_append, List.map_map, Function.comp_def, WordLin.eval_word, hk.1]
    · simp [peekOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_look (w : Nat → BitVec 64) (c : WordLin) (src : Nat) (pos : StaticAt) (a0 a1 : WordLin)
    (cs : List WordLin) (st : RSt) (hinv : Inv cost st) (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opLook c src pos a0 a1 cs st) ∧ (RowsSat (opLook c src pos a0 a1 cs st).rows w →
      StepSim w st (opLook c src pos a0 a1 cs st)
        (lookOp (runsW w st c) (BitVec.ofNat 64 src) (a0.eval w) (a1.eval w) (cs.map fun l => l.eval w))) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨i2, g2, v2⟩ := materialize_spec (WordLin.const (BitVec.ofNat 64 src)) _ i1
  obtain ⟨i3, g3, v3⟩ := materialize_spec a0 _ i2
  obtain ⟨i4, g4, v4⟩ := materialize_spec a1 _ i3
  obtain ⟨ic, gc⟩ := matList_spec cs _ i4
  have vc := matList_val cs _ i4 w
  obtain ⟨_, g5, _⟩ := materialize_spec
    (matList cs (materialize a1 (materialize a0 (materialize (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2).2).2).2).2.fuel _ ic
  have hk := (((((enable_keep c st).trans (materialize_keep (WordLin.const (BitVec.ofNat 64 src)) _)).trans
    (materialize_keep a0 _)).trans (materialize_keep a1 _)).trans (matList_keep cs _)).trans
    (materialize_keep (matList cs (materialize a1 (materialize a0 (materialize (WordLin.const (BitVec.ofNat 64 src)) (enable c st).2).2).2).2).2.fuel _)
  have g := ((((g1.trans g2).trans g3).trans g4).trans gc).trans g5
  have hev := en_runs c st hinv w hen
  unfold opLook pushVals
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize (WordLin.const (BitVec.ofNat 64 src)) s1 = r2 at *
  obtain ⟨rw2, s2⟩ := r2
  try dsimp only at *
  generalize materialize a0 s2 = r3 at *
  obtain ⟨a0w, s3⟩ := r3
  try dsimp only at *
  generalize materialize a1 s3 = r4 at *
  obtain ⟨a1w, s4⟩ := r4
  try dsimp only at *
  generalize matList cs s4 = rc at *
  obtain ⟨cw, sc⟩ := rc
  try dsimp only at *
  generalize materialize sc.fuel sc = r5 at *
  obtain ⟨fw, S⟩ := r5
  try dsimp only at *
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  have h5c : RowsSat sc.rows w := RowsSat.mono g5 hS
  have h5 : RowsSat s4.rows w := RowsSat.mono gc h5c
  have h4 : RowsSat s3.rows w := RowsSat.mono g4 h5
  have h3 : RowsSat s2.rows w := RowsSat.mono g3 h4
  have h2 : RowsSat s1.rows w := RowsSat.mono g2 h3
  obtain ⟨hen1, henL⟩ := hev h2
  have hreg : w rw2 = BitVec.ofNat 64 src := by
    have := v2 w h3; simpa using this
  have ha0 := v3 w h4
  have ha1 := v4 w h5
  have hcw := vc h5c
  have p0 : (pinRow enL S.next WordLin.zero).Sat w := hr _ (by simp)
  have p1 : (pinRow enL (S.next + 1) WordLin.zero).Sat w := hr _ (by simp)
  have p2 : (pinRow enL (S.next + 2) WordLin.zero).Sat w := hr _ (by simp)
  have p3 : (pinRow enL (S.next + 3) WordLin.zero).Sat w := hr _ (by simp)
  refine ⟨[Effect.look ⟨en, src, rw2, a0w :: a1w :: S.next :: (S.next + 1) :: (S.next + 2) :: (S.next + 3) :: cw, pos, true⟩], by simp [g.effects], fun es T hrel hrs => ?_⟩
  have hst : S.status = st.status := g.status
  have hfu : S.fuel = st.fuel := g.fuel
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.look ⟨en, src, rw2, a0w :: a1w :: S.next :: (S.next + 1) :: (S.next + 2) :: (S.next + 3) :: cw, pos, true⟩) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    refine ⟨rel_mk hrel [Effect.look ⟨en, src, rw2, a0w :: a1w :: S.next :: (S.next + 1) :: (S.next + 2) :: (S.next + 3) :: cw, pos, true⟩] (by simp [g.effects]) [0#64, 0#64, 0#64, 0#64] ?_
      (by simp [lookOp, ESt.pushAll])
      (by simp [lookOp, ESt.pushAll, hst, hrel.status])
      (by simp [lookOp, ESt.pushAll, hfu, hrel.fuel]) (by simp [lookOp, ESt.pushAll, hq]), ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, WordLin.eval_word, hk.1,
        pinRow_sat0 p0 henL, pinRow_sat0 p1 henL, pinRow_sat0 p2 henL, pinRow_sat0 p3 henL]
    · simp [lookOp, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.look ⟨en, src, rw2, a0w :: a1w :: S.next :: (S.next + 1) :: (S.next + 2) :: (S.next + 3) :: cw, pos, true⟩) =
        some (.look (BitVec.ofNat 64 src) (a0.eval w) (a1.eval w) (cs.map fun l => l.eval w),
          [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)]) := by
      simp [portQR, hen1, maskOf_true, hreg, ha0, ha1, hcw]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)] := by simp [ESt.reply, hrs]
    refine ⟨rel_mk hrel [Effect.look ⟨en, src, rw2, a0w :: a1w :: S.next :: (S.next + 1) :: (S.next + 2) :: (S.next + 3) :: cw, pos, true⟩] (by simp [g.effects])
      [w S.next, w (S.next + 1), w (S.next + 2), w (S.next + 3)] ?_
      (by simp [lookOp, ESt.pushAll, ESt.ask, hrep])
      (by simp [lookOp, ESt.pushAll, ESt.ask, hst, hrel.status])
      (by simp [lookOp, ESt.pushAll, ESt.ask, hfu, hrel.fuel])
      (by simp [lookOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [List.map_append, WordLin.eval_word, hk.1]
    · simp [lookOp, ESt.pushAll, ESt.ask, hrs]

theorem sim_tread (w : Nat → BitVec 64) (c key : WordLin) (tbl : List (List (BitVec 64))) (pos : StaticAt) (n : Nat)
    (st : RSt) (hinv : Inv cost st) (hen : w wEn = BitVec.allOnes 64) :
    Mono st (opTread c key tbl pos n st) ∧ (RowsSat (opTread c key tbl pos n st).rows w →
      StepSim w st (opTread c key tbl pos n st) (treadOp (runsW w st c) tbl (key.eval w) n)) := by
  obtain ⟨i1, g1, _⟩ := enable_spec c st hinv
  obtain ⟨_, g2, v2⟩ := materialize_spec key _ i1
  have hk := (enable_keep c st).trans (materialize_keep key (enable c st).2)
  have g := g1.trans g2
  have hev := en_runs c st hinv w hen
  unfold opTread pushVals
  generalize enable c st = r1 at *
  obtain ⟨⟨en, enL⟩, s1⟩ := r1
  try dsimp only at *
  generalize materialize key s1 = r2 at *
  obtain ⟨kw, S⟩ := r2
  try dsimp only at *
  refine ⟨⟨fun r h => List.mem_append_right _ (g.rows r h), fun m h => by show m ∈ S.muls; rw [hk.2]; exact h⟩,
    fun hr => ?_⟩
  have hS : RowsSat S.rows w := fun r h => hr r (List.mem_append_right _ h)
  obtain ⟨hen1, henL⟩ := hev (RowsSat.mono g2 hS)
  have hkey : w kw = key.eval w := v2 w hS
  have hpin : ∀ i ∈ List.range n, (pinRow enL (S.next + i) WordLin.zero).Sat w := fun i hi =>
    hr _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩))
  refine ⟨[Effect.tread ⟨en, kw, (List.range n).map (S.next + ·), tbl, pos⟩], by simp [g.effects],
    fun es T hrel hrs => ?_⟩
  have hst : S.status = st.status := g.status
  have hfu : S.fuel = st.fuel := g.fuel
  cases hb : runsW w st c with
  | false =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.tread ⟨en, kw, (List.range n).map (S.next + ·), tbl, pos⟩) = none := by
      simp [portQR, hen1, maskOf_false]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_nil] at hrs
    have hz : (List.range n).map (fun i => w (S.next + i)) = (List.range n).map fun _ => 0#64 :=
      List.map_congr_left fun i hi => pinRow_sat0 (hpin i hi) henL
    refine ⟨rel_mk hrel [Effect.tread ⟨en, kw, (List.range n).map (S.next + ·), tbl, pos⟩] (by simp [g.effects]) ((List.range n).map fun _ => 0#64) ?_
      (by simp [treadOp, ESt.pushAll])
      (by simp [treadOp, ESt.pushAll, hst, hrel.status])
      (by simp [treadOp, ESt.pushAll, hfu, hrel.fuel]) (by simp [treadOp, ESt.pushAll, hq]), ?_⟩
    · simp only [List.map_append, List.map_map, Function.comp_def, WordLin.eval_word, hk.1]
      rw [hz]
    · simp [treadOp, ESt.pushAll, hrs]
  | true =>
    rw [hb] at hen1 henL
    have hq : portQR w (Effect.tread ⟨en, kw, (List.range n).map (S.next + ·), tbl, pos⟩) =
        some (.table tbl (key.eval w), (List.range n).map fun i => w (S.next + i)) := by
      simp [portQR, hen1, maskOf_true, hkey, Function.comp_def]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, hq,
      List.filterMap_nil, List.map_cons, List.map_nil, List.singleton_append] at hrs
    have hrep : es.reply = (List.range n).map fun i => w (S.next + i) := by simp [ESt.reply, hrs]
    have hvals : (List.range n).map (fun i => es.reply.getD i 0#64) =
        (List.range n).map fun i => w (S.next + i) := by
      rw [hrep]
      exact range_map_getD (fun i => w (S.next + i)) n
    refine ⟨rel_mk hrel [Effect.tread ⟨en, kw, (List.range n).map (S.next + ·), tbl, pos⟩] (by simp [g.effects]) ((List.range n).map fun i => w (S.next + i)) ?_
      (by simp only [treadOp, ↓reduceIte, ESt.pushAll, ESt.ask, hvals])
      (by simp [treadOp, ESt.pushAll, ESt.ask, hst, hrel.status])
      (by simp [treadOp, ESt.pushAll, ESt.ask, hfu, hrel.fuel])
      (by simp [treadOp, ESt.pushAll, ESt.ask, hq, hrep]), ?_⟩
    · simp [List.map_append, List.map_map, Function.comp_def, WordLin.eval_word, hk.1]
    · simp [treadOp, ESt.pushAll, ESt.ask, hrs]

theorem lift {w : Nat → BitVec 64} {st s' : RSt} {f g : ESt → ESt}
    (h : Mono st s' ∧ (RowsSat s'.rows w → StepSim w st s' f)) (hfg : ∀ es, Rel w st es → f es = g es) :
    Mono st s' ∧ (RowsSat s'.rows w → MulsSat s'.muls w → StepSim w st s' g) :=
  ⟨h.1, fun hr _ => (h.2 hr).congr hfg⟩

theorem sim_id (w : Nat → BitVec 64) (st : RSt) :
    Mono st st ∧ (RowsSat st.rows w → StepSim w st st (fun es => es)) :=
  ⟨⟨fun _ h => h, fun _ h => h⟩, fun _ => ⟨[], by simp, fun _ _ hrel hrs => ⟨hrel, by simpa using hrs⟩⟩⟩

/-- **One operation.** The compiler's step and the evaluator's step agree. -/
theorem step_sim (w : Nat → BitVec 64) (st : RSt) (op : SOp) (hinv : Inv cost st) (hen : w wEn = BitVec.allOnes 64) :
    Mono st (stepOp st op) ∧ (RowsSat (stepOp st op).rows w → MulsSat (stepOp st op).muls w →
      StepSim w st (stepOp st op) (fun es => estep es op)) := by
  cases op with
  | const c =>
    exact lift (sim_push_core w st st ⟨rfl, rfl⟩ (fun _ h => h) rfl rfl rfl _ c fun _ => WordLin.eval_const _ _)
      fun es _ => rfl
  | xor a b =>
    exact lift (sim_push_core w st st ⟨rfl, rfl⟩ (fun _ h => h) rfl rfl rfl _ _ fun _ => WordLin.eval_xorC _ _ _)
      fun es hrel => by simp only [estep, hrel.val]
  | not a =>
    exact lift (sim_push_core w st st ⟨rfl, rfl⟩ (fun _ h => h) rfl rfl rfl _ _ fun _ => WordLin.eval_notC _ _)
      fun es hrel => by simp only [estep, hrel.val]
  | and a b => exact lift (sim_and w _ _ st) fun es hrel => by simp only [estep, hrel.val]
  | or a b => exact lift (sim_or w _ _ st) fun es hrel => by simp only [estep, hrel.val]
  | shift a op => exact lift (sim_shift w _ op st hinv) fun es hrel => by simp only [estep, hrel.val]
  | add a b => exact lift (sim_add w false _ _ st hinv) fun es hrel => by simp only [estep, hrel.val, Bool.false_eq_true, ↓reduceIte]
  | sub a b => exact lift (sim_add w true _ _ st hinv) fun es hrel => by simp only [estep, hrel.val, ↓reduceIte]
  | mul a b =>
    obtain ⟨hm, hs⟩ := sim_mul w (val st a) (val st b) st hinv
    exact ⟨hm, fun hr hmu => (hs hr hmu).congr fun es hrel => by simp only [estep, hrel.val]⟩
  | ltu a b => exact lift (sim_ltu w _ _ st) fun es hrel => by simp only [estep, hrel.val]
  | isZero a => exact lift (sim_zero w true _ st) fun es hrel => by simp only [estep, hrel.val, ↓reduceIte]
  | neZero a => exact lift (sim_zero w false _ st) fun es hrel => by simp only [estep, hrel.val, Bool.false_eq_true, ↓reduceIte]
  | bit0 a => exact lift (sim_bit0 w _ st hinv) fun es hrel => by simp only [estep, hrel.val]
  | mux m t f => exact lift (sim_mux w _ _ _ st hinv) fun es hrel => by simp only [estep, hrel.val]
  | trap c => exact lift (sim_trap w _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel]
  | consRead c p => exact lift (sim_read w _ _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val]
  | consAlloc c f g => exact lift (sim_alloc w _ _ _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val]
  | hashRead c p => exact lift (sim_hashRead w _ _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val]
  | hashAlloc c v0 v1 v2 v3 => exact lift (sim_hashAlloc w _ _ _ _ _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val]
  | hash c ins => exact lift (sim_hash w _ _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, List.map_map, Function.comp_def, hrel.val]
  | call c k a0 a1 cs adj => exact lift (sim_call w _ _ _ _ _ adj st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val, List.map_map, Function.comp_def]
  | callRow0 c src a0 a1 cs => exact lift (sim_call w _ _ _ _ _ false st hinv hen (some src)) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val, WordLin.eval_const, List.map_map, Function.comp_def]
  | hashAl ins nout => exact lift (sim_hashAl w _ nout st hinv) fun es hrel => by simp only [estep, List.map_map, Function.comp_def, hrel.val]
  | look c src pos a0 a1 cs => exact lift (sim_look w _ src pos _ _ _ st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val, List.map_map, Function.comp_def]
  | peek c src pos n => exact lift (sim_peek w _ src pos n st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel]
  | tread c key tbl pos n => exact lift (sim_tread w _ _ (normTbl n tbl) pos n st hinv hen) fun es hrel => by simp only [estep, runs_eq hrel, hrel.val]
  | extLin _ _ => exact lift (sim_id w st) fun _ _ => rfl
  | extMul _ _ => exact lift (sim_id w st) fun _ _ => rfl
  | extFromWords _ => exact lift (sim_id w st) fun _ _ => rfl
  | extToWords _ => exact lift (sim_id w st) fun _ _ => rfl
  | block c ins =>
    exact lift (sim_block w c _ st hinv) fun es hrel => by
      simp only [estep]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [← getD_map_eval, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact hrel.val a

/-- **A program.** The fold of the compiler and the fold of the evaluator agree. -/
theorem fold_sim (w : Nat → BitVec 64) (hen : w wEn = BitVec.allOnes 64) :
    ∀ (ops : List SOp) (st : RSt), Inv cost st →
      Mono st (ops.foldl stepOp st) ∧
      (RowsSat (ops.foldl stepOp st).rows w → MulsSat (ops.foldl stepOp st).muls w →
        StepSim w st (ops.foldl stepOp st) (fun es => ops.foldl estep es))
  | [], st, _ => ⟨⟨fun _ h => h, fun _ h => h⟩, fun _ _ =>
      ⟨[], by simp, fun es T hrel hrs => ⟨hrel, by simpa using hrs⟩⟩⟩
  | op :: ops, st, hinv => by
    obtain ⟨m1, s1⟩ := step_sim w st op hinv hen
    obtain ⟨m2, s2⟩ := fold_sim w hen ops (stepOp st op) (good_step st op hinv)
    refine ⟨m1.trans m2, fun hr hm => ?_⟩
    have hr1 : RowsSat (stepOp st op).rows w := fun r h => hr r (m2.1 r h)
    have hm1 : MulsSat (stepOp st op).muls w := fun m h => hm m (m2.2 m h)
    obtain ⟨E, he, hE⟩ := s1 hr1 hm1
    obtain ⟨D, hd, hD⟩ := s2 hr hm
    refine ⟨D ++ E, by rw [List.foldl_cons, hd, he, List.append_assoc], fun es T hrel hrs => ?_⟩
    have hrs' : es.rs = (E.reverse.filterMap (portQR w)).map Prod.snd ++
        ((D.reverse.filterMap (portQR w)).map Prod.snd ++ T) := by
      rw [hrs, List.reverse_append, List.filterMap_append, List.map_append, List.append_assoc]
    obtain ⟨hrel1, hrs1⟩ := hE es _ hrel hrs'
    exact hD (estep es op) T hrel1 hrs1

/-- A lane's carried inputs, as the evaluator reads them. -/
def carryOf (src : SemSrc) (w : Nat → BitVec 64) : List (BitVec 64) := (List.range src.ncarry).map fun i => w (wCarry i)

/-- **The preamble.** The lane's start is the evaluator's start on its inputs. -/

theorem init_rel (src : SemSrc) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hr : RowsSat (initSt src.regionId src.cost src.ncarry).rows w) (rs : List Reply) :
    Rel w (initSt src.regionId src.cost src.ncarry) (einit src (w wArg0) (w wArg1) (w wFuelIn) (carryOf src w) rs) := by
  obtain ⟨_, _, _, hbit, _, _⟩ := preamble_rows_sound src.regionId src.cost h64 w hr
  have r1 : (borrowRow (WordLin.word wFuelIn) (WordLin.const (BitVec.ofNat 64 src.cost)) wFuelScan).Sat w :=
    hr _ (by simp [initSt, preambleRows])
  have hB := borrowRow_sat r1
  simp only [WordLin.eval_word, WordLin.eval_const] at hB
  have hd := borrow64_diff hB
  refine ⟨by simp [initSt, einit, carryVals, carryOf, Function.comp_def], ?_, ?_, by simp [initSt, einit]⟩
  · simp only [initSt, einit, WordLin.eval_shift, eval_srl63, hbit]
  · simp only [initSt, einit, fuel0, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_const, WordLin.eval_shift,
      eval_sll1]
    exact hd

/-! ## 4b. Field values: the slot block and the paired simulation -/

/-- `x^(2^320) = x` in `GF(2^320)`. -/
theorem frob_320 (x : BinExt320) : frob 320 x = x := by
  rw [frob_eq_npow, ← BinExt320.length_elems]
  exact Dsig.BinField.fermat _ BinExt320.nodup_elems BinExt320.mem_elems x

theorem frob_mul320 (x : BinExt320) : ∀ q : Nat, frob (320 * q) x = x
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, frob_add, frob_mul320 x q, frob_320]

theorem frob_mod (n : Nat) (x : BinExt320) : frob (n % 320) x = frob n x := by
  calc frob (n % 320) x
    _ = frob (n % 320) (frob (320 * (n / 320)) x) := by rw [frob_mul320]
    _ = frob (320 * (n / 320) + n % 320) x := (frob_add _ _ x).symm
    _ = frob n x := by rw [Nat.div_add_mod]

theorem frob_addE (f : Nat) (x y : BinExt320) : frob f (x + y) = frob f x + frob f y :=
  frob_add_char2 binExt320_isChar2 f x y

theorem frob_zeroE (f : Nat) : frob f (0 : BinExt320) = 0 := frob_zero f

theorem evalLinTerms_append (S : Nat → Fin 512 → Bool) :
    ∀ a b : List BinExtTerm, evalLinTerms S (a ++ b) = evalLinTerms S a + evalLinTerms S b
  | [], b => by simp only [List.nil_append, evalLinTerms]; grind
  | t :: a, b => by simp only [List.cons_append, evalLinTerms, evalLinTerms_append S a b]; grind

theorem eval_const (S : Nat → Fin 512 → Bool) (c : BinExt320) : evalLin S (ELin.const c) = c := by
  simp only [evalLin, ELin.const, evalLinTerms]; grind

theorem eval_slot (S : Nat → Fin 512 → Bool) (s : Nat) : evalLin S (ELin.slot s) = evalSlot (S s) := by
  simp only [evalLin, ELin.slot, evalLinTerms]; show 0 + (1 * evalSlot (S s) + 0) = _; grind

theorem eval_add (S : Nat → Fin 512 → Bool) (x y : BinExtLin) :
    evalLin S (ELin.add x y) = evalLin S x + evalLin S y := by
  simp only [evalLin, ELin.add, evalLinTerms_append]; grind

theorem evalLinTerms_frob (S : Nat → Fin 512 → Bool) (g : Nat) :
    ∀ ts : List BinExtTerm, evalLinTerms S (ts.map fun t => ⟨t.slot, (t.frob + g % 320) % 320, frob (g % 320) t.coef⟩) =
      frob g (evalLinTerms S ts)
  | [] => by simp only [List.map_nil, evalLinTerms]; exact (frob_zeroE g).symm
  | t :: ts => by
    simp only [List.map_cons, evalLinTerms, evalLinTerms_frob S g ts]
    rw [frob_addE, frob_mod, frob_mod, frob_add, frob_mod]
    exact congrArg (· + frob g (evalLinTerms S ts)) (BinExtRecursion.frob_mul g _ _).symm

theorem eval_frobBy (S : Nat → Fin 512 → Bool) (f : Nat) (x : BinExtLin) :
    evalLin S (ELin.frobBy f x) = frob f (evalLin S x) := by
  simp only [evalLin, ELin.frobBy]
  rw [evalLinTerms_frob, frob_addE, frob_mod]

theorem evalLinTerms_scale (S : Nat → Fin 512 → Bool) (k : BinExt320) :
    ∀ ts : List BinExtTerm, evalLinTerms S (ts.map fun t => ⟨t.slot, t.frob, k * t.coef⟩) = k * evalLinTerms S ts
  | [] => by simp only [List.map_nil, evalLinTerms]; grind
  | t :: ts => by
    simp only [List.map_cons, evalLinTerms, evalLinTerms_scale S k ts]; grind

theorem eval_scale (S : Nat → Fin 512 → Bool) (k : BinExt320) (x : BinExtLin) :
    evalLin S (ELin.scale k x) = k * evalLin S x := by
  simp only [evalLin, ELin.scale, evalLinTerms_scale]; grind

theorem getD_eval (S : Nat → Fin 512 → Bool) (env : List BinExtLin) (xs : List BinExt320)
    (h : env.map (evalLin S) = xs) (i : Nat) : evalLin S (env.getD i (ELin.const 0)) = xs.getD i 0 := by
  subst h
  induction env generalizing i with
  | nil => simp [eval_const]
  | cons l env ih => cases i with
    | zero => rfl
    | succ n => exact ih n

theorem eval_ofTerms (S : Nat → Fin 512 → Bool) (env : List BinExtLin) (xs : List BinExt320)
    (h : env.map (evalLin S) = xs) (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) :
    evalLin S (ELin.ofTerms c env ts) = ts.foldl (fun acc t => acc + t.2.2 * frob t.2.1 (xs.getD t.1 0)) c := by
  unfold ELin.ofTerms
  suffices ∀ (L : BinExtLin) (v : BinExt320), evalLin S L = v →
      evalLin S (ts.foldl (fun acc t => ELin.add acc (ELin.scale t.2.2 (ELin.frobBy t.2.1 (env.getD t.1 (ELin.const 0))))) L) =
        ts.foldl (fun acc t => acc + t.2.2 * frob t.2.1 (xs.getD t.1 0)) v from this _ _ (eval_const S c)
  induction ts with
  | nil => intro L v hv; exact hv
  | cons t ts ih =>
    intro L v hv
    exact ih _ _ (by rw [eval_add, eval_scale, eval_frobBy, getD_eval S env xs h, hv])

theorem eval_bareSlot (S : Nat → Fin 512 → Bool) {l : BinExtLin} {s : Nat} (h : ELin.bareSlot? l = some s) :
    evalLin S l = evalSlot (S s) := by
  obtain ⟨c, ts⟩ := l
  unfold ELin.bareSlot? at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      cases h
      obtain ⟨hc0, hf, hk⟩ := hc
      simp only at hc0
      obtain ⟨sl, fr, k⟩ := t
      simp only at hf hk
      subst hc0 hf hk ht
      simp only [evalLin, evalLinTerms]; show 0 + (1 * evalSlot (S sl) + 0) = _; grind
    · cases h
  · cases h

theorem packBits_toNat (x : BitVec 64) (f : Nat → Bool) (hf : ∀ b < 64, f b = x.getLsbD b) :
    packBits 64 f = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_packBits]
  by_cases hi : i < 64
  · simp [hi, hf i hi, BitVec.testBit_toNat]
  · have : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow this]

/-- **A slot's value is its five limb words.** -/
theorem evalSlot_laneSlots (w : Nat → BitVec 64) (sb s : Nat) :
    evalSlot (laneSlots w sb s) = BinExt320.ofWords (w (slotWord sb s 0)).toNat (w (slotWord sb s 1)).toNat
      (w (slotWord sb s 2)).toNat (w (slotWord sb s 3)).toNat (w (slotWord sb s 4)).toNat := by
  rw [evalSlot_eq_fromBits]
  unfold fromBits
  have key : ∀ k, k < 5 → ∀ b < 64,
      (if h : 64 * k + b < 512 then laneSlots w sb s ⟨64 * k + b, h⟩ else false) = (w (slotWord sb s k)).getLsbD b := by
    intro k hk b hb
    rw [dite_eq_left (by omega)]
    simp only [laneSlots]
    rw [show (64 * k + b) / 64 = k by omega, show (64 * k + b) % 64 = b by omega]
  congr 1
  · exact packBits_toNat _ _ fun b hb => by simpa using key 0 (by decide) b hb
  · exact packBits_toNat _ _ fun b hb => by simpa using key 1 (by decide) b hb
  · exact packBits_toNat _ _ fun b hb => by simpa using key 2 (by decide) b hb
  · exact packBits_toNat _ _ fun b hb => by simpa using key 3 (by decide) b hb
  · exact packBits_toNat _ _ fun b hb => by simpa using key 4 (by decide) b hb

/-- The limb words of a field element. -/
theorem limbs_ofWords (a b c d e : BitVec 64) :
    limbs (BinExt320.ofWords a.toNat b.toNat c.toNat d.toNat e.toNat) = [a, b, c, d, e] := by
  have hx : ∀ x : BitVec 64, BitVec.ofNat 64 (x.toNat % 2 ^ 64) = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt x.isLt]
  simp only [limbs, List.range, List.range.loop, List.map_cons, List.map_nil, limbOf_ofWords_0, limbOf_ofWords_1,
    limbOf_ofWords_2, limbOf_ofWords_3, limbOf_ofWords_4, hx]

theorem limbs_slot (w : Nat → BitVec 64) (sb s : Nat) :
    limbs (evalSlot (laneSlots w sb s)) = (slotVals sb s).map (fun l => l.eval w) := by
  rw [evalSlot_laneSlots, limbs_ofWords]
  simp [slotVals, List.range, List.range.loop, WordLin.eval_word]

/-- The field rows hold on the slots. -/
def BxSat (bx : List BinExtRow) (S : Nat → Fin 512 → Bool) : Prop :=
  ∀ row ∈ bx, evalLin S row.a * evalLin S row.b + evalLin S row.c = 0

/-- A row naming a fresh slot gives the slot its value. -/
theorem fieldRow_val (S : Nat → Fin 512 → Bool) (a b c : BinExtLin) (s : Nat)
    (h : evalLin S a * evalLin S b + evalLin S (ELin.add c (ELin.slot s)) = 0) :
    evalSlot (S s) = evalLin S a * evalLin S b + evalLin S c := by
  rw [eval_add, eval_slot] at h
  grind

/-- The compiler's paired state and the evaluator's agree: the words (`Rel`) and the field values. -/
structure Rel2 (w : Nat → BitVec 64) (sb : Nat) (p : RSt × XSt) (q : ESt × List BinExt320) : Prop where
  rel : Rel w p.1 q.1
  ext : p.2.eenv.map (evalLin (laneSlots w sb)) = q.2

def Mono2 (p p' : RSt × XSt) : Prop := Mono p.1 p'.1 ∧ ∀ r ∈ p.2.bx, r ∈ p'.2.bx

theorem Mono2.trans {a b c : RSt × XSt} (h1 : Mono2 a b) (h2 : Mono2 b c) : Mono2 a c :=
  ⟨h1.1.trans h2.1, fun r h => h2.2 r (h1.2 r h)⟩

/-- Everything the rows of a paired state give. -/
def Sat2 (w : Nat → BitVec 64) (sb : Nat) (p : RSt × XSt) : Prop :=
  RowsSat p.1.rows w ∧ MulsSat p.1.muls w ∧ BxSat p.2.bx (laneSlots w sb)

theorem Sat2.mono {w : Nat → BitVec 64} {sb : Nat} {p p' : RSt × XSt} (h : Mono2 p p') (hs : Sat2 w sb p') :
    Sat2 w sb p :=
  ⟨fun r hr => hs.1 r (h.1.1 r hr), fun m hm => hs.2.1 m (h.1.2 m hm), fun r hr => hs.2.2 r (h.2 r hr)⟩

def StepSim2 (w : Nat → BitVec 64) (sb : Nat) (p p' : RSt × XSt) (f : ESt × List BinExt320 → ESt × List BinExt320) : Prop :=
  ∃ E : List Effect, p'.1.effects = E ++ p.1.effects ∧ ∀ (q : ESt × List BinExt320) (T : List Reply), Rel2 w sb p q →
    q.1.rs = (E.reverse.filterMap (portQR w)).map Prod.snd ++ T → Rel2 w sb p' (f q) ∧ (f q).1.rs = T

theorem lift2 {w : Nat → BitVec 64} {sb : Nat} {p : RSt × XSt} {s' : RSt} {f : ESt → ESt}
    (h : Mono p.1 s' ∧ (RowsSat s'.rows w → MulsSat s'.muls w → StepSim w p.1 s' f)) :
    Mono2 p (s', p.2) ∧ (Sat2 w sb (s', p.2) → StepSim2 w sb p (s', p.2) (fun q => (f q.1, q.2))) := by
  refine ⟨⟨h.1, fun _ h => h⟩, fun hs => ?_⟩
  obtain ⟨E, he, hE⟩ := h.2 hs.1 hs.2.1
  exact ⟨E, he, fun q T hrel hrs => ⟨⟨(hE q.1 T hrel.rel hrs).1, hrel.ext⟩, (hE q.1 T hrel.rel hrs).2⟩⟩

theorem rel_field {w : Nat → BitVec 64} {st : RSt} {es : ESt} (h : Rel w st es) (i s : Nat) :
    Rel w { st with effects := [Effect.field i s] ++ st.effects } es :=
  ⟨h.vals, h.status, h.fuel, by rw [h.log]; simp [portQR]⟩

theorem xval_eval {w : Nat → BitVec 64} {sb : Nat} {p : RSt × XSt} {q : ESt × List BinExt320} (h : Rel2 w sb p q)
    (i : Nat) : evalLin (laneSlots w sb) (xval p.2 i) = xv q.2 i :=
  getD_eval _ _ _ h.ext i

theorem sim_extLin (w : Nat → BitVec 64) (sb : Nat) (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) (p : RSt × XSt) :
    Mono2 p (stepX sb p (.extLin c ts)) ∧ (Sat2 w sb (stepX sb p (.extLin c ts)) →
      StepSim2 w sb p (stepX sb p (.extLin c ts)) (fun q => estepX q (.extLin c ts))) := by
  refine ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩, fun _ => ⟨[], by simp [stepX], fun q T hrel hrs => ⟨⟨hrel.rel, ?_⟩, ?_⟩⟩⟩
  · simp only [stepX, estepX, List.map_append, List.map_cons, List.map_nil, hrel.ext]
    rw [eval_ofTerms _ _ _ hrel.ext]; rfl
  · simpa [estepX] using hrs

theorem sim_extMul (w : Nat → BitVec 64) (sb : Nat) (a b : Nat) (p : RSt × XSt) :
    Mono2 p (stepX sb p (.extMul a b)) ∧ (Sat2 w sb (stepX sb p (.extMul a b)) →
      StepSim2 w sb p (stepX sb p (.extMul a b)) (fun q => estepX q (.extMul a b))) := by
  refine ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun r h => by simp [stepX, fieldRow, h]⟩, fun hs => ?_⟩
  refine ⟨[Effect.field p.2.bx.length p.2.nslot], by simp [stepX, fieldRow], fun q T hrel hrs => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact rel_field hrel.rel _ _
  · have hrow := hs.2.2 ⟨xval p.2 a, xval p.2 b, ELin.add (ELin.const 0) (ELin.slot p.2.nslot)⟩
      (by simp [stepX, fieldRow])
    have hv := fieldRow_val _ _ _ _ _ hrow
    simp only [stepX, fieldRow, estepX, List.map_append, List.map_cons, List.map_nil, hrel.ext, eval_slot]
    rw [hv, eval_const, xval_eval hrel, xval_eval hrel]
    grind
  · have hq : portQR w (Effect.field p.2.bx.length p.2.nslot) = none := rfl
    simpa [estepX, hq] using hrs

theorem wordsGetD_eval {w : Nat → BitVec 64} {st : RSt} {es : ESt} (h : Rel w st es) (ws : List Nat) (k : Nat) :
    ((ws.map (val st)).getD k WordLin.zero).eval w = (ws.map es.v).getD k 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[k]? with
  | none => simp [WordLin.eval, WordLin.zero]
  | some i => simp [h.val i]

theorem sim_extFromWords (w : Nat → BitVec 64) (sb : Nat) (ws : List Nat) (p : RSt × XSt) :
    Mono2 p (stepX sb p (.extFromWords ws)) ∧ (Sat2 w sb (stepX sb p (.extFromWords ws)) →
      StepSim2 w sb p (stepX sb p (.extFromWords ws)) (fun q => estepX q (.extFromWords ws))) := by
  refine ⟨⟨⟨fun r h => by simp [stepX, h], fun _ h => h⟩, fun _ h => h⟩, fun hs => ?_⟩
  refine ⟨[], by simp [stepX], fun q T hrel hrs =>
    ⟨⟨⟨hrel.rel.vals, hrel.rel.status, hrel.rel.fuel, hrel.rel.log⟩, ?_⟩, by simpa [estepX] using hrs⟩⟩
  have hpin : ∀ k, k < 5 → w (slotWord sb p.2.nslot k) = (ws.map q.1.v).getD k 0#64 := by
    intro k hk
    have hr := hs.1 (WordAndRow.eqLin (WordLin.word (slotWord sb p.2.nslot k)) ((ws.map (val p.1)).getD k WordLin.zero))
      (by simp only [stepX, slotPins, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨k, hk, rfl⟩)
    have := (WordAndRow.sat_eqLin_iff _ _ w).mp hr
    rw [WordLin.eval_word] at this
    rw [this, wordsGetD_eval hrel.rel]
  simp only [stepX, estepX, List.map_append, List.map_cons, List.map_nil, hrel.ext, eval_slot, evalSlot_laneSlots,
    hpin 0 (by decide), hpin 1 (by decide), hpin 2 (by decide), hpin 3 (by decide), hpin 4 (by decide)]

theorem sim_extToWords (w : Nat → BitVec 64) (sb : Nat) (a : Nat) (p : RSt × XSt) :
    Mono2 p (stepX sb p (.extToWords a)) ∧ (Sat2 w sb (stepX sb p (.extToWords a)) →
      StepSim2 w sb p (stepX sb p (.extToWords a)) (fun q => estepX q (.extToWords a))) := by
  cases hb : ELin.bareSlot? (xval p.2 a) with
  | some s =>
    have hst : stepX sb p (.extToWords a) = ({ p.1 with env := p.1.env ++ slotVals sb s }, p.2) := by
      simp [stepX, hb]
    rw [hst]
    refine ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩, fun _ => ⟨[], by simp, fun q T hrel hrs => ⟨⟨?_, hrel.ext⟩, ?_⟩⟩⟩
    · have hv : xv q.2 a = evalSlot (laneSlots w sb s) := by rw [← xval_eval hrel, eval_bareSlot _ hb]
      refine ⟨?_, hrel.rel.status, hrel.rel.fuel, by simpa [estepX, ESt.pushAll] using hrel.rel.log⟩
      simp only [estepX, ESt.pushAll, List.map_append, hrel.rel.vals, hv, limbs_slot]
    · simpa [estepX, ESt.pushAll] using hrs
  | none =>
    have hst : stepX sb p (.extToWords a) =
        ({ (fieldRow (ELin.const 0) (ELin.const 0) (xval p.2 a) p.1 p.2).2.1 with
            env := p.1.env ++ slotVals sb p.2.nslot }, (fieldRow (ELin.const 0) (ELin.const 0) (xval p.2 a) p.1 p.2).2.2) := by
      simp [stepX, hb, fieldRow]
    rw [hst]
    refine ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun r h => by simp [fieldRow, h]⟩, fun hs => ?_⟩
    refine ⟨[Effect.field p.2.bx.length p.2.nslot], by simp [fieldRow], fun q T hrel hrs => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have hrow := hs.2.2 ⟨ELin.const 0, ELin.const 0, ELin.add (xval p.2 a) (ELin.slot p.2.nslot)⟩
        (by simp [fieldRow])
      have hv0 := fieldRow_val _ _ _ _ _ hrow
      rw [eval_const, xval_eval hrel] at hv0
      have hv : xv q.2 a = evalSlot (laneSlots w sb p.2.nslot) := by rw [hv0]; grind
      refine ⟨?_, hrel.rel.status, hrel.rel.fuel, ?_⟩
      · simp only [estepX, ESt.pushAll, List.map_append, hrel.rel.vals, hv, limbs_slot]
      · simp only [fieldRow, estepX, ESt.pushAll]; rw [hrel.rel.log]; simp [portQR]
    · simpa [fieldRow, estepX] using hrel.ext
    · have hq : portQR w (Effect.field p.2.bx.length p.2.nslot) = none := rfl
      simpa [estepX, ESt.pushAll, hq] using hrs

/-- **One operation, with the field values.** -/
theorem step_sim2 (w : Nat → BitVec 64) (sb : Nat) (p : RSt × XSt) (op : SOp) (hinv : Inv cost p.1)
    (hen : w wEn = BitVec.allOnes 64) :
    Mono2 p (stepX sb p op) ∧ (Sat2 w sb (stepX sb p op) → StepSim2 w sb p (stepX sb p op) (fun q => estepX q op)) := by
  cases op
  case extLin c ts => exact sim_extLin w sb c ts p
  case extMul a b => exact sim_extMul w sb a b p
  case extFromWords ws => exact sim_extFromWords w sb ws p
  case extToWords a => exact sim_extToWords w sb a p
  all_goals exact lift2 (step_sim w p.1 _ hinv hen)

/-- **A program, with the field values.** -/
theorem fold_sim2 (w : Nat → BitVec 64) (sb : Nat) (hen : w wEn = BitVec.allOnes 64) :
    ∀ (ops : List SOp) (p : RSt × XSt), Inv cost p.1 →
      Mono2 p (ops.foldl (stepX sb) p) ∧
      (Sat2 w sb (ops.foldl (stepX sb) p) → StepSim2 w sb p (ops.foldl (stepX sb) p) (fun q => ops.foldl estepX q))
  | [], p, _ => ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩, fun _ =>
      ⟨[], by simp, fun q T hrel hrs => ⟨hrel, by simpa using hrs⟩⟩⟩
  | op :: ops, p, hinv => by
    obtain ⟨m1, s1⟩ := step_sim2 w sb p op hinv hen
    obtain ⟨m2, s2⟩ := fold_sim2 w sb hen ops (stepX sb p op) (good_stepX sb p op hinv)
    refine ⟨m1.trans m2, fun hs => ?_⟩
    obtain ⟨E, he, hE⟩ := s1 (Sat2.mono m2 hs)
    obtain ⟨D, hd, hD⟩ := s2 hs
    refine ⟨D ++ E, by rw [List.foldl_cons, hd, he, List.append_assoc], fun q T hrel hrs => ?_⟩
    have hrs' : q.1.rs = (E.reverse.filterMap (portQR w)).map Prod.snd ++
        ((D.reverse.filterMap (portQR w)).map Prod.snd ++ T) := by
      rw [hrs, List.reverse_append, List.filterMap_append, List.map_append, List.append_assoc]
    obtain ⟨hrel1, hrs1⟩ := hE q _ hrel hrs'
    exact hD (estepX q op) T hrel1 hrs1

/-- A region without field values satisfies its (empty) field system. -/
theorem fieldSat_of_empty (r : CompiledSemRegion) (w : Nat → BitVec 64) (hn : r.nslot = 0) (hb : r.bx = []) :
    r.FieldSat w :=
  ⟨by simp [hb], fun s hs => by simp [CompiledSemRegion.blockSlots, hn] at hs⟩

/-- **Refinement.** For every source program and every assignment satisfying its compiled circuit
with an enabled lane: run on the lane's `(arg0, arg1, fuel_in)` and on the replies its enabled ports
hold, the evaluator returns the lane's `ret0`, `fuel_out` and `status` words, and its log of
`(query, reply)` pairs is exactly the lane's enabled ports in program order, each with the query
its words name and the reply its oracle words hold. -/
theorem compile_refines (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) (hfield : (compile src).FieldSat w)
    (hen : w wEn = BitVec.allOnes 64) :
    evalSrc src (w wArg0) (w wArg1) (w wFuelIn) (carryOf src w) (((compile src).effects.filterMap (portQR w)).map Prod.snd) =
      { ret := w (compile src).ret0Word, fuelOut := w (compile src).fuelOutWord,
        status := w (compile src).statusWord, log := (compile src).effects.filterMap (portQR w) } := by
  obtain ⟨_, hs, hg, _⟩ := compile_inv src h1 h64 w hsat
  have hrR : RowsSat (runOps src).rows w := RowsSat.mono hg hs
  have hmR : MulsSat (runOps src).muls w := fun m hm =>
    hsat.2 m (List.mem_reverse.mpr (by
      show m ∈ (materialize (runOps src).status (runOps src)).2.muls
      rw [(materialize_keep (runOps src).status (runOps src)).2]; exact hm))
  have hbR : BxSat (runX src).bx (laneSlots w src.slotBase) := hfield.1
  obtain ⟨hmono, hfold⟩ := fold_sim2 w src.slotBase hen src.ops (initSt src.regionId src.cost src.ncarry, x0) (inv_init _ _ _ h1 h64)
  obtain ⟨D, hD, hsim⟩ := hfold ⟨hrR, hmR, hbR⟩
  have hce : (compile src).effects = (runOps src).effects.reverse := by
    show (materialize (runOps src).status (runOps src)).2.effects.reverse = _
    rw [hg.effects]
  have hDr : (runOps src).effects = D := by
    have : (runOps src).effects = D ++ [] := hD
    rw [this, List.append_nil]
  have hinit : Rel2 w src.slotBase (initSt src.regionId src.cost src.ncarry, x0)
      (einit src (w wArg0) (w wArg1) (w wFuelIn) (carryOf src w) (((compile src).effects.filterMap (portQR w)).map Prod.snd), []) :=
    ⟨init_rel src h64 w (fun r h => hrR r (hmono.1.1 r h)) _, rfl⟩
  obtain ⟨hrel0, _⟩ := hsim _ [] hinit (by simp [einit, hce, hDr])
  have hrel : Rel w (runOps src) (src.ops.foldl estepX (einit src (w wArg0) (w wArg1) (w wFuelIn) (carryOf src w)
      (((compile src).effects.filterMap (portQR w)).map Prod.snd), [])).1 := hrel0.rel
  obtain ⟨e1, e2, e3⟩ := compile_epilogue_sound src h1 h64 w hsat
  have hV := hrel.val src.ret
  have hS := hrel.status
  have hF := hrel.fuel
  have hL := hrel.log
  simp only [evalSrc]
  generalize (src.ops.foldl estepX (einit src (w wArg0) (w wArg1) (w wFuelIn) (carryOf src w)
    (((compile src).effects.filterMap (portQR w)).map Prod.snd), [])).1 = es at hV hS hF hL
  rw [e3, e2, e1, hce, ← hL, ← hS, ← hF, ← hV]
  simp [hen]

/-! ## 4c. Field values: canonical slots, and the field coprocessor's protocol -/

/-- **Every slot of a lane satisfying its field system holds the canonical encoding of its value**
(`BinExtRecursion.binExtSlot_eq_iff_bits_and_tail`): all 512 bits of a slot are a function of the
field element it holds. -/
theorem compile_slots_canonical (r : CompiledSemRegion) (w : Nat → BitVec 64) (h : r.FieldSat w) :
    ∀ s < r.blockSlots, laneSlots w r.src.slotBase s = canonicalSlot (evalSlot (laneSlots w r.src.slotBase s)) :=
  fun s hs => (binExtSlot_eq_iff_bits_and_tail _ _ (h.2 s hs) (tailZero_canonicalSlot _)).mp
    (evalSlot_canonicalSlot _).symm

/-- Every term of a field value or row names a slot already allocated. -/
def SlotsLt (n : Nat) (l : BinExtLin) : Prop := ∀ t ∈ l.terms, t.slot < n

def XInv (x : XSt) : Prop :=
  (∀ l ∈ x.eenv, SlotsLt x.nslot l) ∧ ∀ r ∈ x.bx, SlotsLt x.nslot r.a ∧ SlotsLt x.nslot r.b ∧ SlotsLt x.nslot r.c

theorem SlotsLt.mono {n m : Nat} (h : n ≤ m) {l : BinExtLin} (hl : SlotsLt n l) : SlotsLt m l :=
  fun t ht => Nat.lt_of_lt_of_le (hl t ht) h

theorem slotsLt_const (n : Nat) (c : BinExt320) : SlotsLt n (ELin.const c) := fun _ h => (nomatch h)

theorem slotsLt_slot {n s : Nat} (h : s < n) : SlotsLt n (ELin.slot s) := by
  intro t ht; simp only [ELin.slot, List.mem_singleton] at ht; subst ht; exact h

theorem slotsLt_add {n : Nat} {x y : BinExtLin} (hx : SlotsLt n x) (hy : SlotsLt n y) : SlotsLt n (ELin.add x y) := by
  intro t ht; simp only [ELin.add, List.mem_append] at ht
  rcases ht with h | h
  · exact hx t h
  · exact hy t h

theorem slotsLt_frobBy {n : Nat} (f : Nat) {x : BinExtLin} (hx : SlotsLt n x) : SlotsLt n (ELin.frobBy f x) := by
  intro t ht; simp only [ELin.frobBy, List.mem_map] at ht; obtain ⟨u, hu, rfl⟩ := ht; exact hx u hu

theorem slotsLt_scale {n : Nat} (k : BinExt320) {x : BinExtLin} (hx : SlotsLt n x) : SlotsLt n (ELin.scale k x) := by
  intro t ht; simp only [ELin.scale, List.mem_map] at ht; obtain ⟨u, hu, rfl⟩ := ht; exact hx u hu

theorem slotsLt_getD {n : Nat} {env : List BinExtLin} (h : ∀ l ∈ env, SlotsLt n l) (i : Nat) :
    SlotsLt n (env.getD i (ELin.const 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : env[i]? with
  | none => exact slotsLt_const n 0
  | some l => exact h l (List.mem_of_getElem? hi)

theorem slotsLt_ofTerms {n : Nat} {env : List BinExtLin} (h : ∀ l ∈ env, SlotsLt n l) (c : BinExt320)
    (ts : List (Nat × Nat × BinExt320)) : SlotsLt n (ELin.ofTerms c env ts) := by
  unfold ELin.ofTerms
  suffices ∀ L, SlotsLt n L →
      SlotsLt n (ts.foldl (fun acc t => ELin.add acc (ELin.scale t.2.2 (ELin.frobBy t.2.1 (env.getD t.1 (ELin.const 0))))) L)
    from this _ (slotsLt_const n c)
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih => exact fun L hL => ih _ (slotsLt_add hL (slotsLt_scale _ (slotsLt_frobBy _ (slotsLt_getD h _))))

theorem xinv_field {x : XSt} (h : XInv x) (a b c : BinExtLin) (st : RSt) (ha : SlotsLt x.nslot a)
    (hb : SlotsLt x.nslot b) (hc : SlotsLt x.nslot c) :
    XInv { (fieldRow a b c st x).2.2 with eenv := (fieldRow a b c st x).2.2.eenv ++ [ELin.slot x.nslot] } ∧
    XInv (fieldRow a b c st x).2.2 := by
  have hle : x.nslot ≤ x.nslot + 1 := Nat.le_succ _
  have hrow : ∀ r ∈ x.bx ++ [⟨a, b, ELin.add c (ELin.slot x.nslot)⟩],
      SlotsLt (x.nslot + 1) r.a ∧ SlotsLt (x.nslot + 1) r.b ∧ SlotsLt (x.nslot + 1) r.c := by
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨h1, h2, h3⟩ := h.2 r hr; exact ⟨h1.mono hle, h2.mono hle, h3.mono hle⟩
    · exact ⟨ha.mono hle, hb.mono hle, slotsLt_add (hc.mono hle) (slotsLt_slot (Nat.lt_succ_self _))⟩
  refine ⟨⟨fun l hl => ?_, hrow⟩, ⟨fun l hl => (h.1 l hl).mono hle, hrow⟩⟩
  simp only [fieldRow, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact (h.1 l hl).mono hle
  · exact slotsLt_slot (Nat.lt_succ_self _)

theorem xinv_step (sb : Nat) (p : RSt × XSt) (op : SOp) (h : XInv p.2) : XInv (stepX sb p op).2 := by
  have hv : ∀ i, SlotsLt p.2.nslot (xval p.2 i) := fun i => slotsLt_getD h.1 i
  cases op
  case extLin c ts =>
    refine ⟨fun l hl => ?_, h.2⟩
    simp only [stepX, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact h.1 l hl
    · exact slotsLt_ofTerms h.1 c ts
  case extMul a b => exact (xinv_field h _ _ _ p.1 (hv a) (hv b) (slotsLt_const _ 0)).1
  case extFromWords ws =>
    have hle : p.2.nslot ≤ p.2.nslot + 1 := Nat.le_succ _
    refine ⟨fun l hl => ?_, fun r hr => ?_⟩
    · simp only [stepX, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact (h.1 l hl).mono hle
      · exact slotsLt_slot (Nat.lt_succ_self _)
    · obtain ⟨h1, h2, h3⟩ := h.2 r hr; exact ⟨h1.mono hle, h2.mono hle, h3.mono hle⟩
  case extToWords a =>
    simp only [stepX]
    split
    · exact h
    · exact (xinv_field h _ _ _ p.1 (slotsLt_const _ 0) (slotsLt_const _ 0) (hv a)).2
  all_goals exact h

theorem xinv_fold (sb : Nat) : ∀ (ops : List SOp) (p : RSt × XSt), XInv p.2 → XInv (ops.foldl (stepX sb) p).2
  | [], _, h => h
  | op :: ops, p, h => xinv_fold sb ops _ (xinv_step sb p op h)

theorem le_two_pow_clog2 (n : Nat) : n ≤ 2 ^ clog2 n := by
  unfold clog2
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := n - 1); omega

/-- The field system as `BinExtRecursion` reads it: row `i`, a zero row past the end. -/
def fieldRows (r : CompiledSemRegion) : Nat → BinExtRow := fun i => r.bx.getD i ⟨ELin.const 0, ELin.const 0, ELin.const 0⟩

theorem fieldRows_valid (src : SemSrc) (m : Nat) :
    PanZk.Zkvm.BinExtRecursion.BinExtSystemValid (fieldRows (compile src)) m (compile src).slotVars := by
  have hx : XInv (runX src) := xinv_fold _ _ _ ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  have hle := le_two_pow_clog2 (runX src).nslot
  intro i _
  simp only [fieldRows, List.getD_eq_getElem?_getD]
  cases hi : (compile src).bx[i]? with
  | none => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | some r =>
    obtain ⟨h1, h2, h3⟩ := hx.2 r (List.mem_of_getElem? hi)
    exact ⟨fun t ht => Nat.lt_of_lt_of_le (h1 t ht) hle, fun t ht => Nat.lt_of_lt_of_le (h2 t ht) hle,
      fun t ht => Nat.lt_of_lt_of_le (h3 t ht) hle⟩

/-- **The field coprocessor's protocol, composed.** If a lane of a region with field values does
not satisfy its field system (a row fails or a slot of the block has a nonzero tail word), then the
`BinExtMulCo` protocol on that system and the lane's slots accepts at most a
`(4 m + 3 s + 29) / 2^320` fraction of the verifier's challenges
(`BinExtRecursion.binExtMul_end_to_end_sound_binExt320`). That theorem models the single-lane
coprocessor; `sem_vm` runs the lane-batched `SimdBinExtMulCo`. -/
theorem field_rows_rejected (src : SemSrc) (w : Nat → BitVec 64) (m : Nat) (hm : (compile src).bx.length ≤ 2 ^ m)
    (hn : (compile src).nslot ≠ 0) (hbad : ¬ (compile src).FieldSat w)
    (P_outer : List BinExt320 → List BinExt320 → Dsig.Piop.UniPoly BinExt320)
    (P_finals : List BinExt320 → List BinExt320 → (BinExt320 × BinExt320 × BinExt320))
    (P_inner : List BinExt320 → List BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → Dsig.Piop.UniPoly BinExt320) :
    ((Dsig.Piop.Twist.tuples BinExt320.elems (2 * m + 1 + 2 * (9 + (compile src).slotVars))).filter
      (PanZk.Zkvm.BinExtRecursion.binExtMulProtocolAccepts (fieldRows (compile src)) m (compile src).slotVars
        (laneSlots w src.slotBase) P_outer P_finals P_inner)).length * 2 ^ 320 ≤
      (4 * m + 3 * (compile src).slotVars + 29) * (2 ^ 320) ^ (2 * m + 1 + 2 * (9 + (compile src).slotVars)) := by
  apply PanZk.Zkvm.BinExtRecursion.binExtMul_end_to_end_sound_binExt320 _ m _ (fieldRows_valid src m)
  by_cases hrows : ∀ row ∈ (compile src).bx, evalLin (laneSlots w src.slotBase) row.a * evalLin (laneSlots w src.slotBase) row.b +
      evalLin (laneSlots w src.slotBase) row.c = 0
  · right
    have : ¬ ∀ s < (compile src).blockSlots, TailZero (laneSlots w src.slotBase s) := fun ht => hbad ⟨hrows, ht⟩
    simp only [CompiledSemRegion.blockSlots, hn, ite_false, Classical.not_forall] at this
    obtain ⟨s, hs, ht⟩ := this
    exact ⟨s, hs, ht⟩
  · left
    simp only [Classical.not_forall] at hrows
    obtain ⟨row, hrow, hne⟩ := hrows
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    refine ⟨i, Nat.lt_of_lt_of_le hi hm, ?_⟩
    simp only [fieldRows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hne

/-! ## 5. The books: what an accepted trace means -/

open PanZk.Zkvm.ExecLookup (Lane Derives exec_lookup_derives)

/-- An activation record `(region, arg0, arg1, fuel_in, ret0, fuel_out, status)`. -/
structure SRec where
  region : BitVec 64
  arg0 : BitVec 64
  arg1 : BitVec 64
  fuelIn : BitVec 64
  ret : BitVec 64
  fuelOut : BitVec 64
  status : BitVec 64
  /-- The carried inputs (none for a region without them). -/
  carry : List (BitVec 64)
  deriving DecidableEq, Repr

/-- The record held by the words `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status, carry..)`. -/
def recOfVals (vs : List (BitVec 64)) : SRec :=
  ⟨vs.getD 1 0#64, vs.getD 2 0#64, vs.getD 3 0#64, vs.getD 4 0#64, vs.getD 5 0#64, vs.getD 6 0#64, vs.getD 7 0#64,
    vs.drop 8⟩

/-- The record a logged call or static read names: the callee's, or the read lane's. -/
def callRec (qr : Query × Reply) : Option SRec :=
  match qr.1 with
  | .call k a0 a1 f cs => some ⟨k, a0, a1, f, qr.2.getD 0 0#64, qr.2.getD 1 0#64, qr.2.getD 2 0#64, cs⟩
  | .look k a0 a1 cs => some ⟨k, a0, a1, qr.2.getD 0 0#64, qr.2.getD 1 0#64, qr.2.getD 2 0#64, qr.2.getD 3 0#64, cs⟩
  | .peek k => some ⟨k, qr.2.getD 0 0#64, qr.2.getD 1 0#64, qr.2.getD 2 0#64, qr.2.getD 3 0#64, qr.2.getD 4 0#64,
      qr.2.getD 5 0#64, qr.2.drop 6⟩
  | _ => none

/-- A reply the heap and the sponge allow: a read returns the cell's pair, an allocation a pointer
`p` whose cells `p ^ i` hold the pairs written, a hash the `nout` output words the sponge allows on
its inputs. Calls and static reads are answered by records (`Runs`). -/
def ReplyOk (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) :
    Query × Reply → Prop
  | (.read cell, r) => r = [(heap cell).1, (heap cell).2]
  | (.alloc cells, r) => ∃ p, r = [p] ∧ ∀ (i : Nat) (c : BitVec 64 × BitVec 64), cells[i]? = some c →
      heap (p ^^^ BitVec.ofNat 64 i) = c
  | (.hash ins nout, r) => r.length = nout ∧ sponge (ins ++ r)
  | (.call .., _) => True
  | (.look .., _) => True
  | (.peek .., _) => True
  | (.table tbl k, r) => ∃ j < tbl.length, k = BitVec.ofNat 64 j ∧ r = tbl.getD j []
  | (.block c ins, r) => ∃ v, c.Sat v ∧ (∀ i < c.inputWords, v i = ins.getD i 0#64) ∧
      r = (List.range c.outputWords).map fun j => v (c.outputOffset + j)

/-- A reply of four words is its four words. -/
theorem reply_eq_four {r : Reply} (h : r.length = 4) :
    r = [r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, r.getD 3 0#64] := by
  match r, h with
  | [_, _, _, _], _ => rfl

/-- **A one-block hash reply that `ReplyOk` allows** is four words the sponge allows after the
inputs: the region's four output words (`hashOp` reads `getD 0..3`) are the reply itself. -/
theorem replyOk_hash4 {heap : BitVec 64 → BitVec 64 × BitVec 64} {sponge : List (BitVec 64) → Prop}
    {ins r : List (BitVec 64)} (h : ReplyOk heap sponge (.hash ins 4, r)) :
    sponge (ins ++ [r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64, r.getD 3 0#64]) := by
  obtain ⟨hl, hs⟩ := h
  rwa [← reply_eq_four hl]

/-- **A region of a book runs.** Record `r` is a run of the book's region named by `r.region`
on `(arg0, arg1, fuel_in)` and its carried inputs: for some replies, the evaluator returns `r`'s
`ret0`, `fuel_out` and `status`, its call queries are answered by `calls` in order, and every other
query by the heap and the sponge. -/
def Runs (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (r : SRec) (calls : List SRec) : Prop :=
  ∃ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = r.region ∧ r.carry.length = src.ncarry ∧ ∃ rs : List Reply,
    (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).ret = r.ret ∧
    (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).fuelOut = r.fuelOut ∧
    (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).status = r.status ∧
    (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log.filterMap callRec = calls ∧
    ∀ q ∈ (evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs).log, ReplyOk heap sponge q

/-- **The big-step semantics of a book** over a heap and a sponge: a record derives when its
region runs with calls that derive (a finite derivation). An allocation may return any cell that
holds its pairs, so this is a relation, not a function. -/
def BookSem (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) :
    SRec → Prop :=
  Derives (Runs b heap sponge)

/-- The order the records of a derivation descend in: a call names a lane with less fuel at its
start and at least as much at its end, a static read a lane that ended with more fuel than its
reader. -/
def derivMeasure (r : SRec) : Nat := (2 ^ 64 - r.fuelOut.toNat) * 2 ^ 64 + r.fuelIn.toNat

/-- The calls of a lane: the records its enabled exec ports read, in order. -/
def laneCalls (r : CompiledSemRegion) (w : Nat → BitVec 64) : List SRec :=
  (r.execPorts.filter (fun p => (w p.en).getLsbD 0)).map (fun p => recOfVals (p.vals.map w))

theorem getD_take_drop {α : Type} (l : List α) (d : α) (a k i : Nat) (h : i < k) :
    ((l.drop a).take k).getD i d = l.getD (a + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, h]

/-- The logged calls are the enabled exec ports' records. -/
theorem calls_of_ports (w : Nat → BitVec 64) :
    ∀ effs : List Effect, (∀ cp, Effect.call cp ∈ effs → IsMaskV (w cp.en)) →
      (∀ lp, Effect.look lp ∈ effs → IsMaskV (w lp.en)) →
      (effs.filterMap (portQR w)).filterMap callRec =
        ((effs.flatMap Effect.execPorts).filter (fun p => (w p.en).getLsbD 0)).map (fun p => recOfVals (p.vals.map w))
  | [], _, _ => rfl
  | e :: effs, h, hl => by
    have ih := calls_of_ports w effs (fun cp hc => h cp (List.mem_cons_of_mem _ hc))
      (fun lp hc => hl lp (List.mem_cons_of_mem _ hc))
    cases e with
    | call cp =>
      rcases h cp List.mem_cons_self with h0 | h1
      · simp [portQR, h0, Effect.execPorts, ih]
      · simp [portQR, h1, Effect.execPorts, callRec, recOfVals, CallPort.vals, ih]
    | read en a f s =>
      by_cases hc : w en = BitVec.allOnes 64
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte, callRec]
        simpa [Effect.execPorts] using ih
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte]
        simpa [Effect.execPorts] using ih
    | alloc en ptr cells =>
      by_cases hc : w en = BitVec.allOnes 64
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte, callRec]
        simpa [Effect.execPorts] using ih
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte]
        simpa [Effect.execPorts] using ih
    | hash en ins outs =>
      by_cases hc : w en = BitVec.allOnes 64
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte, callRec]
        simpa [Effect.execPorts] using ih
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte]
        simpa [Effect.execPorts] using ih
    | mul a b lo hi => simp [List.filterMap_cons, portQR, Effect.execPorts, ih]
    | field _ _ => simp [List.filterMap_cons, portQR, Effect.execPorts, ih]
    | hashAl ins outs => simp [List.filterMap_cons, portQR, callRec, Effect.execPorts, ih]
    | look lp =>
      rcases hl lp List.mem_cons_self with h0 | h1
      · simp [portQR, h0, Effect.execPorts, ih]
      · cases hkd : lp.keyed
        · simp [portQR, h1, hkd, Effect.execPorts, callRec, recOfVals, LookPort.portVals, ih]
        · simp [portQR, h1, hkd, Effect.execPorts, callRec, recOfVals, LookPort.portVals, ih,
            getD_take_drop]
    | tread tp =>
      by_cases hc : w tp.en = BitVec.allOnes 64
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte, callRec]
        simpa [Effect.execPorts] using ih
      · simp only [List.filterMap_cons, portQR, hc, ↓reduceIte]
        simpa [Effect.execPorts] using ih
    | block c ins outs => simp [List.filterMap_cons, portQR, callRec, Effect.execPorts, ih]

/-- Every logged query's reply is one the heap and the sponge allow, when every enabled arena port
reads the heap and every enabled hash port is a sponge instance. -/
theorem log_ok (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (compile src).circuit.Sat w) (hen : w wEn = BitVec.allOnes 64) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (hArena : ∀ p ∈ (compile src).arenaPorts, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(heap (w a)).1, (heap (w a)).2])
    (hHash : ∀ p ∈ (compile src).hashPorts, (w p.en).getLsbD 0 = true → sponge (p.vals.map w))
    (hTable : ∀ tp, Effect.tread tp ∈ (compile src).effects → (w tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, w tp.key = BitVec.ofNat 64 j ∧ tp.vals.map w = tp.tbl.getD j []) :
    ∀ q ∈ (compile src).effects.filterMap (portQR w), ReplyOk heap sponge q := by
  have hcells := (compile_ports_sound src h1 h64 w hsat).2
  intro q hq
  obtain ⟨e, he, hqe⟩ := List.mem_filterMap.mp hq
  have hall : (BitVec.allOnes 64 : BitVec 64).getLsbD 0 = true := by decide
  cases e with
  | call cp =>
    simp only [portQR] at hqe; split at hqe
    · cases hqe; trivial
    · cases hqe
  | read en a f s =>
    simp only [portQR] at hqe; split at hqe
    · rename_i hc; cases hqe
      obtain ⟨a', ha', hv⟩ := hArena _ (mem_arenaPorts.mpr (Or.inl ⟨_, _, _, _, he, rfl⟩)) (by rw [hc]; exact hall)
      cases ha'
      simpa [ReplyOk] using hv
    · cases hqe
  | alloc en ptr cells =>
    simp only [portQR] at hqe; split at hqe
    · rename_i hc; cases hqe
      refine ⟨w ptr, rfl, fun i c hic => ?_⟩
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hic
      obtain ⟨cell, hcell, rfl⟩ := hic
      have hmem : cell ∈ cells := List.mem_of_getElem? hcell
      obtain ⟨a', ha', hv⟩ := hArena _ (mem_arenaPorts.mpr (Or.inr ⟨_, _, _, _, he, hmem, rfl⟩)) (by rw [hc]; exact hall)
      cases ha'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
      rw [← hcells _ _ _ he i cell hcell, Prod.ext_iff]
      exact ⟨hv.1.symm, hv.2.symm⟩
    · cases hqe
  | hash en ins outs =>
    simp only [portQR] at hqe; split at hqe
    · rename_i hc; cases hqe
      have := hHash _ (mem_hashPorts.mpr (Or.inl ⟨_, _, _, he, rfl⟩)) (by rw [hc]; exact hall)
      simpa [ReplyOk] using this
    · cases hqe
  | mul a b lo hi => simp [portQR] at hqe
  | field _ _ => simp [portQR] at hqe
  | look lp =>
    simp only [portQR] at hqe; split at hqe
    · split at hqe <;> (cases hqe; trivial)
    · cases hqe
  | tread tp =>
    simp only [portQR] at hqe; split at hqe
    · rename_i hc; cases hqe
      exact hTable tp he (by rw [hc]; exact hall)
    · cases hqe
  | hashAl ins outs =>
    simp only [portQR] at hqe
    cases hqe
    have := hHash _ (mem_hashPorts.mpr (Or.inr ⟨_, _, he, rfl⟩)) (by rw [hen]; exact hall)
    simpa [ReplyOk] using this
  | block c ins outs =>
    simp only [portQR] at hqe
    cases hqe
    obtain ⟨v, hv, hin, hout⟩ := compile_effOk src h1 h64 w hsat _ he
    exact ⟨v, hv, hin, hout⟩

/-- **A logged block's reply is its circuit's.** Whatever the region, a hosted circuit's
`(query, reply)` in a satisfying lane's log is one its circuit allows: no link and no hypothesis,
the lane's own rows hold the renamed circuit. -/
theorem log_block_ok (src : SemSrc) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (compile src).circuit.Sat w) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (c : WordCircuit) (ins : List (BitVec 64)) (r : Reply)
    (hq : (Query.block c ins, r) ∈ (compile src).effects.filterMap (portQR w)) :
    ReplyOk heap sponge (.block c ins, r) := by
  obtain ⟨e, he, hqe⟩ := List.mem_filterMap.mp hq
  cases e with
  | block c' ins' outs =>
    simp only [portQR, Option.some.injEq, Prod.mk.injEq, Query.block.injEq] at hqe
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hqe
    obtain ⟨v, hv, hin, hout⟩ := compile_effOk src h1 h64 w hsat _ he
    exact ⟨v, hv, hin, hout⟩
  | call _ => simp only [portQR] at hqe; split at hqe <;> simp at hqe
  | read _ _ _ _ => simp only [portQR] at hqe; split at hqe <;> simp at hqe
  | alloc _ _ _ => simp only [portQR] at hqe; split at hqe <;> simp at hqe
  | hash _ _ _ => simp only [portQR] at hqe; split at hqe <;> simp at hqe
  | mul _ _ _ _ => simp [portQR] at hqe
  | field _ _ => simp [portQR] at hqe
  | hashAl _ _ => simp [portQR] at hqe
  | look _ => simp only [portQR] at hqe; split at hqe <;> (try split at hqe) <;> simp at hqe
  | tread _ => simp only [portQR] at hqe; split at hqe <;> simp at hqe

/-- The words of a lane's record. -/
theorem recOfVals_record (r : CompiledSemRegion) (w : Nat → BitVec 64) :
    recOfVals (r.record.map w) =
      ⟨w wRegion, w wArg0, w wArg1, w wFuelIn, w r.ret0Word, w r.fuelOutWord, w r.statusWord,
        (List.range r.src.ncarry).map fun i => w (wCarry i)⟩ := by
  simp [recOfVals, CompiledSemRegion.record, List.map_map, Function.comp_def]

/-- **An enabled lane of a compiled book region runs.** -/
theorem lane_runs (b : SemBook) (src : SemSrc) (hsrc : src ∈ b.srcs) (h1 : 1 ≤ src.cost) (h64 : src.cost < 2 ^ 64)
    (w : Nat → BitVec 64) (hsat : (compile src).circuit.Sat w) (hfield : (compile src).FieldSat w)
    (hen : w wEn = BitVec.allOnes 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (hArena : ∀ p ∈ (compile src).arenaPorts, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(heap (w a)).1, (heap (w a)).2])
    (hHash : ∀ p ∈ (compile src).hashPorts, (w p.en).getLsbD 0 = true → sponge (p.vals.map w))
    (hTable : ∀ tp, Effect.tread tp ∈ (compile src).effects → (w tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, w tp.key = BitVec.ofNat 64 j ∧ tp.vals.map w = tp.tbl.getD j []) :
    Runs b heap sponge (recOfVals ((compile src).record.map w)) (laneCalls (compile src) w) := by
  have href := compile_refines src h1 h64 w hsat hfield hen
  obtain ⟨hmono, _⟩ := fold_sim2 w src.slotBase hen src.ops (initSt src.regionId src.cost src.ncarry, x0) (inv_init _ _ _ h1 h64)
  obtain ⟨_, hs, hg, _⟩ := compile_inv src h1 h64 w hsat
  have hpre : RowsSat (preambleRows src.regionId src.cost) w :=
    fun r h => hs r (hg.rows r (hmono.1.1 r h))
  have hreg := (preamble_rows_sound src.regionId src.cost h64 w hpre).2.1
  have hmask : ∀ cp, Effect.call cp ∈ (compile src).effects → IsMaskV (w cp.en) :=
    fun cp hc => (compile_effOk src h1 h64 w hsat _ hc).1.1
  have hmaskL : ∀ lp, Effect.look lp ∈ (compile src).effects → IsMaskV (w lp.en) :=
    fun lp hc => (compile_effOk src h1 h64 w hsat _ hc).1.1
  rw [recOfVals_record]
  have hc : (List.range (compile src).src.ncarry).map (fun i => w (wCarry i)) = carryOf src w := rfl
  refine ⟨src, hsrc, hreg.symm, by simp [compile], ((compile src).effects.filterMap (portQR w)).map Prod.snd, ?_⟩
  simp only [hc, href, true_and]
  exact ⟨calls_of_ports w _ hmask hmaskL, log_ok src h1 h64 w hsat hen heap sponge hArena hHash hTable⟩

/-- **Soundness of an accepted `sem_vm` trace.** Take the lanes of a book's regions, each an
assignment satisfying its region's compiled circuit. Assume what the three pointer links and the
sponge give: every enabled exec port's words are some lane's record (`hExec`), every enabled arena
port reads the cell of one heap (`hArena`), and every enabled hash port is an instance the sponge
allows (`hHash`). Then every enabled lane's record is in the big-step semantics of the book. -/
theorem book_sound (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j []) :
    ∀ l ∈ lanes, l.2 wEn = BitVec.allOnes 64 →
      BookSem b heap sponge (recOfVals ((compile l.1).record.map l.2)) := by
  let G : SemSrc × (Nat → BitVec 64) → Lane SRec := fun l =>
    ⟨decide (l.2 wEn = BitVec.allOnes 64), recOfVals ((compile l.1).record.map l.2), laneCalls (compile l.1) l.2⟩
  have hall : (BitVec.allOnes 64 : BitVec 64).getLsbD 0 = true := by decide
  have key := exec_lookup_derives derivMeasure (Runs b heap sponge) (lanes.map G)
    (fun a ha hen => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      have hen' : l.2 wEn = BitVec.allOnes 64 := by simpa [G] using hen
      obtain ⟨hsrc, hsat, hfield⟩ := hSat l hl
      obtain ⟨c1, c64⟩ := hcost _ hsrc
      exact lane_runs b l.1 hsrc c1 c64 l.2 hsat hfield hen' heap sponge (hArena l hl) (hHash l hl) (hTable l hl))
    (fun a ha hen c hc => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hsrc, hsat, _⟩ := hSat l hl
      obtain ⟨c1, c64⟩ := hcost _ hsrc
      simp only [G, laneCalls, List.mem_map, List.mem_filter] at hc
      obtain ⟨p, ⟨hp, hpen⟩, rfl⟩ := hc
      have hfi := (l.2 wFuelIn).isLt
      have hfo := (l.2 (compile l.1).fuelOutWord).isLt
      rcases mem_execPorts.mp hp with ⟨cp, hcp, rfl⟩ | ⟨lp, hlp, rfl⟩
      · have hin := compile_calls_fuel_strict l.1 c1 c64 l.2 hsat cp hcp hpen
        have hout := (compile_fuel_out l.1 c1 c64 l.2 hsat).1 cp hcp hpen
        have h2 := (l.2 cp.fuelOut).isLt
        simp only [G]
        rw [recOfVals_record]
        simp [derivMeasure, recOfVals, CallPort.vals]
        omega
      · have hout := (compile_fuel_out l.1 c1 c64 l.2 hsat).2 lp hlp hpen
        have h2 := (((lp.vals.map l.2).getD 2 0#64)).isLt
        have h4 := (((lp.vals.map l.2).getD 4 0#64)).isLt
        simp only [G]
        rw [recOfVals_record]
        simp only [derivMeasure, recOfVals, LookPort.portVals, List.map_cons, List.map_append, List.cons_append,
          List.nil_append, List.getD_cons_succ]
        omega)
    (fun a ha hen c hc => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hsrc, hsat, _⟩ := hSat l hl
      obtain ⟨c1, c64⟩ := hcost _ hsrc
      simp only [G, laneCalls, List.mem_map, List.mem_filter] at hc
      obtain ⟨p, ⟨hp, hpen⟩, rfl⟩ := hc
      obtain ⟨m, hm, hv⟩ := hExec l hl p hp hpen
      refine ⟨G m, List.mem_map.mpr ⟨m, hm, rfl⟩, ?_, by simp only [G, hv]⟩
      rcases mem_execPorts.mp hp with ⟨cp, hcp, rfl⟩ | ⟨lp, hlp, rfl⟩
      · have hon := (compile_call_en l.1 c1 c64 l.2 hsat).2 cp hcp hpen
        have h0 := congrArg (fun l => l.head?) hv
        simp [CompiledSemRegion.record, CallPort.vals] at h0
        simp [G, ← h0, hon.1]
      · have hon := compile_look_en l.1 c1 c64 l.2 hsat lp hlp hpen
        have h0 := congrArg (fun l => l.head?) hv
        simp [CompiledSemRegion.record, LookPort.portVals] at h0
        simp [G, ← h0, hon.1])
  intro l hl hen
  exact key (G l) (List.mem_map.mpr ⟨l, hl, rfl⟩) (by simp [G, hen])

/-- **The entry returns the big-step semantics.** If the entry's root call (its `en` pinned to
`!0` by the statement) reads the record of a lane, that record, the entry's
`(region, arg0, arg1, fuel_in, ret0, fuel_out, status)`, is in the book's semantics. -/
theorem entry_sound (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64) (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, entryRecord.map we = (compile m.1).record.map m.2) :
    BookSem b heap sponge (recOfVals (entryRecord.map we)) := by
  obtain ⟨m, hm, hv⟩ := hRoot
  have h0 := congrArg (fun l => l.head?) hv
  simp [entryRecord, CompiledSemRegion.record, hwe] at h0
  rw [hv]
  exact book_sound b hcost heap sponge lanes hSat hExec hArena hHash hTable m hm h0.symm

/-- **The seven books.** `book_sound` with the cost hypothesis discharged. -/
theorem books_sound (b : SemBook) (hb : b ∈ allSemBooks)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j []) :
    ∀ l ∈ lanes, l.2 wEn = BitVec.allOnes 64 →
      BookSem b heap sponge (recOfVals ((compile l.1).record.map l.2)) :=
  book_sound b (allSemBooks_costs b hb) heap sponge lanes hSat hExec hArena hHash hTable

/-! ## 5b. Port kinds: each check gives its share of `book_sound`'s hypotheses

`book_sound` takes `hExec` and `hHash` about every exec and hash port. A port's kind is fixed by the
program (`SemReg`'s `execPorts_kinds`, `hashPorts_kinds`): a lookup is certified by a pointer link
(`PointerLinkCo`), an adjacent call by the shift check (`AdjacentLinkCo`; protocol model
`PortChecks.group_check_sound`, a host with `σ u = u + 1`), an aligned hash by the aligned check against a companion table
(`AlignedLinkCo`; `PortChecks.aligned_link_sound`) whose entries the companion's coprocessor
proves to be sponge instances. The lanes are laid out in tables, one per region, in the order
the prover commits them. -/

/-- The lanes of regions laid out in tables: table `t` holds the lanes of region `t.1` in order. -/
def tableLanes (tabs : List (SemSrc × List (Nat → BitVec 64))) : List (SemSrc × (Nat → BitVec 64)) :=
  tabs.flatMap fun t => t.2.map fun w => (t.1, w)

theorem mem_tableLanes {tabs : List (SemSrc × List (Nat → BitVec 64))} {l : SemSrc × (Nat → BitVec 64)} :
    l ∈ tableLanes tabs ↔ ∃ t ∈ tabs, ∃ (i : Nat) (hi : i < t.2.length), l = (t.1, t.2[i]) := by
  unfold tableLanes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨t, ht, i, hi, rfl⟩
  · rintro ⟨t, ht, i, hi, rfl⟩
    exact ⟨t, ht, List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩⟩

/-- **What the shift check certifies**: in every table, an enabled adjacent port of lane `i` holds
the record of lane `i + 1`, which exists. -/
def AdjFact (tabs : List (SemSrc × List (Nat → BitVec 64))) : Prop :=
  ∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length), ∀ p ∈ (compile t.1).adjPorts, (t.2[i] p.en).getLsbD 0 = true →
    ∃ hj : i + 1 < t.2.length, p.vals.map t.2[i] = (compile t.1).record.map t.2[i + 1]

/-- **What the static links certify**: in every table,
1. every enabled static read of row `i` holds the record of row `pos.rowOf i` (`i + s`, or fixed
   row `r`) of its source region's table, which exists; and
2. every enabled row-0 anchored call (`CallPort.row0 = some target`, `adj = false`) holds the
   record of physical row `0` of region `target`'s table, which exists. -/
def StaticFact (tabs : List (SemSrc × List (Nat → BitVec 64))) : Prop :=
  (∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length), ∀ lp, Effect.look lp ∈ (compile t.1).effects →
    (t.2[i] lp.en).getLsbD 0 = true →
    ∃ t' ∈ tabs, t'.1.regionId = lp.src ∧ ∃ hj : lp.pos.rowOf i < t'.2.length,
      lp.portVals.map t.2[i] = (compile t'.1).record.map t'.2[lp.pos.rowOf i]) ∧
  (∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length), ∀ cp target, Effect.call cp ∈ (compile t.1).effects →
    cp.adj = false → cp.row0 = some target → (t.2[i] cp.en).getLsbD 0 = true →
    ∃ t' ∈ tabs, t'.1.regionId = target ∧ ∃ hj : 0 < t'.2.length,
      cp.vals.map t.2[i] = (compile t'.1).record.map t'.2[0])

/-- **What the static links against public tables certify** (`dsig_slab::adjacent_link`, a
`RecordSource::Public` source): an enabled table read in row `i` of its region's table holds the
record of row `tp.pos.rowOf i` of the table, which exists. The record is a constant (`tableRec`:
`!0`, the row's index, its words), so this names one row, not "some lane": the table has no free
inputs. -/
def TableFact (tabs : List (SemSrc × List (Nat → BitVec 64))) : Prop :=
  ∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length), ∀ tp, Effect.tread tp ∈ (compile t.1).effects →
    (t.2[i] tp.en).getLsbD 0 = true →
    tp.pos.rowOf i < tp.tbl.length ∧ tp.portVals.map t.2[i] = tableRec tp.tbl (tp.pos.rowOf i)

/-- An aligned port of a permutation: 25 input and 25 output words (`SP.perm`). -/
def isPerm (p : Port) : Prop := p.vals.length = 50

instance (p : Port) : Decidable (isPerm p) := inferInstanceAs (Decidable (p.vals.length = 50))

/-- **What the aligned checks certify.** A permutation port is proved where its words are
(`dsig_slab::keccak_in_place::KeccakInPlaceCo`: the GKR's instance table is the hosts' port words,
`PortChecks.mle_blocks`), so every lane's port words are an instance. A sponge port has a companion
`comp src p`: every entry is a sponge instance (the companion's coprocessor), and lane `i`'s port
words are entry `i` (the aligned check). -/
def AlignedFact (sponge : List (BitVec 64) → Prop) (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (comp : SemSrc → Port → Nat → List (BitVec 64)) : Prop :=
  (∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length), ∀ p ∈ (compile t.1).alignedPorts, isPerm p →
    sponge (p.vals.map t.2[i])) ∧
  (∀ t ∈ tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length → sponge (comp t.1 p i)) ∧
  ∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length), ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p →
    p.vals.map t.2[i] = comp t.1 p i

/-- **The shift check gives `hExec` on the adjacent ports.** -/
theorem adjacent_gives_hExec (tabs : List (SemSrc × List (Nat → BitVec 64))) (h : AdjFact tabs) :
    ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).adjPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ tableLanes tabs, p.vals.map l.2 = (compile m.1).record.map m.2 := by
  intro l hl p hp hen
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  obtain ⟨hj, hv⟩ := h t ht i hi p hp hen
  exact ⟨(t.1, t.2[i + 1]), mem_tableLanes.mpr ⟨t, ht, i + 1, hj, rfl⟩, hv⟩

/-- **The static links give `hExec` on static reads and row-0 calls.** -/
theorem static_gives_hExec (tabs : List (SemSrc × List (Nat → BitVec 64))) (h : StaticFact tabs) :
    ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).staticPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ tableLanes tabs, p.vals.map l.2 = (compile m.1).record.map m.2 := by
  intro l hl p hp hen
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  rcases mem_staticPorts.mp hp with ⟨lp, hlp, rfl⟩ | ⟨cp, target, hcp, ha, hr, rfl⟩
  · obtain ⟨t', ht', _, hj, hv⟩ := h.1 t ht i hi lp hlp hen
    exact ⟨(t'.1, t'.2[lp.pos.rowOf i]), mem_tableLanes.mpr ⟨t', ht', _, hj, rfl⟩, hv⟩
  · obtain ⟨t', ht', _, hj, hv⟩ := h.2 t ht i hi cp target hcp ha hr hen
    exact ⟨(t'.1, t'.2[0]), mem_tableLanes.mpr ⟨t', ht', 0, hj, rfl⟩, hv⟩

/-- **The table links give `book_sound`'s `hTable`**: an enabled read's key is the index of the
row it holds, so its words are the row its key names. -/
theorem table_gives_hTable (tabs : List (SemSrc × List (Nat → BitVec 64))) (h : TableFact tabs) :
    ∀ l ∈ tableLanes tabs, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [] := by
  intro l hl tp htp hen
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  obtain ⟨hj, hv⟩ := h t ht i hi tp htp hen
  simp only [TablePort.portVals, tableRec, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq] at hv
  exact ⟨_, hj, hv.2.1, hv.2.2⟩

/-- Whether an effect is a table read. -/
def Effect.isTread : Effect → Bool
  | .tread _ => true
  | _ => false

/-- `hTable` holds of lanes whose regions read no table. -/
theorem hTable_none (lanes : List (SemSrc × (Nat → BitVec 64)))
    (h : ∀ l ∈ lanes, (compile l.1).effects.all (fun e => !Effect.isTread e) = true) :
    ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [] := by
  intro l hl tp htp _
  have := List.all_eq_true.mp (h l hl) _ htp
  simp [Effect.isTread] at this

/-- `TableFact` holds of tables whose regions read no table. -/
theorem tableFact_none (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (h : ∀ t ∈ tabs, (compile t.1).effects.all (fun e => !Effect.isTread e) = true) : TableFact tabs := by
  intro t ht i hi tp htp _
  have := List.all_eq_true.mp (h t ht) _ htp
  simp [Effect.isTread] at this

/-- **The aligned check gives `hHash` on the aligned ports.** -/
theorem aligned_gives_hHash (sponge : List (BitVec 64) → Prop) (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (comp : SemSrc → Port → Nat → List (BitVec 64)) (h : AlignedFact sponge tabs comp) :
    ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).alignedPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2) := by
  intro l hl p hp _
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  by_cases hperm : isPerm p
  · exact h.1 t ht i hi p hp hperm
  · rw [h.2.2 t ht i hi p hp hperm]
    exact h.2.1 t ht p hp hperm i hi

/-- `hExec` from its three kinds. -/
theorem hExec_of_kinds (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hLook : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).lookupExecPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hAdj : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).adjPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hStatic : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).staticPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2) :
    ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2 := by
  intro l hl p hp hen
  rcases (execPorts_kinds _ p).mp hp with h | h | h
  · exact hLook l hl p h hen
  · exact hAdj l hl p h hen
  · exact hStatic l hl p h hen

/-- `hHash` from its two kinds. -/
theorem hHash_of_kinds (sponge : List (BitVec 64) → Prop) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hLook : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).lookupHashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hAl : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).alignedPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2)) :
    ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2) := by
  intro l hl p hp hen
  rcases (hashPorts_kinds _ p).mp hp with h | h
  · exact hLook l hl p h hen
  · exact hAl l hl p h hen

/-- **`book_sound` with every port certified by its kind's check.** The lookups (`hLook`, `hArena`,
`hLookHash`), the shift check (`AdjFact`), the static links (`StaticFact`) and the aligned check with its companions
(`AlignedFact`) and the table links (`TableFact`) together give `book_sound`'s hypotheses. -/
theorem book_sound_ports (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (tabs : List (SemSrc × List (Nat → BitVec 64))) (comp : SemSrc → Port → Nat → List (BitVec 64))
    (hSat : ∀ l ∈ tableLanes tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hLook : ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).lookupExecPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ tableLanes tabs, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hAdj : AdjFact tabs) (hStatic : StaticFact tabs)
    (hArena : ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hLookHash : ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).lookupHashPorts, (l.2 p.en).getLsbD 0 = true →
      sponge (p.vals.map l.2))
    (hAl : AlignedFact sponge tabs comp) (hTab : TableFact tabs) :
    ∀ l ∈ tableLanes tabs, l.2 wEn = BitVec.allOnes 64 →
      BookSem b heap sponge (recOfVals ((compile l.1).record.map l.2)) :=
  book_sound b hcost heap sponge (tableLanes tabs) hSat
    (hExec_of_kinds _ hLook (adjacent_gives_hExec tabs hAdj) (static_gives_hExec tabs hStatic)) hArena
    (hHash_of_kinds sponge _ hLookHash (aligned_gives_hHash sponge tabs comp hAl)) (table_gives_hTable tabs hTab)

/-- **Tooth: an adjacent port enabled at the last row is refused.** No lane follows it, so no
assignment of the table meets `AdjFact`. -/
theorem tooth_adjacent_last_row (src : SemSrc) (ws : List (Nat → BitVec 64)) (p : Port) (hp : p ∈ (compile src).adjPorts)
    (hne : ws ≠ []) (hen : ((ws.getLast hne) p.en).getLsbD 0 = true) : ¬ AdjFact [(src, ws)] := by
  intro h
  have hlen : ws.length - 1 < ws.length := by
    have : 0 < ws.length := by
      cases ws with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    omega
  have hlast : ws[ws.length - 1] = ws.getLast hne := (List.getLast_eq_getElem hne).symm
  obtain ⟨hj, _⟩ := h (src, ws) List.mem_cons_self (ws.length - 1) hlen p hp (by simpa [hlast] using hen)
  simp at hj
  omega

/-- **Tooth: a chain whose second row disagrees with the first row's port is refused.** -/
theorem tooth_adjacent_second_row (src : SemSrc) (w0 w1 : Nat → BitVec 64) (p : Port) (hp : p ∈ (compile src).adjPorts)
    (hen : (w0 p.en).getLsbD 0 = true) (hne : p.vals.map w0 ≠ (compile src).record.map w1) : ¬ AdjFact [(src, [w0, w1])] := by
  intro h
  obtain ⟨_, hv⟩ := h (src, [w0, w1]) List.mem_cons_self 0 (by simp) p hp (by simpa using hen)
  exact hne (by simpa using hv)

/-- **Tooth: a sponge row whose instance belongs to another row is refused.** If row `0`'s aligned
sponge port words are not entry `0` of the companion, `AlignedFact` fails, whatever entry `1` holds. -/
theorem tooth_aligned_other_row (sponge : List (BitVec 64) → Prop) (src : SemSrc) (w0 w1 : Nat → BitVec 64)
    (comp : SemSrc → Port → Nat → List (BitVec 64)) (p : Port) (hp : p ∈ (compile src).alignedPorts)
    (hsp : ¬ isPerm p) (hne : p.vals.map w0 ≠ comp src p 0) : ¬ AlignedFact sponge [(src, [w0, w1])] comp := by
  intro h
  exact hne (by simpa using h.2.2 (src, [w0, w1]) List.mem_cons_self 0 (by simp) p hp hsp)

/-- **Tooth: a permutation row whose words are not an instance is refused**, whatever the other
rows and the companions hold: there is no companion to point elsewhere. -/
theorem tooth_perm_not_instance (sponge : List (BitVec 64) → Prop) (src : SemSrc) (ws : List (Nat → BitVec 64))
    (comp : SemSrc → Port → Nat → List (BitVec 64)) (p : Port) (hp : p ∈ (compile src).alignedPorts)
    (hperm : isPerm p) (i : Nat) (hi : i < ws.length) (hbad : ¬ sponge (p.vals.map ws[i])) :
    ¬ AlignedFact sponge [(src, ws)] comp :=
  fun h => hbad (h.1 (src, ws) List.mem_cons_self i hi p hp hperm)

/-- **Tooth: a static read that does not hold its named row's record is refused.** With one table
per region, if row `i`'s enabled read of region `lp.src` (not the reader's own) does not hold the
record of row `lp.pos.rowOf i` of that region's table, or that row does not exist, `StaticFact`
fails, whatever the other rows hold. -/
theorem tooth_static_wrong_row (rsrc rdr : SemSrc) (ws vs : List (Nat → BitVec 64)) (lp : LookPort)
    (hlp : Effect.look lp ∈ (compile rdr).effects) (hrd : rdr.regionId ≠ lp.src)
    (i : Nat) (hi : i < vs.length) (hen : (vs[i] lp.en).getLsbD 0 = true)
    (hne : ∀ hj : lp.pos.rowOf i < ws.length,
      lp.portVals.map vs[i] ≠ (compile rsrc).record.map ws[lp.pos.rowOf i]) :
    ¬ StaticFact [(rsrc, ws), (rdr, vs)] := by
  intro h
  obtain ⟨t', ht', hid, hj, hv⟩ := h.1 (rdr, vs) (by simp) i hi lp hlp hen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl
  · exact hne hj hv
  · exact hrd hid

/-! ## 6. Teeth: the hypotheses are satisfiable, and the heap's is load-bearing -/

/-- Region 1: returns `arg0`. -/
def idSrc : SemSrc := SP.region 1 "id" 1 SP.arg0

/-- Region 0: calls region 1 on `(arg0, arg1)` and returns its answer. -/
def callerSrc : SemSrc := SP.region 0 "caller" 1 do
  let one ← SP.const 1#64
  SP.call one one 0 1

/-- Region 0: reads cell `arg0` and returns its first word. -/
def rdSrc : SemSrc := SP.region 0 "rd" 1 do
  let one ← SP.const 1#64
  let (f, _) ← SP.consRead one 0
  return f

def tinyBook : SemBook := ⟨"tiny", .keccak256, .retWord, [callerSrc, idSrc]⟩
def rdBook : SemBook := ⟨"rd", .keccak256, .retWord, [rdSrc]⟩

def wOf (l : List (BitVec 64)) : Nat → BitVec 64 := fun i => l.getD i 0#64

/-- The `id` lane on `(7, 0)` with fuel `4`: returns `7` with fuel `3`. -/
def wId : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 7#64, 0#64, 4#64, 1#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, 7#64]

/-- The `caller` lane on `(7, 0)` with fuel `5`: calls `id` with fuel `4`, which returns `(7, 3, 0)`. -/
def wCaller : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 7#64, 0#64, 5#64, 0#64, 0#64, BitVec.allOnes 64, 1#64, 4#64, 7#64, 3#64, 0#64, 3#64,
    0#64, BitVec.allOnes 64, 0#64, 3#64, 7#64]

/-- The `rd` lane on cell `42` with fuel `3`, its read answered `(999, 0)`. -/
def wRd : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 42#64, 0#64, 3#64, 0#64, 0#64, BitVec.allOnes 64, 999#64, 0#64, 0#64, 2#64, 999#64]

theorem tiny_lanes_sat :
    (compile callerSrc).circuit.Sat wCaller ∧ (compile idSrc).circuit.Sat wId ∧ (compile rdSrc).circuit.Sat wRd := by
  simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
  decide +kernel

/-- **`compile_refines` pins the outputs.** The `id` lane with `ret0 = 6` (its `arg0` is `7`) satisfies
no row set of its circuit. -/
theorem tooth_refines_rejects_wrong_ret :
    ¬ (compile idSrc).circuit.Sat
      (wOf [BitVec.allOnes 64, 7#64, 0#64, 4#64, 1#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, 6#64]) := by
  simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
  decide +kernel

/-- The `caller` lane's record. -/
theorem caller_record : recOfVals ((compile callerSrc).record.map wCaller) = ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ := by
  decide +kernel

/-- **`book_sound`'s hypotheses hold for a two-lane trace.** `caller` calls `id` with fuel `4`;
both lanes satisfy their circuits, the call port reads the `id` lane's record, and there are no
arena or hash ports. The caller's record `(0, 7, 0, 5, 7, 3, 0)` is in the book's semantics. -/
theorem tooth_book_sound_satisfiable :
    BookSem tinyBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ := by
  obtain ⟨hc, hi, _⟩ := tiny_lanes_sat
  have h := book_sound tinyBook (by decide) (fun _ => (0#64, 0#64)) (fun _ => True)
    [(callerSrc, wCaller), (idSrc, wId)]
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨by simp [tinyBook], hc, fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩
      · exact ⟨by simp [tinyBook], hi, fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide +kernel)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide +kernel)
    (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide +kernel)
    (hTable_none _ (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide +kernel))
    (callerSrc, wCaller) List.mem_cons_self rfl
  rw [caller_record] at h
  exact h

/-- **`book_sound_ports`' hypotheses hold for a two-lane trace** (`tooth_book_sound_satisfiable` with
the lanes in tables: the lookup call is certified by the lookup, and there is no adjacent or aligned
port, so `AdjFact` and `AlignedFact` hold). -/
theorem tooth_book_sound_ports_satisfiable :
    BookSem tinyBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ := by
  obtain ⟨hc, hi, _⟩ := tiny_lanes_sat
  have hadj : (compile callerSrc).adjPorts = [] ∧ (compile idSrc).adjPorts = [] := by decide +kernel
  have hal : (compile callerSrc).alignedPorts = [] ∧ (compile idSrc).alignedPorts = [] := by decide +kernel
  have hsp : (compile callerSrc).staticPorts = [] ∧ (compile idSrc).staticPorts = [] := by decide +kernel
  have hmem : ∀ l, l ∈ tableLanes [(callerSrc, [wCaller]), (idSrc, [wId])] → l = (callerSrc, wCaller) ∨ l = (idSrc, wId) := by
    intro l hl; simpa [tableLanes] using hl
  have h := book_sound_ports tinyBook (by decide) (fun _ => (0#64, 0#64)) (fun _ => True)
    [(callerSrc, [wCaller]), (idSrc, [wId])] (fun _ _ _ => [])
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl
      · exact ⟨by simp [tinyBook], hc, fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩
      · exact ⟨by simp [tinyBook], hi, fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl <;> decide +kernel)
    (by
      intro t ht i hi p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hadj.1] at hp; exact absurd hp (by simp)
      · rw [hadj.2] at hp; exact absurd hp (by simp))
    ⟨fun t ht i hi lp hlp => by
      have hm := mem_staticPorts.mpr (Or.inl ⟨lp, hlp, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hsp.1] at hm; exact absurd hm (by simp)
      · rw [hsp.2] at hm; exact absurd hm (by simp),
     fun t ht i hi cp target hcp ha hr => by
      have hm := mem_staticPorts.mpr (Or.inr ⟨cp, target, hcp, ha, hr, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hsp.1] at hm; exact absurd hm (by simp)
      · rw [hsp.2] at hm; exact absurd hm (by simp)⟩
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl <;> decide +kernel)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl <;> decide +kernel)
    ⟨fun t ht i hi p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hal.1] at hp; exact absurd hp (by simp)
      · rw [hal.2] at hp; exact absurd hp (by simp),
     fun t ht p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hal.1] at hp; exact absurd hp (by simp)
      · rw [hal.2] at hp; exact absurd hp (by simp),
     fun t ht i hi p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hal.1] at hp; exact absurd hp (by simp)
      · rw [hal.2] at hp; exact absurd hp (by simp)⟩
    (tableFact_none _ (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide +kernel))
    (callerSrc, wCaller) (by simp [tableLanes]) rfl
  rw [caller_record] at h
  exact h

/-! ### A trace with static reads enabled meets `book_sound_ports`' hypotheses -/

/-- The static read of an effect, if it is one. -/
def Effect.asLook : Effect → Option LookPort
  | .look lp => some lp
  | _ => none

/-- The row-0 anchored call of an effect, if it is one. -/
def Effect.asCallRow0 : Effect → Option (CallPort × Nat)
  | .call cp => if !cp.adj then cp.row0.map (cp, ·) else none
  | _ => none

/-- `StaticFact`'s obligation for one read of row `i` holding the words `w`. -/
def LookOk (tabs : List (SemSrc × List (Nat → BitVec 64))) (w : Nat → BitVec 64) (i : Nat) (lp : LookPort) : Prop :=
  (w lp.en).getLsbD 0 = true →
    ∃ t' ∈ tabs, t'.1.regionId = lp.src ∧ ∃ hj : lp.pos.rowOf i < t'.2.length,
      lp.portVals.map w = (compile t'.1).record.map t'.2[lp.pos.rowOf i]

/-- `StaticFact`'s obligation for one row-0 anchored call holding the words `w`. -/
def CallRow0Ok (tabs : List (SemSrc × List (Nat → BitVec 64))) (w : Nat → BitVec 64)
    (ct : CallPort × Nat) : Prop :=
  (w ct.1.en).getLsbD 0 = true →
    ∃ t' ∈ tabs, t'.1.regionId = ct.2 ∧ ∃ hj : 0 < t'.2.length,
      ct.1.vals.map w = (compile t'.1).record.map t'.2[0]

/-- `StaticFact` read by its reads and row-0 calls, a form the kernel decides on a concrete table. -/
theorem staticFact_of_lookOk (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (h : (∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length),
      ∀ lp ∈ (compile t.1).effects.filterMap Effect.asLook, LookOk tabs t.2[i] i lp) ∧
      (∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length),
      ∀ ct ∈ (compile t.1).effects.filterMap Effect.asCallRow0, CallRow0Ok tabs t.2[i] ct)) :
    StaticFact tabs :=
  ⟨fun t ht i hi lp hlp hen => h.1 t ht i hi lp (List.mem_filterMap.mpr ⟨_, hlp, rfl⟩) hen,
   fun t ht i hi cp target hcp ha hr hen =>
     h.2 t ht i hi (cp, target) (List.mem_filterMap.mpr ⟨_, hcp, by simp [Effect.asCallRow0, ha, hr]⟩) hen⟩

/-! ### One chain: where a read by position is a read by key

A read by position (`SOp.peek`) holds the record of whatever valid lane sits at its row, and a
second chain laid out after the first is as valid as the first (the outside review's forgery,
`docs/review/2026-12-12-astra/report-t2a-ports-reads.md` finding 1). On the table of every region
read by position the adjacent link runs its single-chain check (`dsig_slab::adjacent_link`,
`AdjacentHost::chain`; `PortChecks.chain_link_rejects`), which certifies `ChainAt`. With the shift
check's `AdjFact`, row `j` is then the `j`-th adjacent callee of row `0`. -/

theorem mem_adjPorts {r : CompiledSemRegion} {p : Port} :
    p ∈ r.adjPorts ↔ ∃ cp, Effect.call cp ∈ r.effects ∧ cp.adj = true ∧ p = ⟨cp.en, none, cp.vals⟩ := by
  simp only [CompiledSemRegion.adjPorts, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | call cp =>
      cases ha : cp.adj
      · simp [Effect.adjPorts, ha] at hp
      · simp only [Effect.adjPorts, ha, ite_true, List.mem_singleton] at hp
        exact ⟨cp, he, ha, hp⟩
    | _ => simp [Effect.adjPorts] at hp
  · rintro ⟨cp, he, ha, rfl⟩
    exact ⟨_, he, by simp [Effect.adjPorts, ha]⟩

/-- **What the single-chain check certifies** of a table: an enabled lane past the first follows a
lane with an enabled adjacent port. -/
def ChainAt (t : SemSrc × List (Nat → BitVec 64)) : Prop :=
  ∀ (i : Nat) (_ : i < t.2.length) (hn : i + 1 < t.2.length), (t.2[i + 1] wEn).getLsbD 0 = true →
    ∃ p ∈ (compile t.1).adjPorts, (t.2[i] p.en).getLsbD 0 = true

/-- The regions a book reads by position, with repeats. -/
def peeked (b : SemBook) : List Nat :=
  b.srcs.flatMap fun s => ((compile s).effects.filterMap Effect.asLook).filterMap fun lp =>
    if lp.keyed then none else some lp.src

/-- Regions performing cross-region unkeyed `StaticAt.shift` reads (their own physical row `u`
determines target row `u + s`, so they must be single-port chains anchored at row `0`). -/
def shiftReaders (b : SemBook) : List Nat :=
  b.srcs.filterMap fun s =>
    let hasCrossShift := ((compile s).effects.filterMap Effect.asLook).any fun lp =>
      !lp.keyed && lp.src != s.regionId && match lp.pos with | .shift _ => true | .row _ => false
    if hasCrossShift then some s.regionId else none

/-- Every region whose table must satisfy `ChainAt` (`AdjacentHost::chain`): every region read by
position plus every cross-region unkeyed shift reader. -/
def chainedRegions (b : SemBook) : List Nat :=
  peeked b ++ shiftReaders b

/-- Whether region `r` has its physical row `0` anchored by a `callRow0` call or keyed `.row 0`
static read from some region of `b`. -/
def hasRow0Anchor (b : SemBook) (r : Nat) : Bool :=
  b.srcs.any fun s =>
    ((compile s).effects.filterMap Effect.asCallRow0).any (fun ct => ct.2 == r) ||
    ((compile s).effects.filterMap Effect.asLook).any (fun lp => lp.keyed && lp.src == r && lp.pos == .row 0)

/-- **A read by position names a chain, and every cross-region shift reader is a chain**: mirrors
`SemVmProgram::check_static_reads` (`adj_ports.len() == 1`, aligning char-2 `1 + sum_p en_p` with
`ChainAt`). -/
def peeksChains (b : SemBook) : Bool :=
  (chainedRegions b).all fun r => b.srcs.any fun s => s.regionId == r && (compile s).adjPorts.length == 1

/-- **Every cross-region shift reader has its physical row `0` origin anchored** (by `callRow0` or
a keyed `.row 0` pin), blocking an uncalled single-chain prefix `D[0] -> ... -> D[k]` where the
caller lands on `D[k]` via `ExecLookup`. -/
def originAnchored (b : SemBook) : Bool :=
  (shiftReaders b).all (hasRow0Anchor b)

/-- **The single-chain check on every peeked source and cross-region shift reader**, as `sem_vm`
runs it (`adjacent_co`: `read_by_position(k) || shifts_by_position_across_regions(k)`). -/
def ChainFact (b : SemBook) (tabs : List (SemSrc × List (Nat → BitVec 64))) : Prop :=
  ∀ t ∈ tabs, t.1.regionId ∈ chainedRegions b → ChainAt t

/-- Row `j` of a table is reached from row `0` by `j` adjacent calls: row `i`, for every `i < j`,
has an enabled adjacent port holding the record of row `i + 1`. -/
def ChainTo (t : SemSrc × List (Nat → BitVec 64)) : Nat → Prop
  | 0 => True
  | j + 1 => ChainTo t j ∧ ∃ hj : j + 1 < t.2.length, ∃ p ∈ (compile t.1).adjPorts,
      (t.2[j] p.en).getLsbD 0 = true ∧ p.vals.map t.2[j] = (compile t.1).record.map t.2[j + 1]

/-- **In a chain, position is a key.** In a table whose lanes satisfy their region's rows, under
the shift check's fact and the single-chain check's, an enabled row `j` is reached from row `0` by
`j` adjacent calls and every row before it is enabled: row `j` holds the `j`-th adjacent callee of
row `0`, whatever else the prover laid out. -/
theorem chain_position_is_key (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ tabs) (h1 : 1 ≤ t.1.cost) (h64 : t.1.cost < 2 ^ 64)
    (hSat : ∀ w ∈ t.2, (compile t.1).circuit.Sat w) (hAdj : AdjFact tabs) (hChain : ChainAt t) :
    ∀ (j : Nat) (hj : j < t.2.length), (t.2[j] wEn).getLsbD 0 = true →
      ChainTo t j ∧ ∀ (i : Nat) (hi : i ≤ j), (t.2[i] wEn).getLsbD 0 = true := by
  intro j
  induction j with
  | zero =>
    intro hj hen
    refine ⟨trivial, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hen
  | succ j ih =>
    intro hj hen
    have hj' : j < t.2.length := by omega
    obtain ⟨p, hp, hpen⟩ := hChain j hj' hj hen
    obtain ⟨cp, hcp, _, rfl⟩ := mem_adjPorts.mp hp
    have hon := (compile_call_en t.1 h1 h64 t.2[j] (hSat _ (List.getElem_mem hj'))).2 cp hcp hpen
    have hprev : (t.2[j] wEn).getLsbD 0 = true := by rw [hon.2]; decide
    obtain ⟨hto, hbefore⟩ := ih hj' hprev
    obtain ⟨hnext, hv⟩ := hAdj t ht j hj' _ hp hpen
    refine ⟨⟨hto, hnext, _, hp, hpen, hv⟩, fun i hi => ?_⟩
    by_cases h : i ≤ j
    · exact hbefore i h
    · obtain rfl : i = j + 1 := by omega
      exact hen

/-! The executor's run of `staticReadsBook` on `(n, s₀) = (2, 5)` with fuel `100`: the start lane,
two rows of the state chain and two rows of the reader. Row `0` of the reader reads row `1` of the
chain (a shift, enabled) and row `0` (a broadcast); row `1` reads row `0` (its shift is disabled);
the start's two `SP.callRow0` calls anchor row `0` of region `1` (`(0, 2, 5)`) AND row `0` of
region `2` (`(0, 2, 0)`). -/

def wSr0 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 2#64, 5#64, 100#64, 0#64, 3#64, BitVec.allOnes 64, 18446744073709551614#64,
    0#64, 0#64, BitVec.allOnes 64, 1#64, 99#64, 5#64, 97#64, 0#64, 0#64, 0#64, BitVec.allOnes 64, 2#64,
    10680138878943919125#64, 95#64, 0#64, 30#64, 0#64, BitVec.allOnes 64, 0#64, 95#64, 10680138878943919125#64]

def wSt0 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 0#64, 2#64, 99#64, 1#64, 0#64, BitVec.allOnes 64, 5#64, 1#64, 18446744073709551614#64, 11400714819323198485#64, BitVec.allOnes 64, 10680138878943919125#64, 98#64, 10680138878943919125#64, 97#64, 0#64, 1#64, 0#64, BitVec.allOnes 64, 0#64, 97#64, 5#64]

def wSt1 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 2#64, 98#64, 1#64, 1#64, BitVec.allOnes 64, 10680138878943919125#64, 2#64, 0#64, 11400714819323198486#64, 0#64, 13051175851967965422#64, 97#64, 0#64, 97#64, 0#64, 0#64, 0#64, BitVec.allOnes 64, 0#64, 97#64, 10680138878943919125#64]

def wSd0 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 0#64, 2#64, 97#64, 2#64, 0#64, BitVec.allOnes 64, 0#64, 1#64, 18446744073709551614#64, BitVec.allOnes 64, 1#64, 96#64, 1#64, 2#64, 98#64, 10680138878943919125#64, 97#64, 0#64, 10680138878943919125#64, BitVec.allOnes 64, 0#64, 2#64, 99#64, 5#64, 97#64, 0#64, 5#64, BitVec.allOnes 64, 0#64, 0#64, 0#64, 0#64, 0#64, BitVec.allOnes 64, BitVec.allOnes 64, 10680138878943919165#64, 10680138878943919125#64, 95#64, 0#64, 31#64, 0#64, BitVec.allOnes 64, 10680138878943919125#64, 0#64, 95#64, 10680138878943919125#64]

def wSd1 : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 2#64, 96#64, 2#64, 31#64, BitVec.allOnes 64, 10680138878943919165#64, 2#64, 0#64, 0#64, 1#64, 95#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 2#64, 99#64, 5#64, 97#64, 0#64, 5#64, 18446744073709551584#64, 18446744073709551614#64, 0#64, 0#64, 0#64, 0#64, BitVec.allOnes 64, 0#64, 10680138878943919125#64, 0#64, 95#64, 0#64, 0#64, 0#64, BitVec.allOnes 64, 10680138878943919125#64, 0#64, 95#64, 10680138878943919125#64]

/-- The run's tables, one per region. -/
def staticReadsTabs : List (SemSrc × List (Nat → BitVec 64)) :=
  [(staticReadsStart, [wSr0]), (staticReadsTbl, [wSt0, wSt1]), (staticReadsRd, [wSd0, wSd1])]

theorem staticReads_start_record :
    recOfVals ((compile staticReadsStart).record.map wSr0) =
      ⟨0#64, 2#64, 5#64, 100#64, 10680138878943919125#64, 95#64, 0#64, []⟩ := by
  decide +kernel

/-- The run's static reads: two enabled at row `0` of the reader, one at row `1`. -/
theorem staticReads_reads_enabled :
    (((compile staticReadsRd).effects.filterMap Effect.asLook).map fun lp =>
      ((wSd0 lp.en).getLsbD 0, (wSd1 lp.en).getLsbD 0)) = [(true, false), (true, true)] := by
  decide +kernel

/-- Both start calls are row-0 anchored (`SP.callRow0`), pinning both producer row `0` (region 1)
and reader row `0` (region 2) with zero unanchored `ExecLookup` calls. -/
theorem staticReads_start_row0_calls :
    (((compile staticReadsStart).effects.filterMap Effect.asCallRow0).map Prod.snd) = [1, 2] ∧
    (compile staticReadsStart).lookupExecPorts = [] := by
  decide +kernel

/-- **Tooth: row-0 calls refuse displaced lanes at row `0` of EITHER producer OR reader.**
Swapping producer rows `[wSt1, wSt0]` OR swapping reader rows `[wSd1, wSd0]` fails `CallRow0Ok`
(and therefore `StaticFact`), closing both producer-head and reader-origin displacement. -/
theorem tooth_keyed_read_other_lane :
    (¬ ∀ ct ∈ (compile staticReadsStart).effects.filterMap Effect.asCallRow0,
        CallRow0Ok [(staticReadsStart, [wSr0]), (staticReadsTbl, [wSt1, wSt0]), (staticReadsRd, [wSd0, wSd1])]
          wSr0 ct) ∧
    (¬ ∀ ct ∈ (compile staticReadsStart).effects.filterMap Effect.asCallRow0,
        CallRow0Ok [(staticReadsStart, [wSr0]), (staticReadsTbl, [wSt0, wSt1]), (staticReadsRd, [wSd1, wSd0])]
          wSr0 ct) := by
  unfold CallRow0Ok; decide +kernel

/-- `staticReadsBook` reads region 1 by position, has region 2 as a cross-region shift reader,
both regions are single-port chains (`peeksChains = true`), and region 2's row-0 origin is anchored
(`originAnchored = true`). -/
theorem staticReads_peeked :
    peeked staticReadsBook = [1, 1] ∧ shiftReaders staticReadsBook = [2] ∧
    peeksChains staticReadsBook = true ∧ originAnchored staticReadsBook = true := by
  decide +kernel

/-- **Tooth: a cross-region shift book whose reader is called via unanchored `ExecLookup` instead
of `SP.callRow0` is rejected by `originAnchored`.** Even though `peeksChains` holds (`ChainAt` on
both producer and reader), `originAnchored` is `false` when start uses `SP.callC` on region `2`. -/
def unanchoredStaticReadsStart : SemSrc := SP.region 0 "static_reads_unanchored_start" 1 do
    let one ← SP.const 1#64
    let rdId ← SP.const 2#64
    let z ← SP.const 0#64
    let n ← SP.arg0
    let s0 ← SP.arg1
    let _ ← SP.callRow0 one 1 z n [s0]
    SP.callC one rdId z n [z]

def unanchoredStaticReadsBook : SemBook :=
  { name := "static_reads_unanchored", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [unanchoredStaticReadsStart, staticReadsTbl, staticReadsRd] }

theorem tooth_unanchored_shift_reader_refused :
    peeksChains unanchoredStaticReadsBook = true ∧ originAnchored unanchoredStaticReadsBook = false := by
  decide +kernel

/-- **The run's tables meet the single-chain check on BOTH producer and reader**, and row `1` of
both chains is the adjacent callee of row `0`. -/
theorem staticReads_one_chain :
    ChainFact staticReadsBook staticReadsTabs ∧ ChainTo (staticReadsTbl, [wSt0, wSt1]) 1 ∧
      ChainTo (staticReadsRd, [wSd0, wSd1]) 1 := by
  have hcT : ChainAt (staticReadsTbl, [wSt0, wSt1]) := by unfold ChainAt; decide +kernel
  have hcD : ChainAt (staticReadsRd, [wSd0, wSd1]) := by unfold ChainAt; decide +kernel
  refine ⟨fun t ht hp => ?_, ?_, ?_⟩
  · simp only [staticReadsTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact absurd hp (by decide +kernel)
    · exact hcT
    · exact hcD
  · exact (chain_position_is_key [(staticReadsTbl, [wSt0, wSt1])] _ List.mem_cons_self (by decide +kernel)
      (by decide +kernel)
      (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          (simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; decide +kernel))
      (by unfold AdjFact; decide +kernel) hcT 1 (by decide) (by decide +kernel)).1
  · exact (chain_position_is_key [(staticReadsRd, [wSd0, wSd1])] _ List.mem_cons_self (by decide +kernel)
      (by decide +kernel)
      (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;>
          (simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; decide +kernel))
      (by unfold AdjFact; decide +kernel) hcD 1 (by decide) (by decide +kernel)).1

/-- The state chain's table with the run's chain laid out twice: the second forgery's shape. -/
def twoChains : SemSrc × List (Nat → BitVec 64) := (staticReadsTbl, [wSt0, wSt1, wSt0, wSt1])

/-- **Tooth: a second chain in the table.** Every enabled adjacent port of the doubled table holds
its next row's record, so the shift check accepts it (`AdjFact`); the single-chain check does not
(`ChainAt` fails at row `2`, enabled after a row that calls nothing), and without it the
conclusion is false: row `2` is enabled and is not reached from row `0`. -/
theorem tooth_second_chain :
    AdjFact [twoChains] ∧ ¬ ChainAt twoChains ∧ (twoChains.2[2] wEn).getLsbD 0 = true ∧ ¬ ChainTo twoChains 2 := by
  refine ⟨by unfold AdjFact twoChains; decide +kernel, by unfold ChainAt twoChains; decide +kernel,
    by decide +kernel, ?_⟩
  rintro ⟨_, _, p, hp, hen, _⟩
  exact absurd (⟨p, hp, hen⟩ : ∃ p ∈ (compile staticReadsTbl).adjPorts, (wSt1 p.en).getLsbD 0 = true)
    (by decide +kernel)

/-- A start that reads row `0` of region `1` by position and returns its `ret0`. -/
def peekStartSrc : SemSrc := SP.region 0 "peek_start" 1 do
    let one ← SP.const 1#64
    let r ← SP.peek one 1 (.row 0) 0
    pure (r.getD 3 0)

/-- **Tooth: a read by position of a region that is no chain.** A book whose start reads region `1`
by position, where region `1` (`idSrc`) calls nothing, is not one `sem_vm` loads. -/
theorem tooth_peek_no_chain :
    peeked ⟨"peek_no_chain", .turboShake12, .retWord, [peekStartSrc, idSrc]⟩ = [1] ∧
      peeksChains ⟨"peek_no_chain", .turboShake12, .retWord, [peekStartSrc, idSrc]⟩ = false := by
  decide +kernel

/-- **`book_sound_ports` on a run with static reads enabled.** The executor's run of
`staticReadsBook` meets every hypothesis, `StaticFact` included with three enabled reads (a shift
across regions and two broadcasts), so the start lane's record, returning
`s₁ ^ (s₀ << 3) ^ (s₀ << 3) = s₁`, is in the book's semantics. -/
theorem tooth_static_reads_satisfiable :
    BookSem staticReadsBook (fun _ => (0#64, 0#64)) (fun _ => True)
      ⟨0#64, 2#64, 5#64, 100#64, 10680138878943919125#64, 95#64, 0#64, []⟩ := by
  have hmem : ∀ l, l ∈ tableLanes staticReadsTabs → l = (staticReadsStart, wSr0) ∨ l = (staticReadsTbl, wSt0) ∨
      l = (staticReadsTbl, wSt1) ∨ l = (staticReadsRd, wSd0) ∨ l = (staticReadsRd, wSd1) := by
    intro l hl; simpa [tableLanes, staticReadsTabs] using hl
  have hal : (compile staticReadsStart).alignedPorts = [] ∧ (compile staticReadsTbl).alignedPorts = [] ∧
      (compile staticReadsRd).alignedPorts = [] := by decide +kernel
  have hal' : ∀ t ∈ staticReadsTabs, (compile t.1).alignedPorts = [] := by
    intro t ht
    simp only [staticReadsTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hal.1
    · exact hal.2.1
    · exact hal.2.2
  have h := book_sound_ports staticReadsBook (by decide +kernel) (fun _ => (0#64, 0#64)) (fun _ => True)
    staticReadsTabs (fun _ _ _ => [])
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [staticReadsBook], by
          simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; decide +kernel,
          fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by unfold AdjFact staticReadsTabs; decide +kernel)
    (staticFact_of_lookOk _ ⟨by unfold LookOk staticReadsTabs; decide +kernel,
      by unfold CallRow0Ok staticReadsTabs; decide +kernel⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by
      intro l hl
      rcases hmem l hl with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    ⟨fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp)⟩
    (tableFact_none _ (by
      intro t ht
      simp only [staticReadsTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> decide +kernel))
    (staticReadsStart, wSr0) (by simp [tableLanes, staticReadsTabs]) (by decide +kernel)
  rw [staticReads_start_record] at h
  exact h

theorem rdSrc_eq : rdSrc = ⟨0, "rd", 1, [.const 1#64, .consRead 2 0], 3, 0, 0⟩ := by decide

theorem rd_record : recOfVals ((compile rdSrc).record.map wRd) = ⟨0#64, 42#64, 0#64, 3#64, 999#64, 2#64, 0#64, []⟩ := by
  decide +kernel

/-- **The heap hypothesis is load-bearing.** The `rd` lane answers its read of cell `42` with
`(999, 0)` and satisfies its circuit; it has no exec or hash port. If the heap holds `(999, 0)` at
cell `42` its record (returning `999`) is in the semantics; if the heap holds `(0, 0)` there (the
arena hypothesis fails) it is not: every run reads `0`. -/
theorem tooth_heap_load_bearing :
    BookSem rdBook (fun _ => (999#64, 0#64)) (fun _ => True) ⟨0#64, 42#64, 0#64, 3#64, 999#64, 2#64, 0#64, []⟩ ∧
    ¬ BookSem rdBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 42#64, 0#64, 3#64, 999#64, 2#64, 0#64, []⟩ := by
  obtain ⟨_, _, hr⟩ := tiny_lanes_sat
  refine ⟨?_, fun h => ?_⟩
  · have h := book_sound rdBook (by decide) (fun _ => (999#64, 0#64)) (fun _ => True) [(rdSrc, wRd)]
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact ⟨by simp [rdBook], hr, fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩)
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; decide +kernel)
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; decide +kernel)
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; decide +kernel)
      (hTable_none _ (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; decide +kernel))
      (rdSrc, wRd) List.mem_cons_self rfl
    rw [rd_record] at h
    exact h
  · cases h with
    | mk r calls hrun _ =>
      obtain ⟨src, hsrc, _, _, rs, hret, _, _, _, hok⟩ := hrun
      simp only [rdBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
      subst hsrc
      simp only at hret hok
      rw [rdSrc_eq] at hret hok
      have hlog : (evalSrc ⟨0, "rd", 1, [.const 1#64, .consRead 2 0], 3, 0, 0⟩ 42#64 0#64 3#64 [] rs).log =
          [(.read 42#64, rs.headD [])] := by
        simp [evalSrc, einit, estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply]
      have h0 := hok _ (by rw [hlog]; exact List.mem_cons_self)
      simp only [ReplyOk] at h0
      simp [evalSrc, einit, estepX, estep, readOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply] at hret
      cases rs with
      | nil => simp at h0
      | cons r rs' =>
        simp only [List.headD_cons] at h0
        subst h0
        simp at hret

/-! ### A public table read: `TableFact` is satisfiable, and its reply is the table's row -/

/-- A public table of three rows of two words. -/
def tblRows : List (List (BitVec 64)) := [[10#64, 11#64], [20#64, 21#64], [30#64, 31#64]]

/-- Region 0: reads the row its key `1` names (checked at row `1` of the table, a broadcast) and
returns the xor of its words, `20 ^ 21 = 1`. -/
def tblSrc : SemSrc := SP.region 0 "table_read" 1 do
  let one ← SP.const 1#64
  let v ← SP.tread one one tblRows (.row 1) 2
  SP.xor (v.getD 0 0) (v.getD 1 0)

def tblBook : SemBook := ⟨"table_read", .turboShake12, .retWord, [tblSrc]⟩

theorem tblSrc_eq : tblSrc = ⟨0, "table_read", 1, [.const 1#64, .tread 2 2 tblRows (.row 1) 2, .xor 3 4], 5, 0, 0⟩ := by
  decide

/-- The executor's run of `tblBook` on `(0, 0)` with fuel `100` (`jit.eval_1_vec`'s words): the
key `1` at word `7`, the row `(20, 21)` at words `8, 9`. -/
def wTbl : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 0#64, 0#64, 100#64, 0#64, 3#64, BitVec.allOnes 64, 1#64, 20#64, 21#64, 0#64, 99#64, 1#64]

/-- The table read of an effect, if it is one. -/
def Effect.asTread : Effect → Option TablePort
  | .tread tp => some tp
  | _ => none

/-- `TableFact`'s obligation for one read of row `i` holding the words `w`. -/
def TreadOk (w : Nat → BitVec 64) (i : Nat) (tp : TablePort) : Prop :=
  (w tp.en).getLsbD 0 = true →
    tp.pos.rowOf i < tp.tbl.length ∧ tp.portVals.map w = tableRec tp.tbl (tp.pos.rowOf i)

/-- `TableFact` read by its reads, a form the kernel decides on a concrete table. -/
theorem tableFact_of_ok (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (h : ∀ t ∈ tabs, ∀ (i : Nat) (hi : i < t.2.length),
      ∀ tp ∈ (compile t.1).effects.filterMap Effect.asTread, TreadOk t.2[i] i tp) :
    TableFact tabs :=
  fun t ht i hi tp htp hen => h t ht i hi tp (List.mem_filterMap.mpr ⟨_, htp, rfl⟩) hen

/-- **`book_sound_ports` on a run with a public table read enabled.** The executor's run of
`tblBook` meets every hypothesis, `TableFact` included (the read holds `tableRec tblRows 1`), so
its record, returning `20 ^ 21 = 1`, is in the book's semantics. -/
theorem tooth_table_read_satisfiable :
    BookSem tblBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 0#64, 0#64, 100#64, 1#64, 99#64, 0#64, []⟩ := by
  have hmem : ∀ l, l ∈ tableLanes [(tblSrc, [wTbl])] → l = (tblSrc, wTbl) := by
    intro l hl; simpa [tableLanes] using hl
  have hal : (compile tblSrc).alignedPorts = [] := by decide +kernel
  have hal' : ∀ t ∈ [(tblSrc, [wTbl])], (compile t.1).alignedPorts = [] := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; exact hal
  have h := book_sound_ports tblBook (by decide +kernel) (fun _ => (0#64, 0#64)) (fun _ => True)
    [(tblSrc, [wTbl])] (fun _ _ _ => [])
    (by
      intro l hl
      rcases hmem l hl with rfl
      exact ⟨by simp [tblBook], by
          simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]; decide +kernel,
          fieldSat_of_empty _ _ (by decide +kernel) (by decide +kernel)⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl; decide +kernel)
    (by unfold AdjFact; decide +kernel)
    (staticFact_of_lookOk _ ⟨by unfold LookOk; decide +kernel, by unfold CallRow0Ok; decide +kernel⟩)
    (by
      intro l hl
      rcases hmem l hl with rfl; decide +kernel)
    (by
      intro l hl
      rcases hmem l hl with rfl; decide +kernel)
    ⟨fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp),
     fun t ht _ _ p hp => by rw [hal' t ht] at hp; exact absurd hp (by simp)⟩
    (tableFact_of_ok _ (by unfold TreadOk; decide +kernel))
    (tblSrc, wTbl) (by simp [tableLanes]) (by decide +kernel)
  have hr : recOfVals ((compile tblSrc).record.map wTbl) = ⟨0#64, 0#64, 0#64, 100#64, 1#64, 99#64, 0#64, []⟩ := by
    decide +kernel
  rw [hr] at h
  exact h

/-- **Tooth: a table read that does not hold its named row is refused.** If row `i`'s enabled read
holds other words than the record of row `tp.pos.rowOf i` of its table, or that row does not exist,
`TableFact` fails, whatever the other rows hold. -/
theorem tooth_table_wrong_row (src : SemSrc) (ws : List (Nat → BitVec 64)) (tp : TablePort)
    (htp : Effect.tread tp ∈ (compile src).effects) (i : Nat) (hi : i < ws.length)
    (hen : (ws[i] tp.en).getLsbD 0 = true)
    (hbad : tp.pos.rowOf i < tp.tbl.length → tp.portVals.map ws[i] ≠ tableRec tp.tbl (tp.pos.rowOf i)) :
    ¬ TableFact [(src, ws)] := by
  intro h
  obtain ⟨hj, hv⟩ := h (src, ws) List.mem_cons_self i hi tp htp hen
  exact hbad hj hv

/-- **Tooth: the reply of a table read is the table's row.** No run of `tblBook` returns anything
but `20 ^ 21 = 1`: whatever its replies, the read's must be the row its key `1` names
(`ReplyOk`). -/
theorem tooth_table_reply_pinned (r : BitVec 64) (hr : r ≠ 1#64) :
    ¬ BookSem tblBook (fun _ => (0#64, 0#64)) (fun _ => True) ⟨0#64, 0#64, 0#64, 100#64, r, 99#64, 0#64, []⟩ := by
  intro h
  cases h with
  | mk rec calls hrun _ =>
    obtain ⟨src, hsrc, _, _, rs, hret, _, _, _, hok⟩ := hrun
    simp only [tblBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
    subst hsrc
    simp only at hret hok
    rw [tblSrc_eq] at hret hok
    have hnorm : normTbl 2 tblRows = tblRows := by decide
    have hlog : (evalSrc ⟨0, "table_read", 1, [.const 1#64, .tread 2 2 tblRows (.row 1) 2, .xor 3 4], 5, 0, 0⟩
        0#64 0#64 100#64 [] rs).log = [(.table tblRows 1#64, rs.headD [])] := by
      simp [evalSrc, einit, estepX, estep, hnorm, treadOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply]
    have h0 := hok _ (by rw [hlog]; exact List.mem_cons_self)
    simp only [ReplyOk] at h0
    obtain ⟨j, hj, hk, hrep⟩ := h0
    have hj1 : j = 1 := by
      have := congrArg BitVec.toNat hk
      simp [tblRows] at hj
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    subst hj1
    simp [evalSrc, einit, estepX, estep, hnorm, treadOp, ESt.runs, ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply] at hret
    cases rs with
    | nil => simp [tblRows] at hrep
    | cons x rs' =>
      simp only [List.headD_cons] at hrep
      subst hrep
      exact hr (by simpa [tblRows] using hret.symm)

theorem evalSrc_srcWithTread_congr
    (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp) (c key : Nat)
    (pos : StaticAt) (n : Nat) (postOps : List SOp) (ret sb nc : Nat)
    (tbl₁ tbl₂ : List (List (BitVec 64))) (hnorm : normTbl n tbl₁ = normTbl n tbl₂)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply) :
    evalSrc (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl₁) a0 a1 fuelIn cs rs =
    evalSrc (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl₂) a0 a1 fuelIn cs rs := by
  have hestep : ∀ p : ESt × List BinExt320,
      estepX p (.tread c key tbl₁ pos n) = estepX p (.tread c key tbl₂ pos n) := by
    intro p
    simp [estepX, estep, hnorm]
  let init0 := einit (srcWithTread rid rname cost preOps c key pos n postOps ret sb nc []) a0 a1 fuelIn cs rs
  have hfold :
      ((preOps ++ (.tread c key tbl₁ pos n :: postOps)).foldl estepX (init0, [])).1 =
      ((preOps ++ (.tread c key tbl₂ pos n :: postOps)).foldl estepX (init0, [])).1 := by
    simp [List.foldl_append, hestep]
  exact congrArg (fun es : ESt =>
    ({ ret := if es.status = 0#64 then es.v ret else 0#64
       fuelOut := if fuelIn.toNat < cost then fuelIn else es.fuel
       status := es.status
       log := es.log } : Outcome)) hfold

private theorem runs_bookWithTread_imp
    (bname : String) (hk : SemHashKind) (rm : SemRootMode) (preSrcs : List SemSrc)
    (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp) (c key : Nat) (pos : StaticAt)
    (n : Nat) (postOps : List SOp) (ret sb nc : Nat) (postSrcs : List SemSrc)
    (tbl₁ tbl₂ : List (List (BitVec 64))) (hnorm : normTbl n tbl₁ = normTbl n tbl₂)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (r : SRec) (calls : List SRec)
    (h : Runs (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁)
          heap sponge r calls) :
    Runs (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂)
      heap sponge r calls := by
  obtain ⟨src, hsrc, hid, hlen, rs, hret, hfo, hst, hcalls, hok⟩ := h
  simp only [bookWithTread, List.mem_append, List.mem_cons] at hsrc
  rcases hsrc with hpre | rfl | hpost
  · exact ⟨src, by simp [bookWithTread, hpre], hid, hlen, rs, hret, hfo, hst, hcalls, hok⟩
  · have hev := evalSrc_srcWithTread_congr rid rname cost preOps c key pos n postOps ret sb nc tbl₁ tbl₂ hnorm
      r.arg0 r.arg1 r.fuelIn r.carry rs
    refine ⟨srcWithTread rid rname cost preOps c key pos n postOps ret sb nc tbl₂,
      by simp [bookWithTread], hid, hlen, rs, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← hev]
    · rwa [← hev]
    · rwa [← hev]
    · rwa [← hev]
    · rwa [← hev]
  · exact ⟨src, by simp [bookWithTread, hpost], hid, hlen, rs, hret, hfo, hst, hcalls, hok⟩

/-- **Equal `encodeSemBook` bytes imply identical `BookSem` on public-table books** (`tbl.length < 2^32`). -/
theorem encodeSemBook_tread_bookSem_eq
    (bname : String) (hk : SemHashKind) (rm : SemRootMode) (preSrcs : List SemSrc)
    (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp) (c key : Nat) (pos : StaticAt)
    (n : Nat) (postOps : List SOp) (ret sb nc : Nat) (postSrcs : List SemSrc)
    (tbl₁ tbl₂ : List (List (BitVec 64))) (h₁ : tbl₁.length < 2 ^ 32) (h₂ : tbl₂.length < 2 ^ 32)
    (henc : encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁) =
            encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂)) :
    ∀ heap sponge rec,
      BookSem (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁) heap sponge rec ↔
      BookSem (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂) heap sponge rec := by
  have hnorm := encodeSemBook_tread_normTbl_eq bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs
    tbl₁ tbl₂ h₁ h₂ henc
  have himp : ∀ (tA tB : List (List (BitVec 64))), normTbl n tA = normTbl n tB →
      ∀ heap sponge rec,
        BookSem (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tA) heap sponge rec →
        BookSem (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tB) heap sponge rec := by
    intro tA tB hn heap sponge rec hsem
    induction hsem with
    | mk r calls hrun _ ih =>
      exact .mk r calls
        (runs_bookWithTread_imp bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tA tB hn heap sponge r calls hrun)
        (fun c hc => ih c hc)
  exact fun heap sponge rec => ⟨himp tbl₁ tbl₂ hnorm heap sponge rec, himp tbl₂ tbl₁ hnorm.symm heap sponge rec⟩

/-- **No two semantically distinct `SemBook` public tables share `encodeSemBook` bytes.** -/
theorem bookSem_ne_imp_encodeSemBook_ne
    (bname : String) (hk : SemHashKind) (rm : SemRootMode) (preSrcs : List SemSrc)
    (rid : Nat) (rname : String) (cost : Nat) (preOps : List SOp) (c key : Nat) (pos : StaticAt)
    (n : Nat) (postOps : List SOp) (ret sb nc : Nat) (postSrcs : List SemSrc)
    (tbl₁ tbl₂ : List (List (BitVec 64))) (h₁ : tbl₁.length < 2 ^ 32) (h₂ : tbl₂.length < 2 ^ 32)
    (hdiff : ∃ heap sponge rec,
      ¬ (BookSem (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁) heap sponge rec ↔
         BookSem (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂) heap sponge rec)) :
    encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₁) ≠
    encodeSemBook (bookWithTread bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs tbl₂) := by
  intro henc
  obtain ⟨heap, sponge, rec, hne⟩ := hdiff
  exact hne (encodeSemBook_tread_bookSem_eq bname hk rm preSrcs rid rname cost preOps c key pos n postOps ret sb nc postSrcs
    tbl₁ tbl₂ h₁ h₂ henc heap sponge rec)

/-! ### Field values: satisfiable, and the field rows and the tail check are load-bearing -/

/-- Region 0: the product of the field elements whose low limbs are `arg0` and `arg1`; returns the
product's low limb. -/
def fmulSrc : SemSrc := SP.region 0 "fmul" 1 do
  let a ← SP.arg0
  let b ← SP.arg1
  let z ← SP.const 0#64
  let x ← SP.extFromWords [a, z, z, z, z]
  let y ← SP.extFromWords [b, z, z, z, z]
  let p ← SP.extMul x y
  let ws ← SP.extToWords p
  return ws.getD 0 0

/-- The `fmul` lane on `(2, 3)` (`X` and `X + 1`) with fuel `4`, its product slot's low limb
`prod`, its fifth word (the first tail word) `tail`, and `ret0 = ret`. -/
def fmulW (ret prod tail : BitVec 64) : Nat → BitVec 64 :=
  wOf ([BitVec.allOnes 64, 2#64, 3#64, 4#64, 0#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, ret] ++
    List.replicate 22 0#64 ++ (2#64 :: List.replicate 7 0#64) ++ (3#64 :: List.replicate 7 0#64) ++
    [prod, 0#64, 0#64, 0#64, 0#64, tail, 0#64, 0#64] ++ List.replicate 8 0#64)

theorem fmul_layout : (compile fmulSrc).src.slotBase = 32 ∧ (compile fmulSrc).blockSlots = 4 ∧
    (compile fmulSrc).bx = [⟨ELin.slot 0, ELin.slot 1, ELin.add (ELin.const 0) (ELin.slot 2)⟩] := by
  decide +kernel

theorem fmul_words_sat (p t : BitVec 64) (hp : p = 6#64 ∨ p = 7#64) (ht : t = 0#64 ∨ t = 1#64) :
    (compile fmulSrc).circuit.Sat (fmulW p p t) := by
  rcases hp with rfl | rfl <;> rcases ht with rfl | rfl <;>
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    decide +kernel

theorem fmul_rows (p t : BitVec 64) :
    BxSat (compile fmulSrc).bx (laneSlots (fmulW p p t) (compile fmulSrc).src.slotBase) ↔
      BinExt320.ofWords 2 0 0 0 0 * BinExt320.ofWords 3 0 0 0 0 + BinExt320.ofWords p.toNat 0 0 0 0 = 0 := by
  obtain ⟨hb, _, hx⟩ := fmul_layout
  rw [hx, hb]
  simp only [BxSat, List.mem_singleton, forall_eq, eval_slot, eval_add, eval_const, evalSlot_laneSlots]
  have h0 : (0 : BinExt320) + BinExt320.ofWords p.toNat 0 0 0 0 = BinExt320.ofWords p.toNat 0 0 0 0 := by grind
  simp only [slotWord, fmulW, wOf]
  constructor <;> intro h <;> simpa [h0] using h

/-- **The field system is satisfiable**: the `fmul` lane with product `6 = X (X + 1)` satisfies its
circuit and its field system, and `compile_refines` gives `6`. -/
theorem tooth_field_satisfiable :
    (compile fmulSrc).circuit.Sat (fmulW 6#64 6#64 0#64) ∧ (compile fmulSrc).FieldSat (fmulW 6#64 6#64 0#64) ∧
    (evalSrc fmulSrc 2#64 3#64 4#64 [] []).ret = 6#64 := by
  obtain ⟨hb, hk, _⟩ := fmul_layout
  refine ⟨fmul_words_sat _ _ (Or.inl rfl) (Or.inl rfl), ⟨?_, ?_⟩, by decide +kernel⟩
  · rw [← hb] at *; exact (fmul_rows 6#64 0#64).mpr (by decide +kernel)
  · rw [hk, hb]
    show ∀ s < 4, ∀ t : Fin 512, 320 ≤ t.val → laneSlots (fmulW 6#64 6#64 0#64) 32 s t = false
    decide +kernel

/-- **The field rows are load-bearing.** A lane claiming `X (X + 1) = 7` satisfies its word circuit
(the product is an oracle to the word rows) and fails its field system; without the field system
`compile_refines` would be false: the evaluator returns `6`, the lane `7`. -/
theorem tooth_field_rows_load_bearing :
    (compile fmulSrc).circuit.Sat (fmulW 7#64 7#64 0#64) ∧ ¬ (compile fmulSrc).FieldSat (fmulW 7#64 7#64 0#64) ∧
    (evalSrc fmulSrc 2#64 3#64 4#64 [] []).ret ≠ fmulW 7#64 7#64 0#64 (compile fmulSrc).ret0Word := by
  refine ⟨fmul_words_sat _ _ (Or.inr rfl) (Or.inl rfl), fun h => ?_, by decide +kernel⟩
  have := (fmul_rows 7#64 0#64).mp h.1
  revert this; decide +kernel

/-- **The tail check is load-bearing** (`BinExtRecursion.tail_unconstrained_without_pad_check` in a
lane). With the product slot's first tail word set, the lane satisfies its word circuit and every
field row, yet fails its field system, and that slot is not the canonical encoding of its value:
without the tail check a slot's bits are not a function of the field element. -/
theorem tooth_field_tail_load_bearing :
    (compile fmulSrc).circuit.Sat (fmulW 6#64 6#64 1#64) ∧
    BxSat (compile fmulSrc).bx (laneSlots (fmulW 6#64 6#64 1#64) (compile fmulSrc).src.slotBase) ∧
    ¬ (compile fmulSrc).FieldSat (fmulW 6#64 6#64 1#64) ∧
    laneSlots (fmulW 6#64 6#64 1#64) 32 2 ≠ canonicalSlot (evalSlot (laneSlots (fmulW 6#64 6#64 1#64) 32 2)) := by
  obtain ⟨hb, hk, _⟩ := fmul_layout
  have hne : ¬ TailZero (laneSlots (fmulW 6#64 6#64 1#64) 32 2) := by
    intro h
    have := h ⟨320, by decide⟩ (by decide)
    revert this; decide +kernel
  refine ⟨fmul_words_sat _ _ (Or.inl rfl) (Or.inr rfl), (fmul_rows 6#64 1#64).mpr (by decide +kernel), fun h => ?_, ?_⟩
  · exact hne (by have := h.2 2 (by rw [hk]; decide); rwa [hb] at this)
  · intro h
    exact hne (h ▸ tailZero_canonicalSlot _)

/-! ### Field values: a product by a constant is a coefficient, not a field row -/

/-- Region 0: `X · a` for the field element whose low limb is `arg0`, as a coefficient of a
linear form (`SP.extScale`); returns its low limb. -/
def fscaleSrc : SemSrc := SP.region 0 "fscale" 1 do
  let a ← SP.arg0
  let z ← SP.const 0#64
  let x ← SP.extFromWords [a, z, z, z, z]
  let y ← SP.extScale (BinExt320.ofWords 2 0 0 0 0) x
  let ws ← SP.extToWords y
  return ws.getD 0 0

/-- The `fscale` lane on `arg0 = 3` (`X + 1`) with fuel `4`, its output slot's low limb `out` and
`ret0 = ret`. -/
def fscaleW (ret out : BitVec 64) : Nat → BitVec 64 :=
  wOf ([BitVec.allOnes 64, 3#64, 0#64, 4#64, 0#64, 3#64, BitVec.allOnes 64, 0#64, 3#64, ret] ++
    List.replicate 6 0#64 ++ (3#64 :: List.replicate 7 0#64) ++ (out :: List.replicate 7 0#64))

/-- The product by `X` is one term of the output's row, with coefficient `X`: the region's one field
row is the output's (`0 · 0 + (X · s₀ + s₁) = 0`), and no row multiplies. -/
theorem fscale_layout : (compile fscaleSrc).src.slotBase = 16 ∧ (compile fscaleSrc).blockSlots = 2 ∧
    (compile fscaleSrc).bx = [⟨ELin.const 0, ELin.const 0,
      ⟨0, [⟨0, 0, BinExt320.ofWords 2 0 0 0 0⟩, ⟨1, 0, 1⟩]⟩⟩] := by
  decide +kernel

theorem fscale_words_sat (o : BitVec 64) (ho : o = 6#64 ∨ o = 3#64) :
    (compile fscaleSrc).circuit.Sat (fscaleW o o) := by
  rcases ho with rfl | rfl <;>
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    decide +kernel

theorem fscale_rows (o : BitVec 64) :
    BxSat (compile fscaleSrc).bx (laneSlots (fscaleW o o) (compile fscaleSrc).src.slotBase) ↔
      BinExt320.ofWords 2 0 0 0 0 * BinExt320.ofWords 3 0 0 0 0 + BinExt320.ofWords o.toNat 0 0 0 0 = 0 := by
  obtain ⟨hb, _, hx⟩ := fscale_layout
  have e : ∀ S : Nat → Fin 512 → Bool, evalLin S ⟨0, [⟨0, 0, BinExt320.ofWords 2 0 0 0 0⟩, ⟨1, 0, 1⟩]⟩ =
      BinExt320.ofWords 2 0 0 0 0 * evalSlot (S 0) + evalSlot (S 1) := by
    intro S
    show (0 : BinExt320) + (BinExt320.ofWords 2 0 0 0 0 * evalSlot (S 0) + (1 * evalSlot (S 1) + 0)) = _
    grind
  rw [hx, hb]
  simp only [BxSat, List.mem_singleton, forall_eq, eval_const, e, evalSlot_laneSlots]
  have h0 : ∀ a b : BinExt320, (0 : BinExt320) * 0 + (a + b) = a + b := by intro a b; grind
  simp only [h0, slotWord, fscaleW, wOf]
  constructor <;> intro h <;> simpa using h

/-- **A coefficient is satisfiable**: the `fscale` lane with output `6 = X (X + 1)` satisfies its
circuit and its field system, and `compile_refines` gives `6`. -/
theorem tooth_coef_satisfiable :
    (compile fscaleSrc).circuit.Sat (fscaleW 6#64 6#64) ∧ (compile fscaleSrc).FieldSat (fscaleW 6#64 6#64) ∧
    (evalSrc fscaleSrc 3#64 0#64 4#64 [] []).ret = 6#64 := by
  obtain ⟨hb, hk, _⟩ := fscale_layout
  refine ⟨fscale_words_sat _ (Or.inl rfl), ⟨?_, ?_⟩, by decide +kernel⟩
  · rw [← hb] at *; exact (fscale_rows 6#64).mpr (by decide +kernel)
  · rw [hk, hb]
    show ∀ s < 2, ∀ t : Fin 512, 320 ≤ t.val → laneSlots (fscaleW 6#64 6#64) 16 s t = false
    decide +kernel

/-- **The coefficient is load-bearing.** A lane whose output is its input (`3`, the coefficient
dropped) satisfies its word circuit and fails its field system; the evaluator returns `6`. -/
theorem tooth_coef_load_bearing :
    (compile fscaleSrc).circuit.Sat (fscaleW 3#64 3#64) ∧ ¬ (compile fscaleSrc).FieldSat (fscaleW 3#64 3#64) ∧
    (evalSrc fscaleSrc 3#64 0#64 4#64 [] []).ret ≠ fscaleW 3#64 3#64 (compile fscaleSrc).ret0Word := by
  refine ⟨fscale_words_sat _ (Or.inr rfl), fun h => ?_, by decide +kernel⟩
  have := (fscale_rows 3#64).mp h.1
  revert this; decide +kernel

end PanZk.Zkvm.SemVmRefine

#assert_std_axioms PanZk.Zkvm.SemVmRefine.compile_refines
#assert_std_axioms PanZk.Zkvm.SemVmRefine.book_sound
#assert_std_axioms PanZk.Zkvm.SemVmRefine.entry_sound
#assert_std_axioms PanZk.Zkvm.SemVmRefine.books_sound
#assert_std_axioms PanZk.Zkvm.SemVmRefine.book_sound_ports
#assert_std_axioms PanZk.Zkvm.SemVmRefine.static_gives_hExec
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_static_wrong_row
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_adjacent_last_row
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_adjacent_second_row
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_aligned_other_row
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tiny_lanes_sat
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_refines_rejects_wrong_ret
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_book_sound_satisfiable

#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_static_reads_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_table_read_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_table_wrong_row
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_table_reply_pinned
#assert_std_axioms PanZk.Zkvm.SemVmRefine.table_gives_hTable

#assert_std_axioms PanZk.Zkvm.SemVmRefine.staticFact_of_lookOk
#assert_std_axioms PanZk.Zkvm.SemVmRefine.staticReads_start_row0_calls
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_keyed_read_other_lane
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_unanchored_shift_reader_refused
#assert_std_axioms PanZk.Zkvm.SemVmRefine.chain_position_is_key
#assert_std_axioms PanZk.Zkvm.SemVmRefine.staticReads_one_chain
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_second_chain
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_peek_no_chain
#assert_std_axioms PanZk.Zkvm.SemVmRefine.sim_look
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_book_sound_ports_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_perm_not_instance
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_heap_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.compile_slots_canonical
#assert_std_axioms PanZk.Zkvm.SemVmRefine.field_rows_rejected
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_field_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_field_rows_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_coef_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_coef_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.tooth_field_tail_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmRefine.log_block_ok
#assert_std_axioms PanZk.Zkvm.SemVmRefine.encodeSemBook_tread_bookSem_eq
#assert_std_axioms PanZk.Zkvm.SemVmRefine.bookSem_ne_imp_encodeSemBook_ne

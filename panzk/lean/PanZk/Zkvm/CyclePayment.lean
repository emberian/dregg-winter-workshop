import PanZk.Zkvm.CycleSound

/-!
# The payment step as an emitted word circuit, and its cycle

`paymentStep` is the program a payment cycle registers: four ordered calls,
each a mandatory transfer and an optional second transfer, on the state
`[payer, recipient, fees]` with eight public amounts. `CyclePaymentEmit` writes its `WPRG`
bytes to `dsig-v2/crates/dsig-sheetpan/descriptors/cycle_payment.wprg`. The
recursive Step key lowers those rows index for index, so there is no second
description of them in Rust.

`paymentStep_sound` holds for every word trace: a satisfying trace has state
and amount words related by `Block`, four legal calls over the unsigned
integers. `payments` is the instance of `CycleSound.reaches_chain` at the relation
of this circuit: outside the failure event an accepted receipt at count `n`
is a path of `4n` legal calls from the registered start, with conservation
and the fee totals. It inherits the undischarged `CycleSound.Residual`.

Every row is in a form the native witness compiler solves from the eleven
input words (an addition or an OR-scan with its unknown shifted only upward),
so a prover derives the trace from these same bytes. Completeness of the
rows (every legal block has a satisfying trace) is not proved here. The
Rust tests exhibit satisfying traces for the blocks they run.

Regenerate from panzk/lean with
`lake env lean -M 12000 --run PanZk/Zkvm/CyclePaymentEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

namespace PanZk.Zkvm.CyclePayment

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleCounter (Word value)
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## Payments over the unsigned integers -/

structure State where
  payer : Word
  recipient : Word
  fees : Word
  deriving DecidableEq

def State.total (s : State) := s.payer.toNat + s.recipient.toNat + s.fees.toNat

def cost (amount : Word) : Nat := if amount = 0 then 0 else 1

structure Call where
  x : Word
  y : Word
  deriving DecidableEq

def Call.amount (r : Call) := r.x.toNat + r.y.toNat
def Call.fees (r : Call) := 1 + cost r.y

/-- Mandatory x, optional y, a unit fee for each transfer made. No word
    wraps: these are equations between natural numbers. -/
structure Legal (src : State) (r : Call) (dst : State) : Prop where
  mandatory : 0 < r.x.toNat
  debit : src.payer.toNat = dst.payer.toNat + r.amount + r.fees
  credit : dst.recipient.toNat = src.recipient.toNat + r.amount
  charge : dst.fees.toNat = src.fees.toNat + r.fees

inductive Path (start : State) : List Call → State → Prop where
  | nil : Path start [] start
  | push {xs mid r dst} : Path start xs mid → Legal mid r dst → Path start (xs ++ [r]) dst

structure Ops where
  a : Call
  b : Call
  c : Call
  d : Call
  deriving DecidableEq

def Ops.calls (x : Ops) := [x.a,x.b,x.c,x.d]

def Block (start : State) (ops : Ops) (stop : State) : Prop :=
  ∃ i j k, Legal start ops.a i ∧ Legal i ops.b j ∧ Legal j ops.c k ∧ Legal k ops.d stop

theorem Block.append {s m t : State} {xs : List Call} {x : Ops}
    (block : Block m x t) (path : Path s xs m) : Path s (xs ++ x.calls) t := by
  obtain ⟨i,j,k,a,b,c,d⟩ := block
  simpa [Ops.calls] using ((((path.push a).push b).push c).push d)

structure Totals (s : State) (xs : List Call) (t : State) : Prop where
  fees : t.fees.toNat = s.fees.toNat + (xs.map Call.fees).sum
  received : t.recipient.toNat = s.recipient.toNat + (xs.map Call.amount).sum
  conserved : t.total = s.total
  strict : t.payer.toNat + 2 * xs.length ≤ s.payer.toNat

theorem Path.totals {s t : State} {xs : List Call} (path : Path s xs t) :
    Totals s xs t := by
  induction path with
  | nil => constructor <;> simp
  | @push xs mid r dst _ op prev =>
    obtain ⟨hf,hr,ht,hb⟩ := prev
    obtain ⟨hp,hd,hc,hg⟩ := op
    unfold State.total at ht
    have amount : 1 ≤ r.amount := by unfold Call.amount; omega
    have fees : 1 ≤ r.fees := by unfold Call.fees; omega
    constructor <;> simp [State.total] <;> omega

#assert_std_axioms Block.append Path.totals

/-! ## The emitted rows -/

private def wd (i : Nat) : WordLin := WordLin.word i
private def sl (i : Nat) : WordLin := WordLin.shift i (.sll 1)
private def sr (i : Nat) : WordLin := WordLin.shift i (.srl 63)

private theorem eval_sll (v : Word) : (ShiftOp.sll 1).eval v = v <<< 1 := rfl
private theorem eval_srl (v : Word) : (ShiftOp.srl 63).eval v = v >>> 63 := rfl

private theorem shl_xor (a b : Word) : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
  cases decide (i < 64) <;> cases decide (i < 1) <;> simp

/-- Words `x + y = s` as unsigned integers: the one-row wrapping addition of
    the region compiler, and a row stating that bit 63 carries nothing out. -/
def addRows (x y s : Nat) : List WordAndRow :=
  [⟨(sl y).xor (sl s), (sl x).xor (sl s),
      (((sl x).xor (sl y)).xor (sl s)).xor (((wd x).xor (wd y)).xor (wd s))⟩,
   ⟨(sr x).xor (sr s), (sr y).xor (sr s), ((sr x).xor (sr y)).xor (sr s)⟩]

/-- `flag = 1` when word `a` is nonzero and `0` otherwise, through an
    OR-prefix scan word. -/
def flagRows (a scan flag : Nat) : List WordAndRow :=
  [⟨wd a, (wd a).xor (sl scan), (sl scan).xor (wd scan)⟩,
   WordAndRow.eqLin (wd flag) (sr scan)]

/-- An exact sum has no carry out of the top bit, and conversely. -/
theorem top_carry (x y : Word) :
    ((x >>> 63 ^^^ (x + y) >>> 63) &&& (y >>> 63 ^^^ (x + y) >>> 63)) ^^^
        (x >>> 63 ^^^ y >>> 63 ^^^ (x + y) >>> 63) = 0#64 ↔
      x.toNat + y.toNat < 2 ^ 64 := by
  have bit : (x + y).getLsbD 63 = (x.getLsbD 63 ^^ (y.getLsbD 63 ^^ BitVec.carry 63 x y false)) :=
    BitVec.getLsbD_add (show 63 < 64 by decide) x y
  have width : BitVec.carry 64 x y false = false ↔ x.toNat + y.toNat < 2 ^ 64 := by
    rw [BitVec.carry_width]
    simp
  have step : BitVec.carry 64 x y false =
      (x.getLsbD 63).atLeastTwo (y.getLsbD 63) (BitVec.carry 63 x y false) :=
    BitVec.carry_succ 63 x y false
  rw [← width, step]
  constructor
  · intro h
    have h0 := congrArg (fun v : Word => v.getLsbD 0) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero, Nat.add_zero, bit] at h0
    revert h0
    cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> decide
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero]
    by_cases z : i = 0
    · subst z
      simp only [Nat.add_zero, bit]
      revert h
      cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> decide
    · have out : ∀ v : Word, v.getLsbD (63 + i) = false := fun v =>
        BitVec.getLsbD_of_ge v (63 + i) (by omega)
      simp [out]

theorem addRows_iff (x y s : Nat) (w : Nat → Word) :
    (∀ r ∈ addRows x y s, r.Sat w) ↔ (w s).toNat = (w x).toNat + (w y).toNat := by
  simp only [addRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    WordAndRow.Sat, sl, sr, wd, WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_word,
    eval_sll, eval_srl]
  have form : (((w y <<< 1 ^^^ w s <<< 1) &&& (w x <<< 1 ^^^ w s <<< 1)) ^^^
        (w x <<< 1 ^^^ w y <<< 1 ^^^ w s <<< 1 ^^^ (w x ^^^ w y ^^^ w s)) = 0#64) ↔
      Add64Eq (w x) (w y) (w s) := by
    unfold Add64Eq
    simp only [shl_xor, BitVec.xor_assoc]
  rw [form]
  constructor
  · rintro ⟨sum, top⟩
    have eq := add64_sound sum
    rw [eq] at top ⊢
    exact BitVec.toNat_add_of_lt ((top_carry _ _).mp top)
  · intro h
    have lt : (w x).toNat + (w y).toNat < 2 ^ 64 := by
      have := (w s).isLt
      omega
    have eq : w s = w x + w y :=
      BitVec.eq_of_toNat_eq (h.trans (BitVec.toNat_add_of_lt lt).symm)
    rw [eq]
    exact ⟨add64_complete _ _, (top_carry _ _).mpr lt⟩

theorem flagRows_sound {a scan flag : Nat} {w : Nat → Word}
    (h : ∀ r ∈ flagRows a scan flag, r.Sat w) : (w flag).toNat = cost (w a) := by
  simp only [flagRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    WordAndRow.sat_eqLin_iff] at h
  simp only [WordAndRow.Sat, sl, sr, wd, WordLin.eval_xor, WordLin.eval_shift,
    WordLin.eval_word, eval_sll, eval_srl] at h
  obtain ⟨scanRow, flagRow⟩ := h
  rw [← BitVec.xor_assoc] at scanRow
  rw [flagRow, orScan_srl63 scanRow]
  unfold cost
  by_cases z : w a = 0#64 <;> simp [z]

/-- Move `a` from the payer to the recipient and charge the word `fee`. -/
def transferRows (a fee debit p r f p' r' f' : Nat) : List WordAndRow :=
  addRows a fee debit ++ addRows p' debit p ++ addRows r a r' ++ addRows f fee f'

/-- Call `j`: amounts at words `3 + 2j` and `4 + 2j`, eleven fresh words from
    `12 + 11j`, entered at state words `p r f`. Word 11 is the constant one. -/
def callRows (j p r f : Nat) : List WordAndRow :=
  let c := 12 + 11 * j
  addRows c 11 (3 + 2 * j) ++
    transferRows (3 + 2 * j) 11 (c + 1) p r f (c + 2) (c + 3) (c + 4) ++
    flagRows (4 + 2 * j) (c + 5) (c + 6) ++
    transferRows (4 + 2 * j) (c + 6) (c + 7) (c + 2) (c + 3) (c + 4) (c + 8) (c + 9) (c + 10)

theorem callRows_sound {j p r f : Nat} {w : Nat → Word} (one : w 11 = 1#64)
    (h : ∀ row ∈ callRows j p r f, row.Sat w) :
    Legal ⟨w p, w r, w f⟩ ⟨w (3 + 2 * j), w (4 + 2 * j)⟩
      ⟨w (12 + 11 * j + 8), w (12 + 11 * j + 9), w (12 + 11 * j + 10)⟩ := by
  simp only [callRows, transferRows, List.forall_mem_append, addRows_iff] at h
  obtain ⟨⟨⟨pred, ⟨⟨debit, spend⟩, credit⟩, fee⟩, flag⟩, ⟨⟨debit', spend'⟩, credit'⟩, fee'⟩ := h
  have flagged := flagRows_sound flag
  have unit : (w 11).toNat = 1 := by rw [one]; rfl
  constructor
  · show 0 < (w (3 + 2 * j)).toNat
    omega
  all_goals simp only [Call.amount, Call.fees] <;> omega

/-- The registered payment program. Inputs are the three state words and
    eight amounts. Outputs are the three state words after the fourth call. -/
def paymentStep : WordCircuit :=
  { numWords := 56, inputWords := 11, outputOffset := 53, outputWords := 3,
    andRows := WordAndRow.eqLin (wd 11) (WordLin.const 1#64) ::
      (callRows 0 0 1 2 ++ callRows 1 20 21 22 ++ callRows 2 31 32 33 ++ callRows 3 42 43 44),
    mulRows := [] }

/-- **Every satisfying trace is a legal block.** No assumption is made about
    how the trace was produced. -/
theorem paymentStep_sound (w : Nat → Word) (h : paymentStep.Sat w) :
    Block ⟨w 0, w 1, w 2⟩ ⟨⟨w 3, w 4⟩, ⟨w 5, w 6⟩, ⟨w 7, w 8⟩, ⟨w 9, w 10⟩⟩
      ⟨w 53, w 54, w 55⟩ := by
  have rows := h.1
  simp only [paymentStep, List.forall_mem_cons, List.forall_mem_append,
    WordAndRow.sat_eqLin_iff, wd, WordLin.eval_word, WordLin.eval_const] at rows
  obtain ⟨one, ⟨⟨a, b⟩, c⟩, d⟩ := rows
  exact ⟨_, _, _, callRows_sound one a, callRows_sound one b, callRows_sound one c,
    callRows_sound one d⟩

#assert_std_axioms top_carry
#assert_std_axioms addRows_iff
#assert_std_axioms flagRows_sound
#assert_std_axioms callRows_sound
#assert_std_axioms paymentStep_sound

/-- Instance check, not a theorem about the construction: the emitted bytes
    of this one circuit decode back to it. -/
theorem paymentStep_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg paymentStep) = .ok paymentStep := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms paymentStep_decode

/-! ## The payment cycle as an instance of the general induction -/

/-- The ports `Program::from_lean_wprg` derives from the header. -/
def ports : Ports := ⟨[0, 1, 2], [53, 54, 55], [3, 4, 5, 6, 7, 8, 9, 10], []⟩

def State.words (s : State) : List Word := [s.payer, s.recipient, s.fees]

def Ops.words (o : Ops) : List Word :=
  [o.a.x, o.a.y, o.b.x, o.b.y, o.c.x, o.c.y, o.d.x, o.d.y]

theorem State.words_inj {s t : State} (h : s.words = t.words) : s = t := by
  cases s
  cases t
  simp only [State.words, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The registered relation of the emitted circuit relates only legal
    blocks, for every state, published words and successor. -/
theorem relation_block {s x t : List Word} (h : Relation paymentStep ports s x t) :
    ∃ (src dst : State) (ops : Ops),
      s = src.words ∧ x = ops.words ∧ t = dst.words ∧ Block src ops dst := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := h
  exact ⟨⟨w 0, w 1, w 2⟩, ⟨w 53, w 54, w 55⟩,
    ⟨⟨w 3, w 4⟩, ⟨w 5, w 6⟩, ⟨w 7, w 8⟩, ⟨w 9, w 10⟩⟩, rfl, rfl, rfl, paymentStep_sound w sat⟩

theorem executed_path {init : State} {es : List Entry} {t : List Word}
    (h : Executed (Relation paymentStep ports) init.words es t) :
    ∃ (final : State) (calls : List Call),
      t = final.words ∧ calls.length = 4 * es.length ∧ Path init calls final := by
  induction h with
  | nil => exact ⟨init, [], rfl, rfl, .nil⟩
  | push _ rel ih =>
    obtain ⟨mid, calls, eq, len, path⟩ := ih
    obtain ⟨src, dst, ops, hs, _, ht, block⟩ := relation_block rel
    have same : src = mid := State.words_inj (hs.symm.trans eq)
    subst same
    refine ⟨dst, calls ++ ops.calls, ht, ?_, block.append path⟩
    simp only [List.length_append, List.length_cons, len, Ops.calls, List.length_nil]
    omega

variable {A ι : Type} {H : Compress} {G : Combine} {k : Keys ι} {p : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : CycleCounter.Counter} {coins : List LineFold.E}

/-- **The payment cycle**, as the instance of `CycleSound.reaches_chain` at
    the relation of the emitted circuit, for a registration without a Join
    key. Undischarged premise: `Residual`. -/
theorem payments
    (res : Residual (Relation paymentStep ports) (fun _ _ _ _ => False) H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Relation paymentStep ports) (fun _ _ _ _ => False) H G k p κ
      count coins)
    (init : State) (start : e.start a = init.words) :
    e.sfq a ∧ ∃ (final : State) (calls : List Call),
      f.state = final.words ∧ calls.length = 4 * value count ∧
      Path init calls final ∧ Totals init calls final ∧
      final.total = init.total ∧
      final.payer.toNat + 8 * value count ≤ init.payer.toNat := by
  obtain ⟨sfq, es, n, exec, _⟩ := reaches_chain res ok clean
  rw [start] at exec
  obtain ⟨final, calls, eq, len, path⟩ := executed_path exec
  have totals := path.totals
  have strict := totals.strict
  exact ⟨sfq, final, calls, eq, by omega, path, totals, totals.conserved, by omega⟩

#assert_std_axioms relation_block
#assert_std_axioms executed_path
#assert_std_axioms payments

end PanZk.Zkvm.CyclePayment

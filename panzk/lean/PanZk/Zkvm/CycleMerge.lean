import PanZk.Zkvm.CyclePayment

/-!
# Merging payment shards: the join program of a payment tree

`mergeJoin` is the program a payment registration gives its Join key: the
declared input state is the left book `[payer, recipient, fees]` followed by
the right book, and the output book is their word-wise sum as unsigned
integers. `CyclePaymentEmit` writes its `WPRG` bytes to
`dsig-v2/crates/dsig-sheetpan/descriptors/cycle_merge.wprg`.

`mergeJoin_sound` holds for every word trace of the emitted rows: no balance
wraps. `merged_payments` is the instance of `CycleSound.reaches` at the
relations of the two emitted circuits (`paymentStep` for a Step,
`mergeJoin` for a Join): outside the failure event an accepted receipt is the
root of a tree of shards, each started at the registered book, advanced by
legal calls and merged pairwise, with payments continuing on merged books.
The total over the three balances is the registered total times the number
of leaves. It inherits the undischarged `CycleSound.Residual`.

Regenerate from panzk/lean with
`lake env lean -M 12000 --run PanZk/Zkvm/CyclePaymentEmit.lean ../../dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

namespace PanZk.Zkvm.CycleMerge

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleCounter (Word value)
open PanZk.Zkvm.CycleSound
open PanZk.Zkvm.CyclePayment

set_option autoImplicit false

/-! ## Shards over the unsigned integers -/

/-- Two books become one. No word wraps: these are equations between
    natural numbers. -/
structure Merged (l r t : State) : Prop where
  payer : t.payer.toNat = l.payer.toNat + r.payer.toNat
  recipient : t.recipient.toNat = l.recipient.toNat + r.recipient.toNat
  fees : t.fees.toNat = l.fees.toNat + r.fees.toNat

/-- A book reached from `leaves` copies of `init` by legal calls and pairwise
    merges, in any tree shape, with every call made along the way. -/
inductive Shards (init : State) : State → Nat → List Call → Prop where
  | leaf : Shards init init 1 []
  | pay {s n xs r t} : Shards init s n xs → Legal s r t → Shards init t n (xs ++ [r])
  | merge {a b c n m xs ys} : Shards init a n xs → Shards init b m ys → Merged a b c →
      Shards init c (n + m) (xs ++ ys)

theorem Shards.block {init s t : State} {n : Nat} {xs : List Call} {x : Ops}
    (h : Shards init s n xs) (block : Block s x t) : Shards init t n (xs ++ x.calls) := by
  obtain ⟨i, j, k, a, b, c, d⟩ := block
  simpa [Ops.calls] using ((((h.pay a).pay b).pay c).pay d)

/-- What a tree of shards conserves and accumulates. -/
structure ShardTotals (init : State) (n : Nat) (xs : List Call) (t : State) : Prop where
  conserved : t.total = n * init.total
  fees : t.fees.toNat = n * init.fees.toNat + (xs.map Call.fees).sum
  received : t.recipient.toNat = n * init.recipient.toNat + (xs.map Call.amount).sum

theorem Shards.totals {init t : State} {n : Nat} {xs : List Call} (h : Shards init t n xs) :
    ShardTotals init n xs t := by
  induction h with
  | leaf => constructor <;> simp
  | pay _ op prev =>
    obtain ⟨ht, hf, hr⟩ := prev
    obtain ⟨_, hd, hc, hg⟩ := op
    unfold State.total at ht
    constructor <;> simp only [State.total, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] <;> omega
  | merge _ _ m left right =>
    obtain ⟨lt, lf, lr⟩ := left
    obtain ⟨rt, rf, rr⟩ := right
    obtain ⟨mp, mr, mf⟩ := m
    unfold State.total at lt rt
    constructor <;> simp only [State.total, List.map_append, List.sum_append, Nat.add_mul] <;>
      omega

#assert_std_axioms Shards.block Shards.totals

/-! ## The emitted rows -/

/-- The registered merge program. Inputs are the left book then the right
    book. Outputs are the merged book. It publishes nothing. -/
def mergeJoin : WordCircuit :=
  { numWords := 9, inputWords := 6, outputOffset := 6, outputWords := 3,
    andRows := addRows 0 3 6 ++ addRows 1 4 7 ++ addRows 2 5 8,
    mulRows := [] }

/-- **Every satisfying trace adds the two books exactly.** No assumption is
    made about how the trace was produced. -/
theorem mergeJoin_sound (w : Nat → Word) (h : mergeJoin.Sat w) :
    Merged ⟨w 0, w 1, w 2⟩ ⟨w 3, w 4, w 5⟩ ⟨w 6, w 7, w 8⟩ := by
  have rows := h.1
  simp only [mergeJoin, List.forall_mem_append, addRows_iff] at rows
  obtain ⟨⟨payer, recipient⟩, fees⟩ := rows
  exact ⟨payer, recipient, fees⟩

#assert_std_axioms mergeJoin_sound

/-- Instance check, not a theorem about the construction: the emitted bytes
    of this one circuit decode back to it. -/
theorem mergeJoin_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg mergeJoin) = .ok mergeJoin := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms mergeJoin_decode

/-! ## The payment tree as an instance of the general induction -/

/-- The ports the join lowering derives from the header: the declared
    inputs are two states of `outputWords` words each. -/
def mergePorts : Ports := ⟨[0, 1, 2, 3, 4, 5], [6, 7, 8], [], []⟩

/-- The registered join relation of the emitted circuit relates only merged
    books, for every pair of books and every successor. -/
theorem relation_merge {a b : State} {x t : List Word}
    (h : JoinRelation mergeJoin mergePorts a.words b.words x t) :
    ∃ c : State, x = [] ∧ t = c.words ∧ Merged a b c := by
  obtain ⟨w, sat, _, hin, rfl, rfl⟩ := h
  have m := mergeJoin_sound w sat
  cases a
  cases b
  simp only [mergePorts, List.map, State.words, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at hin
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hin
  exact ⟨⟨w 6, w 7, w 8⟩, rfl, rfl, m⟩

/-- Leaves of a tree of receipts. -/
def leaves : Log → Nat
  | .leaf _ => 1
  | .step p _ _ => leaves p
  | .join l r _ _ => leaves l + leaves r

/-- Step nodes of a tree of receipts. -/
def steps : Log → Nat
  | .leaf _ => 0
  | .step p _ _ => steps p + 1
  | .join l r _ _ => steps l + steps r

/-- A binary tree has one more leaf than it has Joins. -/
theorem leaves_steps (log : Log) : leaves log + steps log = log.size + 1 := by
  induction log with
  | leaf => rfl
  | step p _ _ ih => simp only [leaves, steps, Log.size]; omega
  | join l r _ _ hl hr => simp only [leaves, steps, Log.size]; omega

theorem run_shards {init : State} {log : Log} {t : List Word}
    (h : Run (Relation paymentStep ports) (JoinRelation mergeJoin mergePorts) (· = init.words) log t) :
    ∃ (final : State) (calls : List Call), t = final.words ∧
      Shards init final (leaves log) calls ∧ calls.length = 4 * steps log := by
  induction h with
  | leaf st => exact ⟨init, [], st, .leaf, rfl⟩
  | step _ rel ih =>
    obtain ⟨mid, calls, eq, sh, len⟩ := ih
    obtain ⟨src, dst, ops, hs, _, ht, block⟩ := relation_block rel
    have same : src = mid := State.words_inj (hs.symm.trans eq)
    subst same
    refine ⟨dst, calls ++ ops.calls, ht, sh.block block, ?_⟩
    simp only [List.length_append, len, Ops.calls, List.length_cons, List.length_nil, steps]
    omega
  | join _ _ rel ihl ihr =>
    obtain ⟨a, xs, ea, sa, la⟩ := ihl
    obtain ⟨b, ys, eb, sb, lb⟩ := ihr
    subst ea
    subst eb
    obtain ⟨c, _, ht, m⟩ := relation_merge rel
    refine ⟨c, xs ++ ys, ht, .merge sa sb m, ?_⟩
    simp only [List.length_append, la, lb, steps]
    omega

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : KeyList ι} {p : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : CycleCounter.Counter} {coins : List LineFold.E}

/-- **The payment tree**, as the instance of `CycleSound.reaches` at the
    relations of the two emitted circuits. Outside the failure event the
    accepted state is a book reached from copies of the registered book by
    legal calls and pairwise merges; the tree has `value count` Step and Join
    nodes, four calls per Step, and the balances total the registered total
    once per leaf. `start` says the registration's only start is the words
    of `init`; the receiver's registration discharges it. Undischarged
    premise: `Residual`. -/
theorem merged_payments
    (res : Residual (Relation paymentStep ports) (JoinRelation mergeJoin mergePorts) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Relation paymentStep ports) (JoinRelation mergeJoin mergePorts)
      L H G k p κ count coins)
    (init : State) (start : ∀ s, e.start a s → s = init.words) :
    ∃ (log : Log) (final : State) (calls : List Call),
      log.digest L H G = f.digest ∧ f.state = final.words ∧
      leaves log + steps log = value count + 1 ∧ calls.length = 4 * steps log ∧
      Shards init final (leaves log) calls ∧ ShardTotals init (leaves log) calls final := by
  obtain ⟨log, n, run, d⟩ := reaches res ok clean
  obtain ⟨final, calls, eq, sh, len⟩ := run_shards (run.weaken start)
  exact ⟨log, final, calls, d, eq, by rw [leaves_steps, n], len, sh, sh.totals⟩

#assert_std_axioms relation_merge
#assert_std_axioms run_shards
#assert_std_axioms merged_payments

end PanZk.Zkvm.CycleMerge

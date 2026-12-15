import PaymentBook
import PanZk.Zkvm.JournalCheckpoint
import PanZk.Zkvm.SemVmRefine

/-! The arithmetic slices are taken directly from the registered book.
The surrounding Arena reads and three hashes remain extraction obligations. -/
namespace PanZk.Zkvm.PaymentCheckpoint

open SemVmRegionsEmit SemVmRefine JournalCheckpoint JournalInduction
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev W := BitVec 64
structure Account where
  payer : W
  recipient : W
  nonce : W

def pay (s : Account) (a : W) : Account :=
  ⟨s.payer - (a + 1#64), s.recipient + a, s.nonce + 1#64⟩

structure Safe (s : Account) (a : W) : Prop where
  positive : a ≠ 0#64
  debit : a + 1#64 ≠ 0#64
  enough : (a + 1#64).toNat ≤ s.payer.toNat
  credit : s.recipient.toNat ≤ (s.recipient + a).toNat
  fees : s.nonce + 1#64 ≠ 0#64

private theorem mask (b : Bool) : (maskOf b).getLsbD 0 = b := by cases b <;> rfl

private theorem trapVals (es : ESt) (b : Bool) :
    (trapOp b es).vals = es.vals := by cases b <;> rfl

private theorem trapOK (es : ESt) (b : Bool) :
    (trapOp (es.runs (maskOf b)) es).status = 0#64 ↔ es.status = 0#64 ∧ b = false := by
  unfold ESt.runs
  rw [mask]
  by_cases h : es.status = 0#64 <;> cases b <;> simp [trapOp,h]

private theorem pushOK (es : ESt) (x : W) :
    (es.push x).status = 0#64 ↔ es.status = 0#64 := by rfl

private theorem pushVals (es : ESt) (x : W) :
    (es.push x).vals = es.vals ++ [x] := by rfl

/-- Start immediately after the owner-key read. The prefix of slots
includes the single-entry zero guard when applicable. -/
def ready (pair : Bool) (a b : W) (s : Account) (k : W × W × W × W)
    (es : ESt) : ESt :=
  {es with vals := [a,b] ++ (if pair then [] else [0#64]) ++
    [1#64,0#64,1#64,0x4452475041590001#64,s.payer,s.recipient,s.nonce,
     0#64,0#64,2#64,k.1,k.2.1,k.2.2.1,k.2.2.2] }

def slice (pair : Bool) :=
  ((paymentRegion pair).ops.drop (if pair then 10 else 12)).take (if pair then 32 else 16)

def run (pair : Bool) (a b : W) (s : Account) (k : W × W × W × W) (es : ESt) :=
  ((slice pair).foldl estepX (ready pair a b s k es, [])).1

private theorem singleOps : slice false =
    [.isZero 0,.trap 17,.const 1#64,.add 0 18,.isZero 19,.trap 20,.ltu 7 19,.trap 21,
     .sub 7 19,.add 8 0,.ltu 23 8,.trap 24,.const 1#64,.add 9 25,.isZero 26,.trap 27] := rfl

theorem single (a b : W) (s : Account) (k : W × W × W × W) (es : ESt)
    (ok : (run false a b s k es).status = 0#64) :
    Safe s a ∧ (run false a b s k es).v 22 = (pay s a).payer ∧
      (run false a b s k es).v 23 = (pay s a).recipient ∧
      (run false a b s k es).v 26 = (pay s a).nonce := by
  simp only [run,singleOps,ready,List.foldl_cons,List.foldl_nil,estepX,estep,
    ESt.v,trapOK,pushOK,pushVals,trapVals,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
    List.nil_append,List.cons_append,Option.getD_some, Bool.false_eq_true, ite_false,
    decide_eq_false_iff_not, Nat.not_lt,pay] at ok ⊢
  obtain ⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,hd⟩,he⟩ := ok
  exact ⟨⟨of_decide_eq_false ha,hb,hc,hd,he⟩,trivial,trivial,trivial⟩

private theorem pairOps : slice true =
    [.isZero 0,.trap 16,.const 1#64,.add 0 17,.isZero 18,.trap 19,.ltu 6 18,.trap 20,
     .sub 6 18,.add 7 0,.ltu 22 7,.trap 23,.const 1#64,.add 8 24,.isZero 25,.trap 26,
     .isZero 1,.trap 27,.const 1#64,.add 1 28,.isZero 29,.trap 30,.ltu 21 29,.trap 31,
     .sub 21 29,.add 22 1,.ltu 33 22,.trap 34,.const 1#64,.add 25 35,.isZero 36,.trap 37] := rfl

theorem pair (a b : W) (s : Account) (k : W × W × W × W) (es : ESt)
    (ok : (run true a b s k es).status = 0#64) :
    Safe s a ∧ Safe (pay s a) b ∧ (run true a b s k es).v 32 = (pay (pay s a) b).payer ∧
      (run true a b s k es).v 33 = (pay (pay s a) b).recipient ∧
      (run true a b s k es).v 36 = (pay (pay s a) b).nonce := by
  simp only [run,pairOps,ready,List.foldl_cons,List.foldl_nil,estepX,estep,
    ESt.v,trapOK,pushOK,pushVals,trapVals,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
    List.nil_append,List.cons_append,Option.getD_some, ite_true,
    decide_eq_false_iff_not, Nat.not_lt,pay] at ok ⊢
  obtain ⟨⟨⟨⟨⟨prev,pa⟩,pb⟩,pc⟩,pd⟩,pe⟩ := ok
  obtain ⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,hd⟩,he⟩ := prev
  exact ⟨⟨of_decide_eq_false ha,hb,hc,hd,he⟩,⟨pa,pb,pc,pd,pe⟩,trivial,trivial,trivial⟩

/-- Exact debits, receipts and unit fees in natural numbers. -/
structure Exact (s t : Account) (amount fees : Nat) : Prop where
  debit : t.payer.toNat + amount + fees = s.payer.toNat
  credit : t.recipient.toNat = s.recipient.toNat + amount
  nonce : t.nonce.toNat = s.nonce.toNat + fees

theorem Exact.conserves {s t : Account} {a n : Nat} (h : Exact s t a n) :
    t.payer.toNat + t.recipient.toNat + t.nonce.toNat =
      s.payer.toNat + s.recipient.toNat + s.nonce.toNat := by
  obtain ⟨_,_,_⟩ := h
  omega

theorem Exact.comp {s t u : Account} {a b m n : Nat}
    (h : Exact s t a m) (k : Exact t u b n) : Exact s u (a + b) (m + n) := by
  obtain ⟨_,_,_⟩ := h
  obtain ⟨_,_,_⟩ := k
  constructor <;> omega

private theorem succ_eq (x : W) (ok : x + 1#64 ≠ 0#64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [Ne,BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_one (by decide), BitVec.toNat_zero] at ok
  rw [BitVec.toNat_add, BitVec.toNat_one (by decide)]
  exact Nat.mod_eq_of_lt (by omega)

theorem Safe.exact {s : Account} {a : W} (h : Safe s a) : Exact s (pay s a) a.toNat 1 := by
  have debit := succ_eq _ h.debit
  have enough := h.enough
  have credit := h.credit
  rw [BitVec.toNat_add] at credit
  constructor
  · change (s.payer - (a + 1#64)).toNat + _ + _ = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr enough)]
    omega
  · exact BitVec.toNat_add_of_lt (by omega)
  · exact succ_eq _ h.fees

abbrev Key := W × W × W × W

inductive Order where
  | one (amount : W)
  | two (first second : W)

def Order.amount : Order → Nat
  | .one a => a.toNat
  | .two a b => a.toNat + b.toNat

def Order.fees : Order → Nat
  | .one _ => 1
  | .two _ _ => 2

/-- For a pair the intermediate state must realize the first debit
before the second one. A total alone would lose this information. -/
def Ordered (s t : Account) : Order → Prop
  | .one a => a ≠ 0#64 ∧ Exact s t a.toNat 1
  | .two a b => a ≠ 0#64 ∧ b ≠ 0#64 ∧
      ∃ mid, Exact s mid a.toNat 1 ∧ Exact mid t b.toNat 1

structure Payment (s t : Account) (op : Order) : Prop where
  ordered : Ordered s t op
  total : Exact s t op.amount op.fees
  conservation : t.payer.toNat + t.recipient.toNat + t.nonce.toNat =
    s.payer.toNat + s.recipient.toNat + s.nonce.toNat

def evalPayment (op : Order) (s : Account) (k : Key) (es : ESt) : ESt :=
  match op with
  | .one a => run false a 0#64 s k es
  | .two a b => run true a b s k es

def output (op : Order) (es : ESt) : Account :=
  match op with
  | .one _ => ⟨es.v 22, es.v 23, es.v 26⟩
  | .two _ _ => ⟨es.v 32, es.v 33, es.v 36⟩

theorem arithmetic (op : Order) (s : Account) (k : Key) (es : ESt)
    (ok : (evalPayment op s k es).status = 0#64) :
    Payment s (output op (evalPayment op s k es)) op := by
  cases op with
  | one a =>
    obtain ⟨safe,x,y,z⟩ := single a 0#64 s k es ok
    simp only [output,evalPayment,x,y,z]
    exact ⟨⟨safe.positive,safe.exact⟩,safe.exact,safe.exact.conserves⟩
  | two a b =>
    obtain ⟨fst,snd,x,y,z⟩ := pair a b s k es ok
    simp only [output,evalPayment,x,y,z]
    have both := fst.exact.comp snd.exact
    exact ⟨⟨fst.positive,snd.positive,pay s a,fst.exact,snd.exact⟩,both,both.conserves⟩

variable {S D : Type}

/-- The hash and operation projection are fixed by the receiver. The
statement type can retain its trace shape and all the book commitments. -/
structure Binding (S D : Type) where
  requested : Order → S → Prop
  account : Key → Account → D
  join : D → D → D
  pre : S → D
  settled : S → D
  cone : Nat

def policy (b : Binding S D) : Policy S D D Order where
  pins := b.requested
  pre := b.pre
  settled := b.settled
  pair := b.join
  cone := b.cone
  legal := fun op before after =>
    ∃ k s t, b.account k s = before ∧ b.account k t = after ∧ Payment s t op

/-- The as-yet unproved part of the execution correspondence. Recover
the account and key read from the heap, a successful arithmetic slice,
and the two account hashes and final join used for settlement. This
premise mentions neither the proposed successor nor payment correctness. -/
def Extracts (r : Registry S D) (b : Binding S D) : Prop :=
  ∀ op x, b.requested op x → r.valid x →
    ∃ (k : Key) (s : Account) (es : ESt),
      (evalPayment op s k es).status = 0#64 ∧
      b.settled x = b.join (b.account k s) (b.account k (output op (evalPayment op s k es)))

theorem realizes {r : Registry S D} {b : Binding S D} (extract : Extracts r b) :
    Realizes r (policy b) := by
  intro op x requested valid
  obtain ⟨k,s,es,ok,hash⟩ := extract op x requested valid
  exact ⟨_,_,hash,k,s,_,rfl,rfl,arithmetic op s k es ok⟩

theorem native_payments {r : Registry S D} {b : Binding S D}
    {base c : Cursor D D} {xs : List (Entry S D Order)}
    (extract : Extracts r b) (h : Prepared r (policy b) base xs c)
    (valid : Native r xs) :
    Path (policy b) base.state xs c.state ∨
    Located r (policy b) base xs (PairClash (policy b)) :=
  native_path (realizes extract) h valid

theorem recursive_payments {r : Registry S D} {b : Binding S D}
    {base c : Cursor D D} {xs : List (Entry S D Order)}
    (extract : Extracts r b) (h : Prepared r (policy b) base xs c)
    (ok : r.accepted c.count.toNat c.digest) :
    Accepted r base ∧ Path (policy b) base.state xs c.state ∨
    Located r (policy b) base xs :=
  recursive_path (realizes extract) h ok

def amount (xs : List (Entry S D Order)) := (xs.map fun e => e.op.amount).sum
def fees (xs : List (Entry S D Order)) := (xs.map fun e => e.op.fees).sum

/-- A clash on a concrete intermediate state in the suffix. The
account key is part of the preimage, even at identical balances. -/
def AccountClash (b : Binding S D) (k : Key) (s : Account) (xs : List (Entry S D Order)) : Prop :=
  ∃ front e rest mid k' t,
    xs = front ++ e :: rest ∧ Exact s mid (amount front) (fees front) ∧
    (k,mid) ≠ (k',t) ∧ b.account k mid = b.account k' t

/-- An opening of the starting checkpoint suffices for the mathematical
argument. Receivers need not know it. The key stays fixed and the amount
and fee totals are exact across arbitrary mixtures of single and double
payments unless an account commitment has two different openings. -/
theorem aggregate {b : Binding S D} {k : Key} {s : Account}
    {xs : List (Entry S D Order)} {finish : D}
    (h : Path (policy b) (b.account k s) xs finish) :
    (∃ t, b.account k t = finish ∧ Exact s t (amount xs) (fees xs)) ∨
    AccountClash b k s xs := by
  induction h with
  | nil => exact .inl ⟨s,rfl,by constructor <;> simp [amount, fees]⟩
  | @snoc ys prior e _ step ih =>
    obtain ⟨k',u,v,eq,final,payment⟩ := step
    rcases ih with ⟨mid,before,total⟩ | clash
    · by_cases same : (k,mid) = (k',u)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        left
        refine ⟨v,final,?_⟩
        simpa [amount,fees] using total.comp payment.total
      · exact .inr ⟨ys,e,[],mid,k',u,rfl,total,same,before.trans eq.symm⟩
    · obtain ⟨front,y,rest,mid,j,t,rfl,tot,ne,eq⟩ := clash
      exact .inr ⟨front,y,rest ++ [e],mid,j,t,by simp,tot,ne,eq⟩

#assert_std_axioms single pair Exact.conserves Exact.comp Safe.exact arithmetic
  realizes native_payments recursive_payments aggregate

end PanZk.Zkvm.PaymentCheckpoint

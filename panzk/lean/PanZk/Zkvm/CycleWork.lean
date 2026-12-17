import PanZk.Zkvm.CycleSound

/-!
# Ordered payment work at each SCY1 edge

The older CycleSound proof repeats verification of a fixed application
anchor. Here we start there and thread the three mutable payment words
and a running digest through each extracted edge. The verification count
still counts edges. Each such edge executes four calls, each with a
mandatory transfer and an optional second transfer.
-/
namespace PanZk.Zkvm.CycleWork
open PanZk.Zkvm.CycleSound PanZk.Zkvm.LineFold

set_option autoImplicit false

/-- The two checked sum equations from cycle_work.rs, on 64-bit words.
    The top bit of next carry is zero because the shift is logical. -/
def CheckedAdd (x y s : Word) : Prop :=
  let c := x ^^^ y ^^^ s
  c &&& 1 = 0 ∧ (x ^^^ s) &&& (y ^^^ s) = c ^^^ ((x >>> 1) ^^^ (y >>> 1) ^^^ (s >>> 1))

private theorem carry_bit (x y s b d : Bool)
    (prev : (x ^^ y ^^ s) = b)
    (row : ((x ^^ s) && (y ^^ s)) = ((x ^^ y ^^ s) ^^ d)) :
    d = x.atLeastTwo y b := by
  revert prev row
  cases x <;> cases y <;> cases s <;> cases b <;> cases d <;> decide

theorem CheckedAdd.sound {x y s : Word} (ok : CheckedAdd x y s) :
    s.toNat = x.toNat + y.toNat := by
  obtain ⟨lo,row⟩ := ok
  have carries (i : Nat) :
      (x ^^^ y ^^^ s).getLsbD i = BitVec.carry i x y false := by
    induction i with
    | zero =>
      have h := congrArg (fun w : Word => w.getLsbD 0) lo
      simpa using h
    | succ i ih =>
      have h := congrArg (fun w : Word => w.getLsbD i) row
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor,
        BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i] at h
      rw [BitVec.carry_succ]
      simp only [BitVec.getLsbD_xor] at ih ⊢
      exact carry_bit _ _ _ _ _ ih h
  have exactSum : s = x + y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add hi, ← carries]
    simp only [BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl
  have top := carries 64
  rw [BitVec.carry_width, BitVec.getLsbD_eq_getMsbD] at top
  simp at top
  rw [exactSum, BitVec.toNat_add_of_lt top]

private theorem uniform_bits {m : Word} (rot : m = m.rotateRight 1) (i : Nat) (hi : i < 64) :
    m.getLsbD i = m.getLsbD 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := congrArg (fun w : Word => w.getLsbD i) rot
    simp only [BitVec.getLsbD_rotateRight_of_lt (by decide : 1 < 64),
      Nat.add_comm 1 i, show i < 64 - 1 by omega, ite_true] at h
    exact h.symm.trans (ih (by omega))

structure State where
  payer : Word
  recipient : Word
  fees : Word
  deriving DecidableEq

def State.total (s : State) := s.payer.toNat + s.recipient.toNat + s.fees.toNat

structure Mask (amount mask flag : Word) : Prop where
  uniform : mask = mask.rotateRight 1
  bit : flag = mask &&& 1
  enabled : mask &&& amount = amount


/-- One of the eight transfer slots in an application edge. -/
structure Slot (before after : State) (amount flag pred debit : Word) : Prop where
  positive : CheckedAdd pred flag amount
  gross : CheckedAdd amount flag debit
  spend : CheckedAdd after.payer debit before.payer
  credit : CheckedAdd before.recipient amount after.recipient
  fee : CheckedAdd before.fees flag after.fees

def cost (amount : Word) : Nat := if amount = 0 then 0 else 1

theorem Mask.flag_eq {s t a m f p d} (g : Mask a m f) (slot : Slot s t a f p d) : f.toNat = cost a := by
  have field : m = 0#64 ∨ m = BitVec.allOnes 64 := by
    cases e : m.getLsbD 0 with
    | false =>
      left
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [uniform_bits g.uniform i hi,e,BitVec.getLsbD_zero]
    | true =>
      right
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [uniform_bits g.uniform i hi,e,BitVec.getLsbD_allOnes,decide_eq_true hi]
  rcases field with h|h
  · have disabled : a = 0#64 := by rw [← g.enabled,h,BitVec.zero_and]
    rw [g.bit,h,disabled]
    rfl
  · have one : f.toNat = 1 := by rw [g.bit,h,BitVec.allOnes_and]; rfl
    have sum := slot.positive.sound
    have nz : a ≠ 0 := by
      intro z
      rw [z] at sum
      change 0 = _ at sum
      omega
    unfold cost
    split <;> simp_all


structure Call where
  x : Word
  y : Word
  deriving DecidableEq

def Call.amount (r : Call) := r.x.toNat + r.y.toNat
def Call.fees (r : Call) := 1 + cost r.y

/-- Mandatory x, optional y. Each amount must fit including its fee.
    The intermediate state is a witness, not an arithmetic oracle. -/
def CallRows (src : State) (r : Call) (dst : State) : Prop :=
  ∃ mid m f p d q e, Slot src mid r.x 1 p d ∧ Mask r.y m f ∧ Slot mid dst r.y f q e

/-- Natural-number semantics over actual 64-bit endpoints. -/
structure Legal (src : State) (r : Call) (dst : State) : Prop where
  mandatory : 0 < r.x.toNat
  debit : src.payer.toNat = dst.payer.toNat + r.amount + r.fees
  credit : dst.recipient.toNat = src.recipient.toNat + r.amount
  charge : dst.fees.toNat = src.fees.toNat + r.fees

theorem CallRows.sound {s t : State} {r : Call} (h : CallRows s r t) : Legal s r t := by
  obtain ⟨mid, m, f, p, d, q, e, a, mask, b⟩ := h
  have one : (1 : Word).toNat = 1 := rfl
  have x := a.positive.sound
  have fee := mask.flag_eq b
  have xa := a.gross.sound
  have ya := b.gross.sound
  have x1 := a.spend.sound
  have x2 := a.credit.sound
  have x3 := a.fee.sound
  have y1 := b.spend.sound
  have y2 := b.credit.sound
  have y3 := b.fee.sound
  constructor
  · omega
  all_goals simp only [Call.amount,Call.fees] <;> omega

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
  ∃ i j k, CallRows start ops.a i ∧ CallRows i ops.b j ∧
    CallRows j ops.c k ∧ CallRows k ops.d stop

theorem Block.append {s m t : State} {xs : List Call} {x : Ops}
    (block : Block m x t) (path : Path s xs m) : Path s (xs ++ x.calls) t := by
  obtain ⟨i,j,k,a,b,c,d⟩ := block
  simpa [Ops.calls] using ((((path.push a.sound).push b.sound).push c.sound).push d.sound)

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

#assert_std_axioms CheckedAdd.sound Mask.flag_eq CallRows.sound Block.append Path.totals

abbrev Hash := Fin 4 → Word

/-- The three field values in a block record are supplied by the receiver
    when checking a specific ordered request. They also occur in the
    extracted block. -/
structure Entry where
  ops : Ops
  after : State
  deriving DecidableEq

structure Frame where
  balances : State
  digest : Hash

def genesis (s : State) : Frame := ⟨s,fun _ => 0⟩

structure Input where
  previous : Hash
  index : Nat
  entry : Entry

/-- A fixed tagged compression of the prior digest, 1-based u32 index,
    eight amounts and post-state. We reason about its inputs, not about
    the cryptographic quality of the chosen permutation. -/
abbrev Compress := Input → Hash

/-- Most recent entry first, permitting backward extraction. -/
def rolling (H : Compress) : List Entry → Hash
  | [] => fun _ => 0
  | e :: es => H ⟨rolling H es,es.length+1,e⟩

def calls (entries : List Entry) := entries.reverse.flatMap (fun e => e.ops.calls)

theorem calls_length (entries : List Entry) : (calls entries).length = 4 * entries.length := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    change (es.reverse.flatMap fun b => b.ops.calls).length = _ at ih
    simp only [calls,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_append,List.length_cons,ih]
    change 4*es.length + 4 = _
    omega

def Clash (H : Compress) (left right : List Entry) : Prop :=
  ∃ suffix x y xs ys, left = suffix ++ x :: xs ∧ right = suffix ++ y :: ys ∧
    xs.length = ys.length ∧
    let a : Input := ⟨rolling H xs, xs.length+1, x⟩
    let b : Input := ⟨rolling H ys, ys.length+1, y⟩
    a ≠ b ∧ H a = H b

theorem unroll (H : Compress) (left right : List Entry) (len : left.length = right.length)
    (eq : rolling H left = rolling H right) : left = right ∨ Clash H left right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons x xs ih =>
    cases right with
    | nil => simp at len
    | cons y ys =>
      have same : xs.length = ys.length := by simpa using len
      by_cases pre : (⟨rolling H xs,xs.length+1,x⟩ : Input) = ⟨rolling H ys,ys.length+1,y⟩
      · obtain ⟨prev,_,rfl⟩ := Input.mk.inj pre
        rcases ih ys same prev with rfl | ⟨tail,u,v,us,vs,hl,hr,mismatch⟩
        · exact .inl rfl
        · exact .inr ⟨x::tail,u,v,us,vs,by simp only [hl,List.cons_append],
            by simp only [hr,List.cons_append],mismatch⟩
      · exact .inr ⟨[],x,y,xs,ys,rfl,rfl,same,pre,eq⟩

/-- Each receipt's new state is the very state the next call consumes. -/
inductive Executed (s : State) : List Entry → State → Prop where
  | nil : Executed s [] s
  | push {es m t ops} : Executed s es m → Block m ops t →
      Executed s (⟨ops,t⟩ :: es) t

theorem Executed.path {s t : State} {es : List Entry} (h : Executed s es t) :
    Path s (calls es) t := by
  induction h with
  | nil => exact .nil
  | push _ block ih => simpa [calls] using block.append ih

variable {A : Type}

/-- One fixed anchor determines the authorized starting balances
    through the first SFQ1 receipt. Each later frame may differ. -/
structure Work (A : Type) where
  initial : A → State
  sfq : A → Prop
  shell : List E → Digest → A → Frame → Word → Carry → Prop
  pending : List E → Digest → A → Frame → Word → Carry → Point → E → E → Prop

def Reaches (H : Compress) (e : Work A) (a : A) (f : Frame) (n : Word) : Prop :=
  e.sfq a ∧ ∃ es, es.length = n.toNat ∧ Executed (e.initial a) es f.balances ∧
    rolling H es = f.digest

/-- Local extraction under one registration, including the statement
    links for the preceding frame. The digest and outgoing balances must
    bind *the same* operations as the eight checked transfer slots. -/
structure Contract (H : Compress) (k : Keys) (p : Play) (e : Work A) : Prop where
  base : ∀ a f y, e.shell [] k.base a f 0 y → e.sfq a ∧ f = genesis (e.initial a) ∧ y = neutral
  step : ∀ past b t a f new out, e.shell (t::b::past) k.step a f new out →
    ∃ g ops old sel child prev x w c,
      Link k p past b t old new sel child prev out x w c ∧
      Block g.balances ops f.balances ∧
      H ⟨g.digest,new.toNat,⟨ops,f.balances⟩⟩ = f.digest ∧
      e.pending past child a g old prev x w c
  resolve : ∀ past a g old prev x,
    e.pending past (choose old k.base k.step) a g old prev x
      ((choose old k.first k.later).weight x)
      ((choose old k.first k.later).correction x) →
    e.shell past (choose old k.base k.step) a g old prev

theorem Reaches.next {H : Compress} {e : Work A} {a : A} {f g : Frame} {old new : Word}
    {ops : Ops} (prev : Reaches H e a g old) (count : new.toNat = old.toNat + 1)
    (edges : Block g.balances ops f.balances)
    (digest : H ⟨g.digest,new.toNat,⟨ops,f.balances⟩⟩ = f.digest) :
    Reaches H e a f new := by
  obtain ⟨base,es,len,path,d⟩ := prev
  exact ⟨base,⟨ops,f.balances⟩::es,by simp [len,count],.push path edges,
    by rw [rolling,d,len,← count,digest]⟩

/-- A false lineage projects to a fixed-anchor cycle experiment. In
    this experiment only *unreachable* frames are retained. A legal
    transition into an unreachable frame has an unreachable predecessor.
    This transports the actual line proofs, including their challenge
    order, without assuming that the prior carry already holds. -/
def invalid (H : Compress) (e : Work A) (a : A) : Experiment Unit where
  shell tape digest _ n y := ∃ f, e.shell tape digest a f n y ∧ ¬ Reaches H e a f n
  pending tape digest _ n y x w c := ∃ f, e.pending tape digest a f n y x w c ∧ ¬ Reaches H e a f n
  sfq _ := False

theorem Contract.reduction {H : Compress} {k : Keys} {p : Play} {e : Work A}
    (h : Contract H k p e) (a : A) : CycleSound.Contract k p (invalid H e a) where
  base := by
    rintro _ y ⟨f,verify,no⟩
    obtain ⟨sfq,rfl,_⟩ := h.base _ _ _ verify
    exact False.elim (no ⟨sfq,[],rfl,.nil,rfl⟩)
  step := by
    rintro past b t _ new out ⟨f,verify,no⟩
    obtain ⟨g,ops,old,sel,child,prev,x,w,c,link,block,digest,pending⟩ := h.step _ _ _ _ _ _ _ verify
    exact ⟨old,sel,child,prev,x,w,c,link,g,pending,fun reachable =>
      no (reachable.next link.count.correct.1 block digest)⟩
  resolve := by
    rintro past _ old prev x ⟨f,pending,no⟩
    exact ⟨f,h.resolve _ _ _ _ _ _ pending,no⟩

#assert_std_axioms unroll calls_length Contract.reduction

variable {H : Compress} {k : Keys} {p : Play} {e : Work A} {a : A}
    {f : Frame} {count : Word} {coins : List E}

/-- The count is supplied by the reader. The outer proof has to use
    the key selected by this count and finish the line claim. -/
structure Decision (k : Keys) (e : Work A) (a : A) (f : Frame)
    (count : Word) (coins : List E) : Prop where
  bound : count.toNat < 2^32
  length : coins.length = 2 * count.toNat
  shell : ∃ y, e.shell coins.reverse (choose count k.base k.step) a f count y ∧ y.Holds k.maps

/-- The exact SCY1 failure event suffices. Discarding mutable state and
    applying CycleSound directly to an arbitrary accepted predecessor
    would not establish the payment invariant. -/
theorem extraction (contract : Contract H k p e) (ok : Decision k e a f count coins)
    (fail : ¬ Reaches H e a f count) : Failure Unit k p count coins := by
  obtain ⟨y,accepted,last⟩ := ok.shell
  exact ⟨invalid H e a,(),y,contract.reduction a,ok.length,⟨f,accepted,fail⟩,last,
    fun history => history.anchor.1⟩

/-- Without a separately bound request, the claim identifies an
    existential sequence of legal payments. -/
theorem balances (contract : Contract H k p e) (ok : Decision k e a f count coins)
    (clean : ¬ Failure Unit k p count coins) :
    e.sfq a ∧ f.balances.total = (e.initial a).total ∧
    f.balances.payer.toNat + 8 * count.toNat ≤ (e.initial a).payer.toNat ∧
    ∃ es, es.length = count.toNat ∧ rolling H es = f.digest ∧
      Executed (e.initial a) es f.balances ∧
      Path (e.initial a) (calls es) f.balances ∧ (calls es).length = 4 * count.toNat ∧
      Totals (e.initial a) (calls es) f.balances := by
  have reach : Reaches H e a f count :=
    Classical.byContradiction fun h => clean (extraction contract ok h)
  obtain ⟨sfq,es,len,edges,digest⟩ := reach
  have totals := edges.path.totals
  have num := calls_length es
  rw [len] at num
  have enough := totals.strict
  exact ⟨sfq,totals.conserved,by omega,es,len,digest,edges,edges.path,num,totals⟩

/-- The separately retained receiver request fixes both the length and
    the ordered digest. A different sequence must give a located collision
    between the receiver's and the extracted inputs at the same index. -/
theorem requested (contract : Contract H k p e) (ok : Decision k e a f count coins)
    (want : List Entry) (len : want.length = count.toNat)
    (pinned : rolling H want = f.digest) :
    (e.sfq a ∧ Executed (e.initial a) want f.balances ∧
      Path (e.initial a) (calls want) f.balances ∧ (calls want).length = 4 * count.toNat ∧
      Totals (e.initial a) (calls want) f.balances) ∨
    (∃ es, Executed (e.initial a) es f.balances ∧ Clash H es want) ∨
    Failure Unit k p count coins := by
  by_cases fail : Failure Unit k p count coins
  · exact .inr (.inr fail)
  obtain ⟨sfq,_,_,es,n,eq,exec,path,num,totals⟩ := balances contract ok fail
  rcases unroll H es want (n.trans len.symm) (eq.trans pinned.symm) with rfl | clash
  · exact .inl ⟨sfq,exec,path,num,totals⟩
  · exact .inr (.inl ⟨es,exec,clash⟩)

/-- Allow the submitted state and its local extraction experiment to
    depend on the sampled coins, under a single nonanticipating play. -/
def Invalid (A : Type) (H : Compress) (k : Keys) (p : Play) (count : Word) (coins : List E) :=
  ∃ (e : Work A) (a : A) (f : Frame), Contract H k p e ∧ Decision k e a f count coins ∧ ¬ Reaches H e a f count

noncomputable def invalidCount (A : Type) (H : Compress) (k : Keys) (p : Play)
    (count : Word) (S : List E) := by
  classical
  exact ((Dsig.Piop.Twist.tuples S (2 * count.toNat)).filter fun xs =>
    decide (Invalid A H k p count xs)).length

theorem adaptive_payments (A : Type) (H : Compress) (k : Keys) (p : Play) (count : Word)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction)
    (S : List E) (nd : S.Nodup) :
    invalidCount A H k p count S * S.length ≤
      81 * count.toNat * S.length^(2 * count.toNat) := by
  classical
  apply Nat.le_trans _ (adaptive Unit k p count hw hc S nd)
  apply Nat.mul_le_mul_right
  unfold invalidCount failures
  apply Dsig.Piop.Twist.length_filter_mono
  intro tape _ hit
  obtain ⟨e,a,f,contract,ok,fail⟩ := of_decide_eq_true hit
  exact decide_eq_true (extraction contract ok fail)

#assert_std_axioms balances requested adaptive_payments

/-- Exact unsigned sums always have a satisfying carry assignment. -/
theorem CheckedAdd.complete {x y s : Word} (sum : s.toNat = x.toNat + y.toNat) :
    CheckedAdd x y s := by
  have bound : x.toNat + y.toNat < 2^64 := by omega
  have total : s = x + y :=
    BitVec.eq_of_toNat_eq (sum.trans (BitVec.toNat_add_of_lt bound).symm)
  have carries (i : Nat) (hi : i ≤ 64) :
      (x ^^^ y ^^^ s).getLsbD i = BitVec.carry i x y false := by
    by_cases lt : i < 64
    · rw [total]
      simp only [BitVec.getLsbD_xor,BitVec.getLsbD_add lt]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl
    · rw [show i = 64 by omega,BitVec.carry_width,BitVec.getLsbD_eq_getMsbD]
      simp [bound]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,carries i (by omega)]
    by_cases eq : i = 0 <;> simp [eq]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have next := carries (i+1) (by omega)
    rw [BitVec.carry_succ,← carries i (by omega)] at next
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_ushiftRight,Nat.add_comm 1 i] at next ⊢
    rw [next]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl

private theorem complete_slot {s t : State} {a f : Word}
    (pos : f.toNat ≤ a.toNat)
    (debit : s.payer.toNat = t.payer.toNat + a.toNat + f.toNat)
    (credit : t.recipient.toNat = s.recipient.toNat + a.toNat)
    (fee : t.fees.toNat = s.fees.toNat + f.toNat) :
    ∃ p d, Slot s t a f p d := by
  refine ⟨BitVec.ofNat 64 (a.toNat - f.toNat), BitVec.ofNat 64 (a.toNat+f.toNat),
    .complete ?_,.complete ?_,.complete ?_,.complete credit,.complete fee⟩
  all_goals
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega

/-- An honest legal transfer is encodable, including the zero optional arm. -/
theorem call_iff {s t : State} {r : Call} : CallRows s r t ↔ Legal s r t := by
  refine ⟨CallRows.sound,?_⟩
  rintro ⟨positive,debit,credit,fee⟩
  unfold Call.amount Call.fees at *
  have mask : ∃ m f, Mask r.y m f ∧ f.toNat = cost r.y ∧ f.toNat ≤ r.y.toNat := by
    by_cases z : r.y = 0
    · rw [z]
      exact ⟨0,0,⟨rfl,rfl,rfl⟩,rfl,Nat.le_refl 0⟩
    · refine ⟨BitVec.allOnes 64,1,⟨by decide,by decide,BitVec.allOnes_and⟩,?_,?_⟩
      · unfold cost
        split
        · contradiction
        · rfl
      · change 1 ≤ _
        apply Nat.le_of_not_gt
        intro h
        exact z (BitVec.eq_of_toNat_eq (show r.y.toNat = 0 by omega))
  obtain ⟨m,f,mask,eq,ge⟩ := mask
  let mid : State :=
    ⟨BitVec.ofNat 64 (t.payer.toNat + r.y.toNat + f.toNat),
     BitVec.ofNat 64 (s.recipient.toNat + r.x.toNat),
     BitVec.ofNat 64 (s.fees.toNat + 1)⟩
  have one : (1 : Word).toNat = 1 := rfl
  have h1 : mid.payer.toNat = t.payer.toNat + r.y.toNat + f.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : mid.recipient.toNat = s.recipient.toNat + r.x.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have h3 : mid.fees.toNat = s.fees.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨p,d,h⟩ := complete_slot (s := s) (t := mid) (a := r.x) (f := 1)
    (by omega) (by omega) h2 (by omega)
  obtain ⟨q,b,k⟩ := complete_slot (s := mid) (t := t) ge h1 (by omega) (by omega)
  exact ⟨mid,m,f,p,d,q,b,h,mask,k⟩

#assert_std_axioms call_iff
/-- cycle_work::block(0) on the public funded fixture. -/
theorem fixture :
    Block ⟨1000000,0,0⟩ ⟨⟨17,0⟩,⟨20,23⟩,⟨23,0⟩,⟨26,0⟩⟩ ⟨999886,109,5⟩ := by
  refine ⟨⟨999982,17,1⟩, ⟨999937,60,3⟩, ⟨999913,83,4⟩, ?_, ?_, ?_, ?_⟩
  all_goals apply call_iff.mpr; constructor <;> decide

theorem empty_first (s t : State) (y : Word) : ¬ CallRows s ⟨0,y⟩ t := by
  intro h
  exact Nat.lt_irrefl 0 h.sound.mandatory

theorem no_wrap (y : Word) : ¬ CheckedAdd (BitVec.allOnes 64) 1 y := by
  intro h
  have eq := h.sound
  change y.toNat = 18446744073709551615 + 1 at eq
  omega

#assert_std_axioms fixture empty_first no_wrap
end PanZk.Zkvm.CycleWork

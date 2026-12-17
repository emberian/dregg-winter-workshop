import PanZk.Zkvm.LineFold
import PanZk.Zkvm.TreeSound
import Init.Data.BitVec.Bitblast

/-! # Fixed-width SCY1 verification

The verification count advances even when the represented application
history is unchanged. The anchor includes the graph outputs, receiver tip
and the two original query vectors. A separate endpoint soundness argument
is required for the anchored SFQ1 statement.

The local contracts below refer to the same registered pair and one
extraction experiment. The two algebraic challenges at each layer have
distinct binding cuts. The finite challenge count does not give a
Fiat–Shamir reduction, extraction theorem or degree audit of Rust.
-/
namespace PanZk.Zkvm.CycleSound
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.LineFold
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Digest := Fin 7 → Word

/-- The reduction and mask rows of transition/prefix/cycle_key.rs. -/
def orRow (x y : Word) (n : Nat) : Prop :=
  (x &&& (x >>> n)) = x ^^^ (x >>> n) ^^^ y

structure CountRows (old new sel : Word) (base step key : Digest) : Prop where
  oldHi : old >>> 32 = 0
  newHi : new >>> 32 = 0
  low : (old ^^^ new) &&& 1 = 1
  ripple : old &&& (old ^^^ new) = (old >>> 1) ^^^ (new >>> 1)
  reduce : ∃ a b c d e : Word, orRow old a 16 ∧ orRow a b 8 ∧
    orRow b c 4 ∧ orRow c d 2 ∧ orRow d e 1 ∧ e &&& 1 = sel
  pad : step 6 >>> 16 = 0
  mask : ∀ i, ((sel <<< 63).sshiftRight 63 &&& (step i ^^^ base i)) = key i ^^^ base i

private theorem inc (old new : Word) (oh : old >>> 32 = 0) (nh : new >>> 32 = 0)
    (l : (old ^^^ new) &&& 1 = 1)
    (r : old &&& (old ^^^ new) = (old >>> 1) ^^^ (new >>> 1)) :
    new = old + 1 ∧ old < 4294967295#64 ∧ new ≤ 4294967295#64 := by
  have bits (i : Nat) : (old ^^^ new).getLsbD i = BitVec.carry i old 0#64 true := by
    induction i with
    | zero =>
      have h := congrArg (fun x : Word => x.getLsbD 0) l
      simpa using h
    | succ i ih =>
      have h := congrArg (fun x : Word => x.getLsbD i) r
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        Nat.add_comm 1 i] at h
      rw [BitVec.carry_succ, ← ih]
      simp only [BitVec.getLsbD_xor, ← h, BitVec.getLsbD_zero, Bool.atLeastTwo]
      cases old.getLsbD i <;> cases new.getLsbD i <;> rfl
  have eq : new = old + 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h := BitVec.getLsbD_add_add_bool hi old 0#64 true
    change (old + 0#64 + 1).getLsbD i = _ at h
    rw [BitVec.add_zero, ← bits] at h
    rw [h]
    simp only [BitVec.getLsbD_zero, BitVec.getLsbD_xor]
    cases old.getLsbD i <;> cases new.getLsbD i <;> rfl
  have upper (x : Word) (hx : x >>> 32 = 0) : x.toNat < 2^32 := by
    have he := congrArg BitVec.toNat hx
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at he
    change x.toNat / 2^32 = 0 at he
    omega
  have h1 := upper old oh
  have h2 := upper new nh
  have h3 := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add] at h3
  change new.toNat = (old.toNat + 1) % 18446744073709551616 at h3
  refine ⟨eq,?_,?_⟩
  · change old.toNat < 4294967295
    omega
  · change new.toNat ≤ 4294967295
    omega

private theorem orRow.bits {x y : Word} {n : Nat} (h : orRow x y n) (i : Nat) :
    y.getLsbD i = (x.getLsbD i || x.getLsbD (i+n)) := by
  have he := congrArg (fun v : Word => v.getLsbD i) h
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_ushiftRight,
    Nat.add_comm n i] at he
  revert he
  cases x.getLsbD i <;> cases x.getLsbD (i+n) <;> cases y.getLsbD i <;> decide

private theorem orRow.back {x y : Word} {n : Nat} (h : orRow x y n)
    (zero : ∀ i, i < n → y.getLsbD i = false) :
    ∀ i, i < 2*n → x.getLsbD i = false := by
  intro i hi
  by_cases lt : i < n
  · have e := (h.bits i).symm.trans (zero i lt)
    exact (Bool.or_eq_false_iff.mp e).1
  · have e := (h.bits (i-n)).symm.trans (zero (i-n) (by omega))
    simpa only [Nat.sub_add_cancel (by omega : n ≤ i)] using (Bool.or_eq_false_iff.mp e).2

private theorem orRow.zero {x y : Word} {n : Nat} (h : orRow x y n)
    (e : x = 0) : y = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [h.bits,e]

private theorem selector (x a b c d e sel : Word) (oh : x >>> 32 = 0)
    (h : orRow x a 16 ∧ orRow a b 8 ∧ orRow b c 4 ∧
       orRow c d 2 ∧ orRow d e 1 ∧ e &&& 1 = sel) :
    sel = if x = 0 then 0 else 1 := by
  obtain ⟨ha,hb,hc,hd,he,rfl⟩ := h
  split
  · rename_i hx
    rw [he.zero (hd.zero (hc.zero (hb.zero (ha.zero hx))))]
    rfl
  · rename_i hx
    have nz : e.getLsbD 0 = true := by
      cases eq : e.getLsbD 0 with
      | true => rfl
      | false =>
        have low := ha.back (hb.back (hc.back (hd.back (he.back
          (by intro i hi; have hz : i = 0 := (by omega); rw [hz]; exact eq)))))
        apply False.elim
        apply hx
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases lt : i < 32
        · simpa using low i lt
        · have h := congrArg (fun v : Word => v.getLsbD (i-32)) oh
          simp only [BitVec.getLsbD_ushiftRight] at h
          rw [show i = (i-32)+32 by omega]
          simpa [Nat.add_comm] using h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases z : i = 0 <;> simp [z,nz]

private theorem mux (x b s k : Word) (sel : Word)
    (bit : sel = if x = 0 then 0 else 1)
    (mask : ((sel <<< 63).sshiftRight 63 &&& (s ^^^ b)) = k ^^^ b) :
    k = if x = 0 then b else s := by
  apply (BitVec.xor_left_inj b).mp
  rw [← mask,bit]
  split
  · change 0#64 &&& _ = b ^^^ b
    simp
  · change BitVec.allOnes 64 &&& _ = s ^^^ b
    exact BitVec.allOnes_and

def choose {α : Type} (old : Word) (base step : α) := if old = 0 then base else step

theorem CountRows.correct {o n s : Word} {b k v : Digest} (h : CountRows o n s b k v) :
    n.toNat = o.toNat + 1 ∧ n.toNat < 2^32 ∧ s = choose o 0 1 ∧ v = choose o b k := by
  obtain ⟨eq,lt,hi⟩ := inc o n h.oldHi h.newHi h.low h.ripple
  change o.toNat < 4294967295 at lt
  change n.toNat ≤ 4294967295 at hi
  obtain ⟨a,c,d,e,f,r⟩ := h.reduce
  have bit := selector o a c d e f s h.oldHi r
  refine ⟨?_,by omega,bit,?_⟩
  · rw [eq, BitVec.toNat_add]
    change (o.toNat + 1) % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  · funext i
    have m := mux o (b i) (k i) (v i) s bit (h.mask i)
    unfold choose
    split <;> simp_all

#assert_std_axioms CountRows.correct

/-- SCY1 serializes 222 point coordinates, a batching scalar and an answer.
    The last point coordinate selects the map. Mixed points use both maps. -/
abbrev I := Fin 222
abbrev Point := I → E
abbrev Carry := Claim I
abbrev Play := Strategy I 78

def neutral : Carry := ⟨fun _ => 0, 0, 0⟩

structure Keys where
  base : Digest
  step : Digest
  first : Maps I
  later : Maps I
  zero : first.weight (fun _ => 0) = 0

def blend (f g : Point → E) (x : Point) := lerp (f x) (g x) (x 221)

def Keys.maps (k : Keys) : Maps I :=
  ⟨blend k.first.weight k.later.weight, blend k.first.correction k.later.correction⟩

/-- The terminal decision in Maps::at uses the selector after mixing
    weight and correction. It is linear in the selector even off the cube. -/
theorem terminal (k : Keys) (c : Carry) :
    c.Holds k.maps ↔ c.val = lerp
      (k.first.weight c.x + c.mix * k.first.correction c.x)
      (k.later.weight c.x + c.mix * k.later.correction c.x)
      (c.x 221) := by
  unfold Claim.Holds Keys.maps blend lerp
  simp only
  grind

theorem neutral_valid (k : Keys) : neutral.Holds k.maps := by
  simp [terminal,neutral,k.zero]; grind

private theorem at_selector (k : Keys) (old sel : Word) (x : Point)
    (h : sel = choose old 0 1) (p : x 221 = if sel = 0 then 0 else 1) :
    k.maps.weight x = (choose old k.first k.later).weight x ∧
    k.maps.correction x = (choose old k.first k.later).correction x := by
  unfold choose at *
  by_cases z : old = 0#64
  · simp [z] at h
    simp [Keys.maps,blend,p,h,z]
  · simp [z] at h
    simp [Keys.maps,blend,p,h,z]

def budget (i : Nat) := if i % 2 = 0 then 1 else 80

theorem budget_pairs (count : Nat) :
    Twist.degSum budget 0 (2*count) = 81*count := by
  suffices ∀ start, start%2 = 0 → Twist.degSum budget start (2*count) = 81*count by
    exact this 0 rfl
  induction count with
  | zero => intro start _; simp [Twist.degSum]
  | succ n ih =>
    intro start h
    rw [Nat.mul_succ, Twist.degSum, Twist.degSum, ih _ (by omega)]
    simp only [budget, h, ite_true, show (start+1)%2 = 1 by omega]
    simp
    omega

/-- Two cuts per verification. The fresh query and both proposed answers
    precede b. The quotient may depend on b, but must precede t. -/
structure Link (k : Keys) (play : Play) (past : List E) (b t : E)
    (old new sel : Word) (child : Digest) (a out : Carry) (x : Point) (w c : E) : Prop where
  count : CountRows old new sel k.base k.step child
  flag : x 221 = if sel = 0 then 0 else 1
  leaf : play past.reverse = .leaf x w c
  gate : ∃ (fresh : Carry) (q : List E) (size : q.length = 79) (h : Nat → E) (s : E),
    fresh.x = x ∧ fresh.mix = b ∧ Rows a fresh out w c t q h s ∧
    play (b :: past).reverse = .fold a fresh ⟨q⟩ size

theorem unwind {k : Keys} {play : Play} {past : List E} {b t : E}
    {old new sel : Word} {child : Digest} {a out : Carry} {x : Point} {w c : E}
    (h : Link k play past b t old new sel child a out x w c)
    (len : past.length = 2*old.toNat)
    (clean : ¬Leak budget play k.maps (t :: b :: past))
    (final : out.Holds k.maps) :
    ¬Leak budget play k.maps past ∧ a.Holds k.maps ∧
    w = (choose old k.first k.later).weight x ∧
    c = (choose old k.first k.later).correction x := by
  obtain ⟨fresh,q,size,hor,s,fx,fb,rows,fold⟩ := h.gate
  obtain ⟨eq,merged⟩ := rows.correct
  have valid : (play (b :: past).reverse).valid k.maps := by
    apply Classical.byContradiction
    intro bad
    apply clean
    right
    refine ⟨⟨?_,bad⟩,?_⟩
    · rw [fold,Step.cost,List.length_cons,len]
      simp [budget,show (2*old.toNat + 1)%2 = 1 by omega]
    · rw [fold,Step.out,← merged]
      exact final
  rw [fold,Step.valid] at valid
  have leaf : (play past.reverse).valid k.maps := by
    apply Classical.byContradiction
    intro bad
    apply clean
    left
    right
    refine ⟨⟨?_,bad⟩,?_⟩
    · rw [h.leaf,Step.cost,len]
      simp [budget]
    · rw [h.leaf,Step.out,← fx,← fb,← eq]
      exact valid.2
  obtain ⟨hw,hc⟩ := at_selector k old sel x h.count.correct.2.2.1 h.flag
  rw [h.leaf,Step.valid,hw,hc] at leaf
  exact ⟨fun hh => clean (.inl (.inl hh)),valid.1,leaf⟩

#assert_std_axioms unwind

/-- A family of proof experiments under one fixed registration. A indexes
    the retained public anchor. The reverse tape identifying each shell
    is part of the extraction experiment, not an independently selectable
    string after the verifier has accepted. Pending means the compiled
    verifier's proof-dependent equations with proposed static answers.
    It does not include an external acceptance flag. -/
structure Experiment (A : Type) where
  shell : List E → Digest → A → Word → Carry → Prop
  pending : List E → Digest → A → Word → Carry → Point → E → E → Prop
  sfq : A → Prop

variable {A : Type}

/-- Three local refinement obligations after excluding extraction, pin
    binding and challenge-framing failures. The anchor and Step key are
    invariant. Only resolve may turn a partial check of a predecessor
    into a shell, and it requires both exact static answers. The dynamic
    pin term remains part of the proof-dependent equations in pending. -/
structure Contract (k : Keys) (p : Play) (e : Experiment A) : Prop where
  base : ∀ a y, e.shell [] k.base a 0 y → y = neutral ∧ e.sfq a
  step : ∀ past b t a new out, e.shell (t::b::past) k.step a new out →
    ∃ old sel child prev x w c,
      Link k p past b t old new sel child prev out x w c ∧
      e.pending past child a old prev x w c
  resolve : ∀ past a old prev x,
    e.pending past (choose old k.base k.step) a old prev x
      ((choose old k.first k.later).weight x)
      ((choose old k.first k.later).correction x) →
    e.shell past (choose old k.base k.step) a old prev

/-- Every accepted shell in the extracted history has a true carry.
    The number of applications in the SFQ1 anchor is deliberately
    independent of this count of verification steps. -/
inductive History (k : Keys) (e : Experiment A) (a : A) :
    List E → Word → Carry → Prop where
  | start : e.shell [] k.base a 0 neutral → e.sfq a → History k e a [] 0 neutral
  | push {past old prev b t new out} :
      History k e a past old prev →
      new.toNat = old.toNat + 1 → new.toNat < 2^32 →
      e.shell (t::b::past) k.step a new out → out.Holds k.maps →
      History k e a (t::b::past) new out

theorem History.anchor {k : Keys} {e : Experiment A} {a : A}
    {tape : List E} {count : Word} {y : Carry} (tr : History k e a tape count y) :
    e.sfq a ∧ tape.length = 2 * count.toNat ∧ count.toNat < 2^32 ∧ y.Holds k.maps := by
  induction tr with
  | start _ h => exact ⟨h,rfl,by decide,neutral_valid k⟩
  | push _ inc lt _ ok ih =>
    exact ⟨ih.1,by simp only [List.length_cons, ih.2.1, inc]; omega,lt,ok⟩

private theorem pairInduction {motive : List E → Prop} (nil : motive [])
    (singleton : ∀ x, motive [x])
    (cons : ∀ t b past, motive past → motive (t :: b :: past)) : ∀ l, motive l
  | [] => nil
  | [x] => singleton x
  | t::b::past => cons t b past (pairInduction nil singleton cons past)

theorem induction_at {k : Keys} {e : Experiment A} {p : Play}
    (localOK : Contract k p e) (a : A)
    (tape : List E) (count : Word) (y : Carry)
    (len : tape.length = 2 * count.toNat)
    (outer : e.shell tape (choose count k.base k.step) a count y)
    (last : y.Holds k.maps) (clean : ¬Leak budget p k.maps tape) :
    History k e a tape count y := by
  induction tape using pairInduction generalizing count y with
  | nil =>
    have hc : count = 0 := by
      apply BitVec.eq_of_toNat_eq
      change 0 = 2 * count.toNat at len
      change count.toNat = 0
      omega
    subst count
    simp [choose] at outer
    obtain ⟨rfl,base⟩ := localOK.base a y outer
    exact .start outer base
  | singleton => simp only [List.length_singleton] at len; omega
  | cons t b past ih =>
    simp only [List.length_cons] at len
    have nz : count ≠ 0 := by
      intro z
      rw [z] at len
      simp at len
    have here : e.shell (t::b::past) k.step a count y := by
      unfold choose at outer
      simp only [nz, ite_false] at outer
      exact outer
    obtain ⟨old,sel,child,prev,x,w,c,h,partialOK⟩ := localOK.step past b t a count y here
    obtain ⟨inc,lt,_,selected⟩ := h.count.correct
    have earlier : past.length = 2*old.toNat := by omega
    obtain ⟨ok,holds,hw,hc⟩ := unwind h earlier clean last
    rw [selected,hw,hc] at partialOK
    have accepted := localOK.resolve past a old prev x partialOK
    exact .push (ih old prev earlier accepted holds ok) inc lt here last

#assert_std_axioms induction_at

/-- Fresh-coins risk after local extraction. A failed verification lineage
    is already counted, even when the underlying SFQ1 happened to be valid.
    The extracted experiment and anchor may depend on the tape. The two
    pre-challenge cuts must be explained by a single adaptive strategy. -/
def Failure (A : Type) (k : Keys) (p : Play) (count : Word) (coins : List E) : Prop :=
  ∃ (e : Experiment A) (a : A) (y : Carry), Contract k p e ∧
    coins.length = 2 * count.toNat ∧
    e.shell coins.reverse (choose count k.base k.step) a count y ∧ y.Holds k.maps ∧
    ¬ History k e a coins.reverse count y

private noncomputable def escaped (k : Keys) (p : Play) (coins : List E) : Bool := by
  classical
  exact decide (Leak budget p k.maps coins.reverse)

private theorem escape (k : Keys) (p : Play)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction)
    (S : List E) (nd : S.Nodup) (pre : List E)
    (clean : escaped k p pre = false) :
    (S.filter fun t => escaped k p (pre ++ [t])).length ≤ budget pre.length := by
  classical
  have old : ¬ Leak budget p k.maps pre.reverse := by simpa [escaped] using clean
  have esc (t) (h : escaped k p (pre ++ [t]) = true) :
      ((p pre).cost ≤ budget pre.length ∧ ¬ (p pre).valid k.maps) ∧
      ((p pre).out t).Holds k.maps := by
    simpa [escaped,Leak,old] using h
  by_cases ex : ∃ t, escaped k p (pre ++ [t]) = true
  · obtain ⟨t,h⟩ := ex
    obtain ⟨⟨cost,bad⟩,_⟩ := esc t h
    refine Nat.le_trans ?_ (Nat.le_trans (step_bound S nd k.maps hw hc (p pre) bad) cost)
    apply Twist.length_filter_mono
    exact fun x _ hx => decide_eq_true (esc x hx).2
  · rw [List.filter_eq_nil_iff.mpr (fun t _ h => ex ⟨t,h⟩)]
    exact Nat.zero_le _

noncomputable def failures (A : Type) (k : Keys) (p : Play) (count : Word) (S : List E) : Nat := by
  classical
  exact ((Twist.tuples S (2 * count.toNat)).filter fun xs =>
    decide (Failure A k p count xs)).length

/-- Divide by |S|^(2*count+1) for the conditional algebraic loss.
    Using leak prefixes instead of assuming a correct complete trace
    is essential. A false fresh answer can block predecessor extraction. -/
theorem adaptive (A : Type) (k : Keys) (p : Play) (count : Word)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction)
    (S : List E) (nd : S.Nodup) :
    failures A k p count S * S.length ≤ 81 * count.toNat * S.length^(2 * count.toNat) := by
  classical
  let rounds := 2 * count.toNat
  let h := escaped k p
  have inc : failures A k p count S ≤ ((Twist.tuples S rounds).filter h).length := by
    unfold failures
    apply Twist.length_filter_mono
    intro tape _ ha
    obtain ⟨e, a, y, ok, len, outer, final, bad⟩ := of_decide_eq_true ha
    unfold h escaped
    apply decide_eq_true
    apply Classical.byContradiction
    intro clean
    exact bad (induction_at ok a _ count y
      (by rw [List.length_reverse]; exact len) outer final clean)
  have init : h [] = false := by simp [h,escaped,Leak]
  have b := Twist.rbr_count S h budget rounds (fun pre _ c => escape k p hw hc S nd pre c)
    rounds [] (by simp) init
  rw [Twist.countLive_eq_filter_length] at b
  simp only [List.nil_append,List.length_nil,rounds,budget_pairs] at b
  exact Nat.le_trans (Nat.mul_le_mul_right S.length inc) b

set_option exponentiation.threshold 321 in
theorem full_field (A : Type) (k : Keys) (p : Play) (count : Word)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction) :
    failures A k p count BinExt320.elems * 2^320 ≤
      81 * count.toNat * (2^320)^(2 * count.toNat) := by
  have h := adaptive A k p count hw hc BinExt320.elems BinExt320.nodup_elems
  rw [BinExt320.length_elems] at h
  exact h

#assert_std_axioms History.anchor full_field

/-- The last 32-bit counter value cannot be a predecessor. -/
theorem exhausted {o n s : Word} {b k v : Digest} (last : o.toNat = 2^32 - 1) :
    ¬CountRows o n s b k v := by
  intro h
  obtain ⟨inc,lt,_⟩ := h.correct
  omega

set_option exponentiation.threshold 321 in
/-- At any wire-representable count, the conditional algebraic bound is
    below 2^(-281). This does not cover the proof system's own errors. -/
theorem capped (A : Type) (k : Keys) (p : Play) (count : Word)
    (wire : count.toNat < 2^32)
    (hw : Bounded 80 k.maps.weight) (hc : Bounded 79 k.maps.correction) :
    failures A k p count BinExt320.elems * 2^281 < (2^320)^(2 * count.toNat) := by
  have h := full_field A k p count hw hc
  have coeff : 81 * count.toNat < 2^39 := by omega
  have strict := Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right coeff
    (Nat.pow_pos (by decide : 0 < (2:Nat)^320)))
  rw [Nat.mul_comm (2^39), show (2:Nat)^320 = 2^281 * 2^39 by decide,
    ← Nat.mul_assoc] at strict
  have bound := Nat.lt_of_mul_lt_mul_right strict
  rw [show (2:Nat)^281 * 2^39 = 2^320 by decide] at bound
  exact bound

open TreeSound DagPcdAndMegacircuit in
/-- Compose with the conditional soundness of the application anchor.
    The anchor binding is an explicit hypothesis about the receiver's
    enrollment. A verification step alone appends no journal request. -/
theorem checked_journal {K D : Type} {n : Nat}
    {k : Keys} {p : Play} {e : Experiment A} (localOK : Contract k p e)
    (a : A) (coins : List E) (count : Word) (y : Carry)
    (len : coins.length = 2 * count.toNat)
    (outer : e.shell coins.reverse (choose count k.base k.step) a count y)
    (last : y.Holds k.maps)
    (g : Graph K D n) (lanes : K → Nat)
    (hash : D → D → D) (legal : K → D → D → D → Prop)
    {accept bad : Fin n → Prop} (tree : Local g (Edge hash legal) lanes accept bad)
    (root : Fin n) (binding : e.sfq a → accept root)
    (key : K) (s : Frontier D) (xs : List (Request D))
    (pins : g.claim root = requested hash key s xs) :
    Path legal key s.root xs (xs.foldl (advance hash) s).root ∨
    Located hash legal key s xs ∨
    (∃ i, InCausalCone g.parents i root ∧ bad i) ∨ Failure A k p count coins := by
  by_cases tr : History k e a coins.reverse count y
  · have ok := binding tr.anchor.1
    exact (journal g lanes hash legal tree root ok key s xs pins).imp_right
      (fun hr => hr.imp_right Or.inl)
  · exact .inr (.inr (.inr ⟨e,a,y,localOK,len,outer,last,tr⟩))

#assert_std_axioms exhausted capped checked_journal
end PanZk.Zkvm.CycleSound

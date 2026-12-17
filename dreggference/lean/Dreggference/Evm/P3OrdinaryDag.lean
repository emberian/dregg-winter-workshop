-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryMeaning

/-!
# What the ordinary tape's program computes

`P3OrdinaryTape` writes its forms into a `Dag` with `node`, `xorNode` and
`mulNode` in the state monad, schedules the result into a `Program`, and
gives every register a value over any ring, `den ops inp n`. This file
proves, over every commutative ring of characteristic two whose inputs 0
and 1 are zero and one, that `program` holds the values of the two forms
and of the bit weights (`program_den`), and that each of its operations
reads registers below its own (`program_reads`). No fact about the S03
graph is used: the forms `constantForm` and `matrixForm` stay opaque.

* Nodes. A node keeps its value when later operations are appended
  (`den_ext`). For a well-formed `Dag` (`Wf`: every operation reads earlier
  nodes and the sharing table only names recorded operations), `xor_spec`
  and `mul_spec` show that the node each returns denotes the sum or product
  of its arguments. `Yields.bind` sequences such promises and `mapM_from`
  lifts them to lists.
* Forms and tables. `run_spec`: `Form.run` returns a node whose value is
  the form evaluated at the values of the nodes it reads. `eqT_spec`: entry
  `i` of `eqT point` denotes the equality weight `tab` of the point's values
  at `i`; `tables_spec` and `lookup_spec` lift this to the nine tables, so
  the node `lookup` names for any entry denotes `tableVal`.
* The compiler. `compile_spec`: `compile` leaves a well-formed `Dag` whose
  results denote `constantForm` and `matrixForm` over `tableVal` and the 64
  bit weights of `u[0:6]` (`Compiled`).
* The schedule. `simulate_spec`: when `simulate` accepts a program, every
  register it records holds the value of the `Dag` node it names
  (`Replays`); `agrees_holds` turns an accepted check into the values of
  the result registers (`Holds`), and `plain_holds` shows the unscheduled
  program holds them directly, so `program` holds them on either branch
  without evaluating the compiler (`programOf_holds`, `program_holds`).
  `program_reads` reads the structural part off the zero ring.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing

variable {R : Type} [LawfulCommRing R]

/-- Operations only read earlier nodes, and the sharing table only names
recorded operations. -/
structure Wf (d : Dag) : Prop where
  reads : ∀ k o, d.ops[k]? = some o → o.2.1 < inputCount + k ∧ o.2.2 < inputCount + k
  memo : ∀ key n, d.memo[key]? = some n → inputCount ≤ n ∧ d.ops[n - inputCount]? = some key

/-- `d'` keeps every operation of `d`. -/
def Ext (d d' : Dag) : Prop :=
  d.ops.size ≤ d'.ops.size ∧ ∀ k, k < d.ops.size → d'.ops[k]? = d.ops[k]?

theorem Ext.refl (d : Dag) : Ext d d := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {d₁ d₂ d₃ : Dag} (h₁ : Ext d₁ d₂) (h₂ : Ext d₂ d₃) : Ext d₁ d₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun k hk => (h₂.2 k (Nat.lt_of_lt_of_le hk h₁.1)).trans (h₁.2 k hk)⟩

/-- A node of `d` has the same value in any extension of `d`. -/
theorem den_ext {d d' : Dag} (h : Ext d d') (inp : Nat → R) :
    ∀ n, n < inputCount + d.ops.size → den d'.ops inp n = den d.ops inp n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [den, den]
    by_cases hi : n < inputCount
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi, h.2 (n - inputCount) (by omega)]
      split
      · next k a b _ =>
        by_cases hab : a < n ∧ b < n
        · rw [ite_eq_left hab, ite_eq_left hab, ih a hab.1 (by omega), ih b hab.2 (by omega)]
        · rw [ite_eq_right hab, ite_eq_right hab]
      · rfl

/-- The value of a recorded operation whose operands come before it. -/
theorem den_op {ops : Array (Bool × Nat × Nat)} (inp : Nat → R) {j : Nat} {k : Bool} {a b : Nat}
    (hj : ops[j]? = some (k, a, b)) (ha : a < inputCount + j) (hb : b < inputCount + j) :
    den ops inp (inputCount + j) = opVal k (den ops inp a) (den ops inp b) := by
  rw [den, ite_eq_right (by omega), show inputCount + j - inputCount = j by omega, hj]
  simp only
  rw [ite_eq_left ⟨ha, hb⟩]

theorem opVal_comm (k : Bool) (x y : R) : opVal k x y = opVal k y x := by
  cases k
  · exact LawfulCommRing.add_comm x y
  · exact LawfulCommRing.mul_comm x y

theorem node_run (k : Bool) (a b : Nat) (d : Dag) : (node k a b).run d =
    match d.memo[key k a b]? with
    | some n => (n, d)
    | none => (inputCount + d.ops.size,
        { ops := d.ops.push (key k a b), memo := d.memo.insert (key k a b) (inputCount + d.ops.size) }) := by
  unfold node key
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, set]
  split <;> (generalize (d.memo[(_ : Bool × Nat × Nat)]? : Option Nat) = o; cases o <;> rfl)

theorem key_val (k : Bool) (a b : Nat) {ops : Array (Bool × Nat × Nat)} (inp : Nat → R) :
    opVal k (den ops inp (key k a b).2.1) (den ops inp (key k a b).2.2) =
      opVal k (den ops inp a) (den ops inp b) := by
  unfold key
  split
  · rfl
  · exact opVal_comm _ _ _

theorem key_fst (k : Bool) (a b : Nat) : (key k a b).1 = k := by unfold key; split <;> rfl

theorem key_lt (k : Bool) (a b m : Nat) (ha : a < m) (hb : b < m) :
    (key k a b).2.1 < m ∧ (key k a b).2.2 < m := by
  unfold key; split <;> exact ⟨by assumption, by assumption⟩

/-- **`node` returns a node that denotes its operation**, shared or new, and
keeps the `Dag` well formed. -/
theorem node_spec (k : Bool) (a b : Nat) (d : Dag) (hw : Wf d)
    (ha : a < inputCount + d.ops.size) (hb : b < inputCount + d.ops.size) (inp : Nat → R)
    (r : Nat) (d' : Dag) (hr : (node k a b).run d = (r, d')) :
    Wf d' ∧ Ext d d' ∧ r < inputCount + d'.ops.size ∧
      den d'.ops inp r = opVal k (den d.ops inp a) (den d.ops inp b) := by
  have hkey : key k a b = ((key k a b).1, (key k a b).2.1, (key k a b).2.2) := rfl
  rw [node_run] at hr
  split at hr
  · next n hn =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    obtain ⟨hn0, hop⟩ := hw.memo _ _ hn
    have hj : n - inputCount < d.ops.size := (Array.getElem?_eq_some_iff.1 hop).1
    have hrd := hw.reads _ _ hop
    rw [hkey, key_fst] at hop
    refine ⟨hw, Ext.refl d, by omega, ?_⟩
    rw [show n = inputCount + (n - inputCount) by omega, den_op inp hop hrd.1 hrd.2, key_val]
  · next hn =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    have hlt := key_lt k a b _ ha hb
    have ext : Ext d ⟨d.ops.push (key k a b), d.memo.insert (key k a b) (inputCount + d.ops.size)⟩ := by
      refine ⟨by simp, fun j hj => ?_⟩
      simp only [Array.getElem?_push]
      rw [ite_eq_right (by omega)]
    refine ⟨⟨fun j o ho => ?_, fun key' n hn' => ?_⟩, ext, by simp, ?_⟩
    · simp only [Array.getElem?_push] at ho
      split at ho
      · next he =>
        cases ho
        subst he
        exact hlt
      · exact hw.reads j o ho
    · simp only [Std.HashMap.getElem?_insert] at hn'
      split at hn'
      · next he =>
        cases hn'
        have : key k a b = key' := by simpa using he
        subst this
        refine ⟨by omega, ?_⟩
        simp
      · obtain ⟨h0, hop⟩ := hw.memo _ _ hn'
        refine ⟨h0, ?_⟩
        rw [ext.2 _ (Array.getElem?_eq_some_iff.1 hop).1, hop]
    · have hop : (d.ops.push (key k a b))[d.ops.size]? =
          some ((key k a b).1, (key k a b).2.1, (key k a b).2.2) := by simp
      show den (d.ops.push (key k a b)) inp (inputCount + d.ops.size) = _
      rw [den_op inp hop hlt.1 hlt.2, key_fst, den_ext ext inp _ hlt.1, den_ext ext inp _ hlt.2, key_val]

theorem den_lt {ops : Array (Bool × Nat × Nat)} (inp : Nat → R) {n : Nat} (h : n < inputCount) :
    den ops inp n = inp n := by
  rw [den, ite_eq_left h]

/-- What `xorNode` and `mulNode` promise: a node of value `v` in a well-formed extension. -/
def Yields (d : Dag) (inp : Nat → R) (m : B Nat) (v : R) : Prop :=
  ∀ r d', m.run d = (r, d') → Wf d' ∧ Ext d d' ∧ r < inputCount + d'.ops.size ∧ den d'.ops inp r = v

theorem Yields.pure {d : Dag} (hw : Wf d) {inp : Nat → R} {n : Nat} (hn : n < inputCount + d.ops.size) :
    Yields d inp (Pure.pure n) (den d.ops inp n) := by
  intro r d' h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨hw, Ext.refl d, hn, rfl⟩

theorem xor_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {d : Dag} (hw : Wf d) {a b : Nat} (ha : a < inputCount + d.ops.size)
    (hb : b < inputCount + d.ops.size) :
    Yields d inp (xorNode a b) (CommRingOps.add (den d.ops inp a) (den d.ops inp b)) := by
  have h0 : den d.ops inp 0 = zero := by rw [den_lt inp (by decide), hi.zero]
  unfold xorNode
  split
  · next h => subst h; rw [h0, zero_add]; exact Yields.pure hw hb
  · split
    · next _ h => subst h; rw [h0, add_zero]; exact Yields.pure hw ha
    · split
      · next _ _ h =>
        subst h
        rw [two, ← h0]
        exact Yields.pure hw (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))
      · intro r d' h
        exact node_spec false a b d hw ha hb inp r d' h

theorem mul_spec {inp : Nat → R} (hi : Inputs inp)
    {d : Dag} (hw : Wf d) {a b : Nat} (ha : a < inputCount + d.ops.size)
    (hb : b < inputCount + d.ops.size) :
    Yields d inp (mulNode a b) (CommRingOps.mul (den d.ops inp a) (den d.ops inp b)) := by
  have h0 : den d.ops inp 0 = zero := by rw [den_lt inp (by decide), hi.zero]
  have h1 : den d.ops inp 1 = one := by rw [den_lt inp (by decide), hi.one]
  unfold mulNode
  split
  · next h =>
    rcases h with h | h <;> subst h
    · rw [h0, zero_mul, ← h0]; exact Yields.pure hw (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))
    · rw [h0, mul_zero, ← h0]; exact Yields.pure hw (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))
  · split
    · next _ h => subst h; rw [h1, LawfulCommRing.one_mul]; exact Yields.pure hw hb
    · split
      · next _ _ h => subst h; rw [h1, LawfulCommRing.mul_one]; exact Yields.pure hw ha
      · intro r d' h
        exact node_spec true a b d hw ha hb inp r d' h

theorem Yields.mono {d : Dag} {inp : Nat → R} {m : B Nat} {v : R} (h : Yields d inp m v) :
    ∀ r d', m.run d = (r, d') → Ext d d' := fun r d' e => (h r d' e).2.1

theorem run_bind {α β : Type} (m : B α) (k : α → B β) (d : Dag) :
    (m >>= k).run d = (k (m.run d).1).run (m.run d).2 := rfl

/-- Sequencing: the continuation may use any node of value `v`. -/
theorem Yields.bind {d : Dag} {inp : Nat → R} {m : B Nat} {k : Nat → B Nat} {v w : R}
    (hm : Yields d inp m v)
    (hk : ∀ r d₁, Wf d₁ → Ext d d₁ → r < inputCount + d₁.ops.size → den d₁.ops inp r = v →
      Yields d₁ inp (k r) w) :
    Yields d inp (m >>= k) w := by
  intro r' d' h
  rw [run_bind] at h
  obtain ⟨w₁, e₁, l₁, v₁⟩ := hm _ _ rfl
  obtain ⟨w₂, e₂, l₂, v₂⟩ := hk _ _ w₁ e₁ l₁ v₁ r' d' h
  exact ⟨w₂, e₁.trans e₂, l₂, v₂⟩

/-- `f x` yields `g x` from every well-formed extension of `d₀`. -/
def YieldsFrom (d₀ : Dag) (inp : Nat → R) (m : B Nat) (v : R) : Prop :=
  ∀ d, Wf d → Ext d₀ d → Yields d inp m v

theorem YieldsFrom.ext {d₀ d₁ : Dag} {inp : Nat → R} {m : B Nat} {v : R}
    (h : YieldsFrom d₀ inp m v) (e : Ext d₀ d₁) : YieldsFrom d₁ inp m v :=
  fun d hw hd => h d hw (e.trans hd)

/-- A list of nodes with the values `vs`, in a well-formed extension. -/
def YieldsL (d : Dag) (inp : Nat → R) (m : B (List Nat)) (vs : List R) : Prop :=
  ∀ rs d', m.run d = (rs, d') → Wf d' ∧ Ext d d' ∧ (∀ r ∈ rs, r < inputCount + d'.ops.size) ∧
    rs.map (den d'.ops inp) = vs

/-- `mapM` builds each node in turn; earlier ones keep their values. -/
theorem mapM_from {inp : Nat → R} {α : Type} (f : α → B Nat) (g : α → R) (d₀ : Dag) :
    ∀ xs : List α, (∀ x ∈ xs, YieldsFrom d₀ inp (f x) (g x)) →
      ∀ d, Wf d → Ext d₀ d → YieldsL d inp (xs.mapM f) (xs.map g) := by
  intro xs
  induction xs with
  | nil =>
    intro _ d hw _ rs d' h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hw, Ext.refl d, by simp, rfl⟩
  | cons x xs ih =>
    intro hf d hw hd rs d' h
    rw [List.mapM_cons, run_bind] at h
    obtain ⟨w₁, e₁, l₁, v₁⟩ := hf x List.mem_cons_self d hw hd _ _ rfl
    rw [run_bind] at h
    obtain ⟨w₂, e₂, l₂, v₂⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ w₁
      (hd.trans e₁) _ _ rfl
    simp only [StateT.run, pure, StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨w₂, e₁.trans e₂, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact Nat.lt_of_lt_of_le l₁ (Nat.add_le_add_left e₂.1 _)
      · exact l₂ r hr
    · simp only [List.map_cons]
      exact List.cons_eq_cons.2 ⟨(den_ext e₂ inp _ l₁).trans v₁, v₂⟩

/-- The weights `eqStep` adds for one more coordinate `x`. -/
def stepVals (vs : List R) (x : R) : List R :=
  vs.map (fun a => CommRingOps.add a (CommRingOps.mul a x)) ++ vs.map (fun a => CommRingOps.mul a x)

private theorem zip_map {F F' H G : Nat → R} :
    ∀ (v hi : List Nat), hi.map F = v.map G → (∀ n ∈ v, F' n = H n) →
      (v.zip hi).map (fun p => CommRingOps.add (F' p.1) (F p.2)) =
        v.map (fun n => CommRingOps.add (H n) (G n))
  | [], _, _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | n :: v, m :: hi, h, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
    exact ⟨by rw [hv n List.mem_cons_self, h.1],
      zip_map v hi h.2 fun k hk => hv k (List.mem_cons_of_mem _ hk)⟩

/-- **One step of an equality table**: the low half is each weight times
`1 + x`, the high half each weight times `x`. -/
theorem eqStep_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {d : Dag} (hw : Wf d) (v : List Nat) (hv : ∀ n ∈ v, n < inputCount + d.ops.size)
    {x : Nat} (hx : x < inputCount + d.ops.size) :
    YieldsL d inp (eqStep v x) (stepVals (v.map (den d.ops inp)) (den d.ops inp x)) := by
  intro rs d' h
  unfold eqStep at h
  rw [run_bind] at h
  have hyp : ∀ n ∈ v, YieldsFrom d inp (mulNode n x)
      (CommRingOps.mul (den d.ops inp n) (den d.ops inp x)) := by
    intro n hn d₂ w₂ e₂
    rw [← den_ext e₂ inp n (hv n hn), ← den_ext e₂ inp x hx]
    exact mul_spec hi w₂ (Nat.lt_of_lt_of_le (hv n hn) (Nat.add_le_add_left e₂.1 _))
      (Nat.lt_of_lt_of_le hx (Nat.add_le_add_left e₂.1 _))
  rcases hH : (v.mapM fun n => mulNode n x).run d with ⟨hs, d₁⟩
  obtain ⟨w₁, e₁, l₁, v₁⟩ := mapM_from (fun n => mulNode n x)
    (fun n => CommRingOps.mul (den d.ops inp n) (den d.ops inp x)) d v hyp d hw (Ext.refl d) hs d₁ hH
  rw [hH, run_bind] at h
  have hyp2 : ∀ p ∈ v.zip hs, YieldsFrom d₁ inp (xorNode p.1 p.2)
      (CommRingOps.add (den d₁.ops inp p.1) (den d₁.ops inp p.2)) := by
    intro p hp d₂ w₂ e₂
    have h1 : p.1 < inputCount + d₁.ops.size :=
      Nat.lt_of_lt_of_le (hv _ (List.of_mem_zip hp).1) (Nat.add_le_add_left e₁.1 _)
    have h2 := l₁ _ (List.of_mem_zip hp).2
    rw [← den_ext e₂ inp _ h1, ← den_ext e₂ inp _ h2]
    exact xor_spec two hi w₂ (Nat.lt_of_lt_of_le h1 (Nat.add_le_add_left e₂.1 _))
      (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left e₂.1 _))
  rcases hL : ((v.zip hs).mapM fun p => xorNode p.1 p.2).run d₁ with ⟨ls, d₂⟩
  obtain ⟨w₂, e₂, l₂, v₂⟩ := mapM_from (fun p : Nat × Nat => xorNode p.1 p.2)
    (fun p => CommRingOps.add (den d₁.ops inp p.1) (den d₁.ops inp p.2)) d₁ (v.zip hs) hyp2
    d₁ w₁ (Ext.refl d₁) ls d₂ hL
  rw [hL] at h
  simp only [StateT.run, pure, StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine ⟨w₂, e₁.trans e₂, fun r hr => ?_, ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact l₂ r hr
    · exact Nat.lt_of_lt_of_le (l₁ r hr) (Nat.add_le_add_left e₂.1 _)
  · rw [List.map_append, v₂, stepVals, List.map_map, List.map_map]
    have hhs : hs.map (den d₂.ops inp) = v.map (fun n => CommRingOps.mul (den d.ops inp n) (den d.ops inp x)) := by
      rw [← v₁]
      exact List.map_congr_left fun n hn => den_ext e₂ inp n (l₁ n hn)
    rw [hhs]
    congr 1
    exact zip_map v hs v₁ fun n hn => den_ext e₁ inp n (hv n hn)

theorem tab_snoc (x : R) : ∀ (qs : List R) (i : Nat),
    tab (qs ++ [x]) i = CommRingOps.mul (tab qs (i % 2 ^ qs.length))
      (if i / 2 ^ qs.length % 2 = 1 then x else CommRingOps.add one x)
  | [], i => by
    simp only [List.nil_append, tab, List.length_nil, Nat.pow_zero, Nat.div_one]
    rw [LawfulCommRing.mul_one, LawfulCommRing.one_mul]
  | q :: qs, i => by
    have e1 : i % 2 ^ (qs.length + 1) % 2 = i % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    have e2 : i % 2 ^ (qs.length + 1) / 2 = i / 2 % 2 ^ qs.length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have e3 : i / 2 ^ (qs.length + 1) = i / 2 / 2 ^ qs.length := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    simp only [List.cons_append, tab, List.length_cons, e1, e2, e3]
    rw [tab_snoc x qs (i / 2), LawfulCommRing.mul_assoc]

/-- The weights `stepVals` builds from the table of `qs` are the table of `qs ++ [x]`. -/
theorem stepVals_tab (qs : List R) (x : R) :
    stepVals ((List.range (2 ^ qs.length)).map (tab qs)) x =
      (List.range (2 ^ (qs ++ [x]).length)).map (tab (qs ++ [x])) := by
  rw [List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_two, List.range_add,
    List.map_append, stepVals, List.map_map, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    simp only [Function.comp, tab_snoc, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.zero_mod]
    rw [ite_eq_right (by decide), LawfulCommRing.left_distrib, LawfulCommRing.mul_one]
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    have hm : (2 ^ qs.length + i) % 2 ^ qs.length = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    have hd : (2 ^ qs.length + i) / 2 ^ qs.length = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hi]
    simp only [Function.comp, tab_snoc, hm, hd]
    rfl

theorem foldl_stepVals : ∀ (ps qs : List R),
    ps.foldl stepVals ((List.range (2 ^ qs.length)).map (tab qs)) =
      (List.range (2 ^ (qs ++ ps).length)).map (tab (qs ++ ps))
  | [], qs => by simp
  | x :: ps, qs => by
    rw [List.foldl_cons, stepVals_tab, foldl_stepVals ps (qs ++ [x])]
    simp

/-- The folded steps over a point, from a list of nodes. -/
theorem eqFold_from (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    (d₀ : Dag) : ∀ point : List Nat, (∀ x ∈ point, x < inputCount + d₀.ops.size) →
      ∀ d, Wf d → Ext d₀ d → ∀ v : List Nat, (∀ n ∈ v, n < inputCount + d.ops.size) →
        YieldsL d inp (point.foldlM eqStep v)
          ((point.map (den d₀.ops inp)).foldl stepVals (v.map (den d.ops inp))) := by
  intro point
  induction point with
  | nil =>
    intro _ d hw _ v hv rs d' h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hw, Ext.refl d, hv, rfl⟩
  | cons x point ih =>
    intro hp d hw hd v hv rs d' h
    rw [List.foldlM_cons, run_bind] at h
    have hx : x < inputCount + d.ops.size :=
      Nat.lt_of_lt_of_le (hp x List.mem_cons_self) (Nat.add_le_add_left hd.1 _)
    rcases hS : (eqStep v x).run d with ⟨w, d₁⟩
    obtain ⟨w₁, e₁, l₁, v₁⟩ := eqStep_spec two hi hw v hv hx w d₁ hS
    rw [hS] at h
    obtain ⟨w₂, e₂, l₂, v₂⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) d₁ w₁ (hd.trans e₁)
      w l₁ rs d' h
    refine ⟨w₂, e₁.trans e₂, l₂, ?_⟩
    rw [v₂, v₁, List.map_cons, List.foldl_cons, den_ext hd inp x (hp x List.mem_cons_self)]

/-- **The equality table of a point**: entry `i` of `eqT point` denotes
`tab` of the point's values at `i`, for every `i < 2 ^ point.length`. -/
theorem eqT_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {d : Dag} (hw : Wf d) (point : List Nat) (hp : ∀ x ∈ point, x < inputCount + d.ops.size)
    (rs : Array Nat) (d' : Dag) (h : (eqT point).run d = (rs, d')) :
    Wf d' ∧ Ext d d' ∧ (∀ r ∈ rs.toList, r < inputCount + d'.ops.size) ∧
      rs.toList.map (den d'.ops inp) =
        (List.range (2 ^ point.length)).map (tab (point.map (den d.ops inp))) := by
  unfold eqT at h
  rw [run_bind] at h
  rcases hF : (point.foldlM eqStep [1]).run d with ⟨v, d₁⟩
  obtain ⟨w₁, e₁, l₁, v₁⟩ := eqFold_from two hi d point hp d hw (Ext.refl d) [1]
    (by simp; exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)) v d₁ hF
  rw [hF] at h
  simp only [StateT.run, pure, StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine ⟨w₁, e₁, by simpa using l₁, ?_⟩
  have h1 : [1].map (den d.ops inp) = (List.range (2 ^ ([] : List R).length)).map (tab []) := by
    simp [den_lt inp (show 1 < inputCount by decide), hi.one, tab]
  simpa [v₁, h1] using foldl_stepVals (point.map (den d.ops inp)) []

/-! ## Forms -/

theorem Yields.of_eq {d : Dag} {inp : Nat → R} {m : B Nat} {v w : R} (h : Yields d inp m v)
    (e : v = w) : Yields d inp m w := e ▸ h

theorem lt_input_of_lt {d : Dag} {n : Nat} (h : n < inputCount) : n < inputCount + d.ops.size :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem lt_ext {d d' : Dag} (e : Ext d d') {n : Nat} (h : n < inputCount + d.ops.size) :
    n < inputCount + d'.ops.size :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add_left e.1 _)

/-- **`Form.run` writes the value of a form**: from any well-formed extension
of `d₀`, running `f` with entry `(t, i)` read from node `ρ t i` of `d₀`
returns a node whose value is `f` evaluated at the values of those nodes. -/
theorem run_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    (d₀ : Dag) (ρ : Nat → Nat → Nat) (hρ : ∀ t i, ρ t i < inputCount + d₀.ops.size) :
    ∀ f : Form, YieldsFrom d₀ inp (f.run ρ) (f.eval fun t i => den d₀.ops inp (ρ t i))
  | .zero => fun d hw _ => by
    rw [Form.run, Form.eval]
    exact (Yields.pure hw (lt_input_of_lt (by decide))).of_eq (by rw [den_lt inp (by decide), hi.zero])
  | .one => fun d hw _ => by
    rw [Form.run, Form.eval]
    exact (Yields.pure hw (lt_input_of_lt (by decide))).of_eq (by rw [den_lt inp (by decide), hi.one])
  | .atom t i => fun d hw hd => by
    rw [Form.run, Form.eval]
    exact (Yields.pure hw (lt_ext hd (hρ t i))).of_eq (den_ext hd inp _ (hρ t i))
  | .add a b => fun d hw hd => by
    rw [Form.run, Form.eval]
    refine Yields.bind (run_spec two hi d₀ ρ hρ a d hw hd) fun r d₁ w₁ e₁ l₁ v₁ => ?_
    refine Yields.bind (run_spec two hi d₀ ρ hρ b d₁ w₁ (hd.trans e₁)) fun r' d₂ w₂ e₂ l₂ v₂ => ?_
    refine (xor_spec two hi w₂ (lt_ext e₂ l₁) l₂).of_eq ?_
    rw [v₂, den_ext e₂ inp r l₁, v₁]
  | .mul a b => fun d hw hd => by
    rw [Form.run, Form.eval]
    refine Yields.bind (run_spec two hi d₀ ρ hρ a d hw hd) fun r d₁ w₁ e₁ l₁ v₁ => ?_
    refine Yields.bind (run_spec two hi d₀ ρ hρ b d₁ w₁ (hd.trans e₁)) fun r' d₂ w₂ e₂ l₂ v₂ => ?_
    refine (mul_spec hi w₂ (lt_ext e₂ l₁) l₂).of_eq ?_
    rw [v₂, den_ext e₂ inp r l₁, v₁]

/-! ## Tables -/

theorem wf_empty : Wf ({} : Dag) :=
  ⟨fun k o h => by simp at h, fun key n h => by simp at h⟩

/-- What `eqT` leaves for one table: its size and the value of each entry. -/
def TableHolds (d : Dag) (inp : Nat → R) (pt : List Nat) (tb : Array Nat) : Prop :=
  tb.size = 2 ^ pt.length ∧
    ∀ i n, tb[i]? = some n → n < inputCount + d.ops.size ∧ den d.ops inp n = tab (pt.map inp) i

theorem TableHolds.ext {d d' : Dag} (e : Ext d d') {inp : Nat → R} {pt : List Nat} {tb : Array Nat}
    (h : TableHolds d inp pt tb) : TableHolds d' inp pt tb :=
  ⟨h.1, fun i n hn => ⟨lt_ext e (h.2 i n hn).1, (den_ext e inp n (h.2 i n hn).1).trans (h.2 i n hn).2⟩⟩

/-- **The tables**: `mapM eqT` over points of input nodes builds one table per
point, and entry `i` of each denotes the equality weight `tab` of the
point's input values at `i`. -/
theorem tables_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp) :
    ∀ (pts : List (List Nat)), (∀ pt ∈ pts, ∀ x ∈ pt, x < inputCount) →
      ∀ (d : Dag) (tables : List (Array Nat)) (d' : Dag), Wf d →
        (pts.mapM eqT).run d = (tables, d') →
        Wf d' ∧ Ext d d' ∧ tables.length = pts.length ∧
          ∀ (j : Nat) (pt : List Nat) (tb : Array Nat), pts[j]? = some pt → tables[j]? = some tb →
            TableHolds d' inp pt tb
  | [], _, d, tables, d', hw, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hw, Ext.refl d, rfl, fun j pt tb hp => by simp at hp⟩
  | pt :: pts, hp, d, tables, d', hw, h => by
    rw [List.mapM_cons, run_bind] at h
    rcases hT : (eqT pt).run d with ⟨tb, d₁⟩
    have hpt : ∀ x ∈ pt, x < inputCount := hp pt List.mem_cons_self
    obtain ⟨w₁, e₁, l₁, v₁⟩ := eqT_spec two hi hw pt (fun x hx => lt_input_of_lt (hpt x hx)) tb d₁ hT
    rw [hT, run_bind] at h
    rcases hR : (pts.mapM eqT).run d₁ with ⟨tbs, d₂⟩
    obtain ⟨w₂, e₂, len, hold⟩ :=
      tables_spec two hi pts (fun q hq => hp q (List.mem_cons_of_mem _ hq)) d₁ tbs d₂ w₁ hR
    rw [hR] at h
    simp only [StateT.run, pure, StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨w₂, e₁.trans e₂, by simp [len], fun j q t hq ht => ?_⟩
    cases j with
    | succ j => exact hold j q t (by simpa using hq) (by simpa using ht)
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq ht
      subst hq ht
      have hmap : pt.map (den d.ops inp) = pt.map inp :=
        List.map_congr_left fun x hx => den_lt inp (hpt x hx)
      rw [hmap] at v₁
      have hsize : tb.size = 2 ^ pt.length := by
        simpa using congrArg List.length v₁
      refine TableHolds.ext e₂ ⟨hsize, fun i n hn => ⟨l₁ n (Array.mem_toList_iff.2 (Array.mem_of_getElem? hn)), ?_⟩⟩
      have hi' : i < 2 ^ pt.length := hsize ▸ (Array.getElem?_eq_some_iff.1 hn).1
      have := congrArg (·[i]?) v₁
      simp only [List.getElem?_map, Array.getElem?_toList, hn, List.getElem?_range hi',
        Option.map_some, Option.some.injEq] at this
      exact this

theorem tablePoints_inputs : ∀ pt ∈ tablePoints, ∀ x ∈ pt, x < inputCount := by decide

/-- **`lookup` reads `tableVal`**: given the tables `eqT` built for
`tablePoints`, the node `lookup` names for any entry `(t, i)` denotes
`tableVal inp t i`, inside the tables and outside them. -/
theorem lookup_spec {d : Dag} {inp : Nat → R} (hi : Inputs inp) {tables : List (Array Nat)}
    (len : tables.length = tablePoints.length)
    (hold : ∀ (j : Nat) (pt : List Nat) (tb : Array Nat), tablePoints[j]? = some pt →
      tables[j]? = some tb → TableHolds d inp pt tb)
    (t i : Nat) :
    lookup tables t i < inputCount + d.ops.size ∧ den d.ops inp (lookup tables t i) = tableVal inp t i := by
  have h0 : den d.ops inp 0 = zero := by rw [den_lt inp (by decide), hi.zero]
  have l0 : 0 < inputCount + d.ops.size := lt_input_of_lt (by decide)
  unfold lookup tableVal
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ite_eq_left ht]
    by_cases hi' : i < inputCount
    · rw [ite_eq_left hi', ite_eq_left hi']
      exact ⟨lt_input_of_lt hi', den_lt inp hi'⟩
    · rw [ite_eq_right hi', ite_eq_right hi']
      exact ⟨l0, h0⟩
  · rw [ite_eq_right ht, ite_eq_right ht]
    rcases hp : tablePoints[t - 1]? with _ | pt
    · have hn : tables[t - 1]? = none := by
        rw [List.getElem?_eq_none_iff, len]
        exact List.getElem?_eq_none_iff.1 hp
      rw [hn]
      exact ⟨l0, h0⟩
    · rcases htb : tables[t - 1]? with _ | tb
      · rw [List.getElem?_eq_none_iff, len] at htb
        rw [List.getElem?_eq_none_iff.2 htb] at hp
        cases hp
      · obtain ⟨hs, hv⟩ := hold _ _ _ hp htb
        simp only [Option.bind_some]
        by_cases hlt : i < 2 ^ pt.length
        · rw [ite_eq_left hlt]
          rw [Array.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hv i _ (Array.getElem?_eq_getElem (by omega))
        · rw [ite_eq_right hlt, Array.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨l0, h0⟩

/-! ## The compiler -/

/-- What `compile` leaves: a well-formed `Dag` whose nodes `c` and `m` hold
the constant and matrix forms over the tables, and the 64 bit weights of
`u[0:6]` in `bits`. -/
structure Compiled (inp : Nat → R) (dag : Dag) (bits : Array Nat) (c m : Nat) : Prop where
  wf : Wf dag
  size : bits.size = 64
  c_lt : c < inputCount + dag.ops.size
  m_lt : m < inputCount + dag.ops.size
  bits_lt : ∀ j n : Nat, bits[j]? = some n → n < inputCount + dag.ops.size
  c_val : den dag.ops inp c = constantForm.eval (tableVal inp)
  m_val : den dag.ops inp m = matrixForm.eval (tableVal inp)
  bits_val : ∀ j n : Nat, bits[j]? = some n → den dag.ops inp n = tab ((uNodes.take 6).map inp) j

/-- **`compile` computes the two forms and the bit weights**, from any
well-formed `Dag`, in every commutative ring of characteristic two. -/
theorem compile_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {d : Dag} (hw : Wf d) {bits : Array Nat} {c m : Nat} {dag : Dag}
    (h : compile.run d = ((bits, c, m), dag)) : Compiled inp dag bits c m := by
  unfold compile at h
  rw [run_bind] at h
  rcases hT : (tablePoints.mapM eqT).run d with ⟨tables, d₁⟩
  obtain ⟨w₁, e₁, len, hold⟩ := tables_spec two hi tablePoints tablePoints_inputs d tables d₁ hw hT
  rw [hT, run_bind] at h
  have hl := fun t i => lookup_spec (d := d₁) hi len hold t i
  have hf : (fun t i => den d₁.ops inp (lookup tables t i)) = tableVal inp :=
    funext fun t => funext fun i => (hl t i).2
  rcases hC : (constantForm.run (lookup tables)).run d₁ with ⟨c', d₂⟩
  obtain ⟨w₂, e₂, l₂, v₂⟩ := run_spec two hi d₁ (lookup tables) (fun t i => (hl t i).1) constantForm
    d₁ w₁ (Ext.refl _) c' d₂ hC
  rw [hC, run_bind] at h
  rcases hM : (matrixForm.run (lookup tables)).run d₂ with ⟨m', d₃⟩
  obtain ⟨w₃, e₃, l₃, v₃⟩ := run_spec two hi d₁ (lookup tables) (fun t i => (hl t i).1) matrixForm
    d₂ w₂ e₂ m' d₃ hM
  rw [hM] at h
  simp only [StateT.run, pure, StateT.pure] at h
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, h₂⟩ := Prod.mk.inj h₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
  rw [hf] at v₂ v₃
  obtain ⟨tb, rest, rfl⟩ : ∃ tb rest, tables = tb :: rest := by
    cases tables with
    | nil => exact absurd len (by decide)
    | cons tb rest => exact ⟨tb, rest, rfl⟩
  have h₀ : TableHolds d₃ inp (uNodes.take 6) tb :=
    (hold 0 _ tb rfl rfl).ext (e₂.trans e₃)
  have h64 : 2 ^ (uNodes.take 6).length = 64 := by decide
  exact {
    wf := w₃
    size := h₀.1.trans h64
    c_lt := lt_ext e₃ l₂
    m_lt := l₃
    bits_lt := fun j n hn => (h₀.2 j n hn).1
    c_val := (den_ext e₃ inp c' l₂).trans v₂
    m_val := v₃
    bits_val := fun j n hn => (h₀.2 j n hn).2 }

/-! ## Replaying a program -/

/-- Every operation of `ops` reads registers below its own. -/
def Reads (ops : Array (Bool × Nat × Nat)) : Prop :=
  ∀ k o, ops[k]? = some o → o.2.1 < inputCount + k ∧ o.2.2 < inputCount + k

/-- Register `r` of `ops` has the value of node `σ[r]` of `dag`. -/
structure Replays (inp : Nat → R) (dag : Dag) (ops : Array (Bool × Nat × Nat)) (σ : Array Nat) :
    Prop where
  size : σ.size = inputCount + ops.size
  reads : Reads ops
  node : ∀ r n, σ[r]? = some n → n < inputCount + dag.ops.size ∧ den ops inp r = den dag.ops inp n

theorem den_push (ops : Array (Bool × Nat × Nat)) (o : Bool × Nat × Nat) (inp : Nat → R) (n : Nat)
    (h : n < inputCount + ops.size) : den (ops.push o) inp n = den ops inp n :=
  den_ext (d := ⟨ops, {}⟩) (d' := ⟨ops.push o, {}⟩)
    ⟨by simp, fun k hk => by simp [Array.getElem?_push, Nat.ne_of_lt hk]⟩ inp n h

theorem den_append (ops xs : Array (Bool × Nat × Nat)) (inp : Nat → R) (n : Nat)
    (h : n < inputCount + ops.size) : den (ops ++ xs) inp n = den ops inp n :=
  den_ext (d := ⟨ops, {}⟩) (d' := ⟨ops ++ xs, {}⟩)
    ⟨by simp, fun _ hk => Array.getElem?_append_left hk⟩ inp n h

theorem Replays.push {inp : Nat → R} {dag : Dag} {ops : Array (Bool × Nat × Nat)} {σ : Array Nat}
    (h : Replays inp dag ops σ) {k : Bool} {a b n : Nat} (ha : a < σ.size) (hb : b < σ.size)
    (hn : n < inputCount + dag.ops.size)
    (hv : opVal k (den ops inp a) (den ops inp b) = den dag.ops inp n) :
    Replays inp dag (ops.push (k, a, b)) (σ.push n) := by
  have hs := h.size
  refine ⟨by rw [Array.size_push, Array.size_push, hs, Nat.add_assoc], fun j o ho => ?_,
    fun r n' hr => ?_⟩
  · rw [Array.getElem?_push] at ho
    split at ho
    · next he =>
      cases ho
      subst he
      show a < _ ∧ b < _
      exact ⟨by omega, by omega⟩
    · exact h.reads j o ho
  · rw [Array.getElem?_push] at hr
    split at hr
    · next he =>
      cases hr
      subst he
      refine ⟨hn, ?_⟩
      have hop : (ops.push (k, a, b))[ops.size]? = some (k, a, b) := by simp
      rw [hs, den_op inp hop (by omega) (by omega), den_push _ _ _ _ (by omega),
        den_push _ _ _ _ (by omega), hv]
    · have hr' := (Array.getElem?_eq_some_iff.1 hr).1
      obtain ⟨hl, hv'⟩ := h.node r n' hr
      exact ⟨hl, (den_push _ _ _ _ (by omega)).trans hv'⟩

/-- **`simulate` is sound**: when it accepts a list of operations, each
register it records holds the value of the `dag` node it names. A copy (an
XOR with register zero) holds its operand's node, and any other operation
the node `dag` shares for it. -/
theorem simulate_spec {inp : Nat → R} (hi : Inputs inp) {dag : Dag} (hw : Wf dag) :
    ∀ (l : List (Bool × Nat × Nat)) (ops : Array (Bool × Nat × Nat)) (σ σ' : Array Nat),
      Replays inp dag ops σ → simulate dag l σ = some σ' → Replays inp dag (ops ++ l.toArray) σ'
  | [], ops, σ, σ', h, hs => by
    rw [simulate] at hs
    cases hs
    simpa using h
  | (k, a, b) :: rest, ops, σ, σ', h, hs => by
    rw [simulate] at hs
    have happ : ops ++ ((k, a, b) :: rest).toArray = ops.push (k, a, b) ++ rest.toArray := by simp
    rw [happ]
    split at hs
    · next x y hx hy =>
      have ha := (Array.getElem?_eq_some_iff.1 hx).1
      have hb := (Array.getElem?_eq_some_iff.1 hy).1
      obtain ⟨xl, xv⟩ := h.node a x hx
      obtain ⟨yl, yv⟩ := h.node b y hy
      split at hs
      · next hc =>
        obtain ⟨hk, hb0⟩ := hc
        have hk : k = false := by simpa using hk
        subst hk hb0
        refine simulate_spec hi hw rest _ _ σ' (h.push ha hb xl ?_) hs
        rw [opVal, ite_eq_right Bool.false_ne_true, xv, den_lt inp (by decide : 0 < inputCount), hi.zero,
          add_zero]
      · split at hs
        · next n hn =>
          obtain ⟨hn0, hop⟩ := hw.memo _ _ hn
          have hj : n - inputCount < dag.ops.size := (Array.getElem?_eq_some_iff.1 hop).1
          have hrd := hw.reads _ _ hop
          have hkey : key k x y = ((key k x y).1, (key k x y).2.1, (key k x y).2.2) := rfl
          rw [hkey, key_fst] at hop
          refine simulate_spec hi hw rest _ _ σ' (h.push ha hb (by omega) ?_) hs
          rw [show n = inputCount + (n - inputCount) by omega, den_op inp hop hrd.1 hrd.2, key_val,
            xv, yv]
        · cases hs
    · cases hs

theorem replays_start (inp : Nat → R) (dag : Dag) : Replays inp dag #[] (Array.range inputCount) :=
  ⟨by simp, fun k o h => by simp at h, fun r n h => by
    rw [Array.getElem?_range] at h
    split at h
    · next hr =>
      cases h
      exact ⟨lt_input_of_lt hr, (den_lt inp hr).trans (den_lt inp hr).symm⟩
    · cases h⟩

/-- **What `agrees` establishes**: the program replays against `dag`, and
its constant, matrix and bit-weight registers name the nodes `c`, `m` and
`bits`. -/
theorem agrees_spec {inp : Nat → R} (hi : Inputs inp) {dag : Dag} (hw : Wf dag) {bits : Array Nat}
    {c m : Nat} {p : Program} (h : agrees dag bits c m p = true) :
    ∃ σ, Replays inp dag p.ops σ ∧ σ[p.constant]? = some c ∧ σ[p.matrix]? = some m ∧
      (∀ j, j < 32 → σ[p.bits0 + j]? = bits[j]? ∧ σ[p.bits1 + j]? = bits[32 + j]?) ∧
      bits.size = 64 := by
  unfold agrees at h
  split at h
  · next σ hs =>
    have hr := simulate_spec hi hw p.ops.toList #[] _ σ (replays_start inp dag) hs
    simp only [Array.toArray_toList, Array.empty_append] at hr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨hc, hm⟩, hb⟩, hsz⟩ := h
    exact ⟨σ, hr, hc, hm, hb, hsz⟩
  · cases h

/-- What a program of the tape must hold: every operation reads earlier
registers, and the constant, matrix and bit-weight registers hold the two
forms over the tables and the 64 bit weights of `u[0:6]`. -/
structure Holds (inp : Nat → R) (p : Program) : Prop where
  reads : Reads p.ops
  constant : den p.ops inp p.constant = constantForm.eval (tableVal inp)
  matrix : den p.ops inp p.matrix = matrixForm.eval (tableVal inp)
  bits : ∀ j, j < 32 →
    den p.ops inp (p.bits0 + j) = tab ((uNodes.take 6).map inp) j ∧
      den p.ops inp (p.bits1 + j) = tab ((uNodes.take 6).map inp) (32 + j)

/-- A program `agrees` accepts holds the compiled results. -/
theorem agrees_holds {inp : Nat → R} (hi : Inputs inp) {dag : Dag} {bits : Array Nat} {c m : Nat}
    (hc : Compiled inp dag bits c m) {p : Program} (h : agrees dag bits c m p = true) :
    Holds inp p := by
  obtain ⟨σ, hr, hcon, hmat, hb, hsz⟩ := agrees_spec hi hc.wf h
  have bit : ∀ j r, j < 64 → σ[r]? = bits[j]? → den p.ops inp r = tab ((uNodes.take 6).map inp) j := by
    intro j r hj he
    rw [Array.getElem?_eq_getElem (xs := bits) (i := j) (by omega)] at he
    rw [(hr.node r _ he).2, hc.bits_val j _ (Array.getElem?_eq_getElem (by omega))]
  refine ⟨hr.reads, ?_, ?_, fun j hj => ⟨bit j _ (by omega) (hb j hj).1, bit (32 + j) _ (by omega) (hb j hj).2⟩⟩
  · rw [(hr.node _ _ hcon).2, hc.c_val]
  · rw [(hr.node _ _ hmat).2, hc.m_val]

/-- The unscheduled program holds the compiled results. -/
theorem plain_holds {inp : Nat → R} (hi : Inputs inp) {dag : Dag} {bits : Array Nat} {c m : Nat}
    (hc : Compiled inp dag bits c m) : Holds inp (plain dag bits c m) := by
  have copy : ∀ j, j < 64 → ∃ n, bits[j]? = some n ∧
      (dag.ops ++ bits.map fun b => (false, b, 0))[dag.ops.size + j]? = some (false, n, 0) := by
    intro j hj
    refine ⟨bits[j]'(by rw [hc.size]; exact hj), Array.getElem?_eq_getElem _, ?_⟩
    rw [Array.getElem?_append_right (by omega), Array.getElem?_map, Nat.add_sub_cancel_left,
      Array.getElem?_eq_getElem (by rw [hc.size]; exact hj)]
    rfl
  have val : ∀ j, j < 64 → den (dag.ops ++ bits.map fun b => (false, b, 0)) inp
      (inputCount + dag.ops.size + j) = tab ((uNodes.take 6).map inp) j := by
    intro j hj
    obtain ⟨n, hn, hop⟩ := copy j hj
    have hl := hc.bits_lt j n hn
    rw [Nat.add_assoc, den_op inp hop (by omega) (by omega), den_append _ _ _ _ hl,
      den_lt inp (show 0 < inputCount by decide), hi.zero, hc.bits_val j n hn]
    rw [opVal, ite_eq_right Bool.false_ne_true, add_zero]
  refine ⟨fun k o ho => ?_, ?_, ?_, fun j hj => ⟨val j (by omega), ?_⟩⟩
  · by_cases hk : k < dag.ops.size
    · rw [show (plain dag bits c m).ops = dag.ops ++ _ from rfl, Array.getElem?_append_left hk] at ho
      exact hc.wf.reads k o ho
    · rw [show (plain dag bits c m).ops = dag.ops ++ _ from rfl, Array.getElem?_append_right (by omega),
        Array.getElem?_map, Option.map_eq_some_iff] at ho
      obtain ⟨n, hn, rfl⟩ := ho
      show n < _ ∧ 0 < _
      exact ⟨Nat.lt_of_lt_of_le (hc.bits_lt _ n hn) (by omega), by unfold inputCount; omega⟩
  · exact (den_append _ _ _ _ hc.c_lt).trans hc.c_val
  · exact (den_append _ _ _ _ hc.m_lt).trans hc.m_val
  · show den (dag.ops ++ _) inp (inputCount + dag.ops.size + 32 + j) = _
    rw [Nat.add_assoc _ 32 j]
    exact val (32 + j) (by omega)

/-- The program `programOf` chooses from compiled results holds them,
scheduled or not. -/
theorem programOf_holds {inp : Nat → R} (hi : Inputs inp) (r : (Array Nat × Nat × Nat) × Dag)
    (hc : Compiled inp r.2 r.1.1 r.1.2.1 r.1.2.2) : Holds inp (programOf r) := by
  obtain ⟨⟨bits, c, m⟩, dag⟩ := r
  simp only [programOf]
  split
  · next h => exact agrees_holds hi hc h
  · exact plain_holds hi hc

/-- `compile_spec` for the run's own results. -/
theorem compile_run_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R}
    (hi : Inputs inp) {d : Dag} (hw : Wf d) :
    Compiled inp (compile.run d).2 (compile.run d).1.1 (compile.run d).1.2.1 (compile.run d).1.2.2 := by
  generalize hr : compile.run d = r
  obtain ⟨⟨bits, c, m⟩, dag⟩ := r
  exact compile_spec two hi hw hr

/-- **The tape's program holds the compiled results.** -/
theorem program_holds (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp) :
    Holds inp program :=
  programOf_holds hi (compile.run {}) (compile_run_spec two hi wf_empty)

/-- **What the ordinary tape computes**: over every commutative ring of
characteristic two, with inputs 0 and 1 zero and one, the program the tape
encodes holds in its constant and matrix registers the values of
`constantForm` and `matrixForm` over the tables, and in its two bit-weight
blocks the 64 equality weights of `u[0:6]`. -/
theorem program_den (two : ∀ x : R, CommRingOps.add x x = zero) (inp : Nat → R) (hi : Inputs inp) :
    den program.ops inp program.constant = constantForm.eval (tableVal inp) ∧
    den program.ops inp program.matrix = matrixForm.eval (tableVal inp) ∧
    ∀ j, j < 32 →
      den program.ops inp (program.bits0 + j) = tab ((uNodes.take 6).map inp) j ∧
      den program.ops inp (program.bits1 + j) = tab ((uNodes.take 6).map inp) (32 + j) :=
  let h := program_holds two hi
  ⟨h.constant, h.matrix, h.bits⟩

/-- The zero ring. The structural facts about the compiler hold in every
ring; `program_reads` reads them off this one. -/
abbrev zeroRing : LawfulCommRing Unit where
  zero := ()
  one := ()
  add _ _ := ()
  mul _ _ := ()
  neg _ := ()
  sub _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  sub_eq_add_neg _ _ := rfl
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl

/-- **Every operation of the tape's program reads registers below its own.** -/
theorem program_reads :
    ∀ k o, program.ops[k]? = some o → o.2.1 < inputCount + k ∧ o.2.2 < inputCount + k :=
  letI : LawfulCommRing Unit := zeroRing
  (program_holds (R := Unit) (fun _ => rfl) (inp := fun _ => ()) ⟨rfl, rfl⟩).reads

#assert_std_axioms node_spec
#assert_std_axioms xor_spec
#assert_std_axioms mul_spec
#assert_std_axioms mapM_from
#assert_std_axioms eqStep_spec
#assert_std_axioms eqT_spec
#assert_std_axioms run_spec
#assert_std_axioms tables_spec
#assert_std_axioms lookup_spec
#assert_std_axioms compile_spec
#assert_std_axioms simulate_spec
#assert_std_axioms agrees_holds
#assert_std_axioms plain_holds
#assert_std_axioms program_den
#assert_std_axioms program_reads

end Dreggference.Evm.P3OrdinaryTape

-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryTape
import Dsig.Piop.Core

/-!
# What the shared nodes of the ordinary tape compiler denote

`P3OrdinaryTape` builds its tape with `node`, `xor` and `mul` in the state
monad over a `Dag`. This file gives every node a value over any commutative
ring, `den ops inp n`: input `n` for `n < 92`, and otherwise the operation
recorded at `n - 92` applied to the values of its operands. A node keeps its
value when later operations are appended (`den_ext`). For a well-formed
`Dag` (`Wf`: every operation reads earlier nodes and the sharing table only
names recorded operations), `xor_spec` and `mul_spec` show that the node
each returns denotes the sum or product of its arguments, in any ring of
characteristic two whose inputs 0 and 1 are zero and one. `Yields.bind`
sequences such promises; `totalM_spec`, `prodM_spec` and `mapM_from` lift
them to the running sums, products and lists the compiler folds, and
`eqT_spec` shows that entry `i` of `eqT point` denotes the equality weight
`tab` of the point's values at `i`, coordinate zero the lowest bit;
`matchT_spec` that `matchT a b` denotes the equality weight of two points.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing

variable {R : Type} [LawfulCommRing R]

def opVal (k : Bool) (x y : R) : R := if k then CommRingOps.mul x y else CommRingOps.add x y

/-- The value of node `n` when the inputs take the values `inp`. -/
def den (ops : Array (Bool × Nat × Nat)) (inp : Nat → R) (n : Nat) : R :=
  if n < inputCount then inp n
  else match ops[n - inputCount]? with
    | some (k, a, b) => if a < n ∧ b < n then opVal k (den ops inp a) (den ops inp b) else zero
    | none => zero
termination_by n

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

/-- The key `node` records: its operands in increasing order. -/
def key (k : Bool) (a b : Nat) : Bool × Nat × Nat := if a ≤ b then (k, a, b) else (k, b, a)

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

/-- Inputs 0 and 1 are zero and one. -/
structure Inputs (inp : Nat → R) : Prop where
  zero : inp 0 = zero
  one : inp 1 = one

theorem den_lt {ops : Array (Bool × Nat × Nat)} (inp : Nat → R) {n : Nat} (h : n < inputCount) :
    den ops inp n = inp n := by
  rw [den, ite_eq_left h]

/-- What `xor` and `mul` promise: a node of value `v` in a well-formed extension. -/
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
    Yields d inp (xor a b) (CommRingOps.add (den d.ops inp a) (den d.ops inp b)) := by
  have h0 : den d.ops inp 0 = zero := by rw [den_lt inp (by decide), hi.zero]
  unfold xor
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
    Yields d inp (mul a b) (CommRingOps.mul (den d.ops inp a) (den d.ops inp b)) := by
  have h0 : den d.ops inp 0 = zero := by rw [den_lt inp (by decide), hi.zero]
  have h1 : den d.ops inp 1 = one := by rw [den_lt inp (by decide), hi.one]
  unfold mul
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

/-- The running XOR of `f x` over a list, each built just before it is added. -/
theorem totalM_from (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {α : Type} (f : α → B Nat) (g : α → R) (d₀ : Dag) :
    ∀ xs : List α, (∀ x ∈ xs, YieldsFrom d₀ inp (f x) (g x)) →
      ∀ d, Wf d → Ext d₀ d → ∀ acc, acc < inputCount + d.ops.size →
        Yields d inp (xs.foldlM (fun acc x => do xor acc (← f x)) acc)
          (xs.foldl (fun s x => CommRingOps.add s (g x)) (den d.ops inp acc)) := by
  intro xs
  induction xs with
  | nil => intro _ d hw _ acc ha; exact Yields.pure hw ha
  | cons x xs ih =>
    intro hf d hw hd acc ha
    simp only [List.foldlM_cons, List.foldl_cons]
    refine Yields.bind (v := CommRingOps.add (den d.ops inp acc) (g x)) ?_ ?_
    · refine Yields.bind (hf x List.mem_cons_self d hw hd) fun r d₁ w₁ e₁ l₁ v₁ => ?_
      rw [← den_ext e₁ inp acc ha, ← v₁]
      exact xor_spec two hi w₁ (Nat.lt_of_lt_of_le ha (Nat.add_le_add_left e₁.1 _)) l₁
    · intro r d₁ w₁ e₁ l₁ v₁
      rw [← v₁]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) d₁ w₁ (hd.trans e₁) r l₁

theorem totalM_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {α : Type} (f : α → B Nat) (g : α → R) {d : Dag} (hw : Wf d) (xs : List α)
    (hf : ∀ x ∈ xs, YieldsFrom d inp (f x) (g x)) :
    Yields d inp (totalM xs f) (xs.foldl (fun s x => CommRingOps.add s (g x)) zero) := by
  have h0 : den d.ops inp 0 = zero := by rw [den_lt inp (by decide), hi.zero]
  have := totalM_from two hi f g d xs hf d hw (Ext.refl d) 0
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))
  rwa [h0] at this

/-- The running product of `f x` over a list. -/
theorem prodM_from {inp : Nat → R} (hi : Inputs inp)
    {α : Type} (f : α → B Nat) (g : α → R) (d₀ : Dag) :
    ∀ xs : List α, (∀ x ∈ xs, YieldsFrom d₀ inp (f x) (g x)) →
      ∀ d, Wf d → Ext d₀ d → ∀ acc, acc < inputCount + d.ops.size →
        Yields d inp (xs.foldlM (fun acc x => do mul acc (← f x)) acc)
          (xs.foldl (fun s x => CommRingOps.mul s (g x)) (den d.ops inp acc)) := by
  intro xs
  induction xs with
  | nil => intro _ d hw _ acc ha; exact Yields.pure hw ha
  | cons x xs ih =>
    intro hf d hw hd acc ha
    simp only [List.foldlM_cons, List.foldl_cons]
    refine Yields.bind (v := CommRingOps.mul (den d.ops inp acc) (g x)) ?_ ?_
    · refine Yields.bind (hf x List.mem_cons_self d hw hd) fun r d₁ w₁ e₁ l₁ v₁ => ?_
      rw [← den_ext e₁ inp acc ha, ← v₁]
      exact mul_spec hi w₁ (Nat.lt_of_lt_of_le ha (Nat.add_le_add_left e₁.1 _)) l₁
    · intro r d₁ w₁ e₁ l₁ v₁
      rw [← v₁]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) d₁ w₁ (hd.trans e₁) r l₁

theorem prodM_spec {inp : Nat → R} (hi : Inputs inp)
    {α : Type} (f : α → B Nat) (g : α → R) {d : Dag} (hw : Wf d) (xs : List α)
    (hf : ∀ x ∈ xs, YieldsFrom d inp (f x) (g x)) :
    Yields d inp (prodM xs f) (xs.foldl (fun s x => CommRingOps.mul s (g x)) one) := by
  have h1 : den d.ops inp 1 = one := by rw [den_lt inp (by decide), hi.one]
  have := prodM_from hi f g d xs hf d hw (Ext.refl d) 1
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _))
  rwa [h1] at this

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
  have hyp : ∀ n ∈ v, YieldsFrom d inp (mul n x)
      (CommRingOps.mul (den d.ops inp n) (den d.ops inp x)) := by
    intro n hn d₂ w₂ e₂
    rw [← den_ext e₂ inp n (hv n hn), ← den_ext e₂ inp x hx]
    exact mul_spec hi w₂ (Nat.lt_of_lt_of_le (hv n hn) (Nat.add_le_add_left e₂.1 _))
      (Nat.lt_of_lt_of_le hx (Nat.add_le_add_left e₂.1 _))
  rcases hH : (v.mapM fun n => mul n x).run d with ⟨hs, d₁⟩
  obtain ⟨w₁, e₁, l₁, v₁⟩ := mapM_from (fun n => mul n x)
    (fun n => CommRingOps.mul (den d.ops inp n) (den d.ops inp x)) d v hyp d hw (Ext.refl d) hs d₁ hH
  rw [hH, run_bind] at h
  have hyp2 : ∀ p ∈ v.zip hs, YieldsFrom d₁ inp (xor p.1 p.2)
      (CommRingOps.add (den d₁.ops inp p.1) (den d₁.ops inp p.2)) := by
    intro p hp d₂ w₂ e₂
    have h1 : p.1 < inputCount + d₁.ops.size :=
      Nat.lt_of_lt_of_le (hv _ (List.of_mem_zip hp).1) (Nat.add_le_add_left e₁.1 _)
    have h2 := l₁ _ (List.of_mem_zip hp).2
    rw [← den_ext e₂ inp _ h1, ← den_ext e₂ inp _ h2]
    exact xor_spec two hi w₂ (Nat.lt_of_lt_of_le h1 (Nat.add_le_add_left e₂.1 _))
      (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left e₂.1 _))
  rcases hL : ((v.zip hs).mapM fun p => xor p.1 p.2).run d₁ with ⟨ls, d₂⟩
  obtain ⟨w₂, e₂, l₂, v₂⟩ := mapM_from (fun p : Nat × Nat => xor p.1 p.2)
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

/-- Equality weight `i` of a point, coordinate zero the lowest bit. -/
def tab : List R → Nat → R
  | [], _ => one
  | p :: ps, i => CommRingOps.mul (if i % 2 = 1 then p else CommRingOps.add one p) (tab ps (i / 2))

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

/-- `1 + a + b` for two nodes of `d₀`, from any extension. -/
theorem agree_from (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {d₀ : Dag} {a b : Nat} (ha : a < inputCount + d₀.ops.size) (hb : b < inputCount + d₀.ops.size) :
    YieldsFrom d₀ inp (do xor (← xor 1 a) b)
      (CommRingOps.add (CommRingOps.add one (den d₀.ops inp a)) (den d₀.ops inp b)) := by
  intro d hw hd
  have ha' := Nat.lt_of_lt_of_le ha (Nat.add_le_add_left hd.1 _)
  have hb' := Nat.lt_of_lt_of_le hb (Nat.add_le_add_left hd.1 _)
  have h1 : den d.ops inp 1 = one := by rw [den_lt inp (by decide), hi.one]
  refine Yields.bind (xor_spec two hi hw (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)) ha')
    fun r d₁ w₁ e₁ l₁ v₁ => ?_
  have hb₁ := Nat.lt_of_lt_of_le hb' (Nat.add_le_add_left e₁.1 _)
  have := xor_spec two hi w₁ l₁ hb₁
  rwa [v₁, h1, den_ext e₁ inp b hb', den_ext hd inp a ha, den_ext hd inp b hb] at this

/-- **`matchT a b` denotes the product of `1 + a_j + b_j`**, the equality
weight of two points. -/
theorem matchT_spec (two : ∀ x : R, CommRingOps.add x x = zero) {inp : Nat → R} (hi : Inputs inp)
    {d : Dag} (hw : Wf d) (a b : List Nat) (ha : ∀ x ∈ a, x < inputCount + d.ops.size)
    (hb : ∀ x ∈ b, x < inputCount + d.ops.size) :
    Yields d inp (matchT a b) ((a.zip b).foldl (fun s p => CommRingOps.mul s
      (CommRingOps.add (CommRingOps.add one (den d.ops inp p.1)) (den d.ops inp p.2))) one) :=
  prodM_spec hi _ _ hw _ fun _ hp =>
    agree_from two hi (ha _ (List.of_mem_zip hp).1) (hb _ (List.of_mem_zip hp).2)

#assert_std_axioms node_spec
#assert_std_axioms xor_spec
#assert_std_axioms mul_spec
#assert_std_axioms totalM_spec
#assert_std_axioms prodM_spec
#assert_std_axioms mapM_from
#assert_std_axioms eqStep_spec
#assert_std_axioms eqT_spec
#assert_std_axioms matchT_spec

end Dreggference.Evm.P3OrdinaryTape

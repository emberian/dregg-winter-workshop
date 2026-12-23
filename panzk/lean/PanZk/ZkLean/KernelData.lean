-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelReps
import PanZk.ZkLean.KernelFixtureModel
import Dsig.Tactics.StdAxioms

/-!
# PanZk.ZkLean.KernelData — any plain inductive type in a set model of the kernel

A plain inductive type has no parameters and no indices, and each field of a constructor is of the type itself or of another such
type: `Nat`, bits, lists of these, expressions, programs. `Data` describes one: its names and its constructors with their fields. The
declarations that the kernel makes of it are written from that (`recTy`, `info`).

Such a type is countable, so in the model it is the set of numbers: `con j as` is the number of the `j`th constructor at arguments
with the numbers `as`, and every number is of one constructor at one list of arguments (`split_con`, `con_split`). `fold` is recursion on
numbers read that way.

* `recV`: the value of the recursor. It is in the set its declared type denotes (`el_recV`, `ty_rec`).
* `rec_rule`: each of its rules holds of it.
* `v_rec`: with a motive that is one type it is Lean's recursor.

`IsData C S` is what this asks of the values `C` of an environment's names.
-/

namespace PanZk.ZkLean.KernelData

open PanZk.ZkLean
open PanZk.ZkLean.KernelModel hiding val entries constVal
open Rep

set_option autoImplicit false

/-! ## Numbers for terms -/

/-- `2 ^ a * (2 * b + 1) - 1`: every number is of one pair. -/
def pr : Nat → Nat → Nat
  | 0, b => 2 * b
  | a + 1, b => 2 * pr a b + 1

def unpr (n : Nat) : Nat × Nat :=
  if h : n % 2 = 0 then (0, n / 2) else
    have : n / 2 < n := by omega
    ((unpr (n / 2)).1 + 1, (unpr (n / 2)).2)

theorem unpr_pr : ∀ a b, unpr (pr a b) = (a, b)
  | 0, b => by rw [pr, unpr]; simp
  | a + 1, b => by
    have h : (2 * pr a b + 1) / 2 = pr a b := by omega
    rw [pr, unpr, dite_eq_right (by omega), h, unpr_pr a b]

theorem pr_unpr (n : Nat) : pr (unpr n).1 (unpr n).2 = n := by
  rw [unpr]
  split
  · show 2 * (n / 2) = n; omega
  · have : n / 2 < n := by omega
    show 2 * pr (unpr (n / 2)).1 (unpr (n / 2)).2 + 1 = n
    rw [pr_unpr (n / 2)]; omega
termination_by n

theorem le_pr : ∀ a b, a ≤ pr a b ∧ b ≤ pr a b
  | 0, b => by rw [pr]; omega
  | a + 1, b => by have := le_pr a b; rw [pr]; omega

/-- The number of a list whose length is known. -/
def tup : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: as => pr a (tup (b :: as))

def untup : Nat → Nat → List Nat
  | 0, _ => []
  | 1, n => [n]
  | k + 2, n => (unpr n).1 :: untup (k + 1) (unpr n).2

theorem untup_tup : ∀ as : List Nat, untup as.length (tup as) = as
  | [] => rfl
  | [_] => rfl
  | a :: b :: as => by
    show (unpr (pr a (tup (b :: as)))).1 :: untup (b :: as).length (unpr (pr a (tup (b :: as)))).2 = _
    rw [unpr_pr, untup_tup (b :: as)]

theorem length_untup : ∀ k n, (untup k n).length = k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, _ => congrArg Nat.succ (length_untup (k + 1) _)

theorem tup_untup : ∀ k n, tup (untup (k + 1) n) = n
  | 0, _ => rfl
  | k + 1, n => by
    have h := tup_untup k (unpr n).2
    obtain ⟨b, bs, e⟩ : ∃ b bs, untup (k + 1) (unpr n).2 = b :: bs := by cases k <;> exact ⟨_, _, rfl⟩
    show tup ((unpr n).1 :: untup (k + 1) (unpr n).2) = n
    rw [e] at h ⊢
    show pr _ (tup (b :: bs)) = n
    rw [h, pr_unpr]

theorem le_tup : ∀ (as : List Nat) (a : Nat), a ∈ as → a ≤ tup as
  | [x], a, h => by simp at h; subst h; exact Nat.le_refl _
  | x :: b :: as, a, h => by
    have p := le_pr x (tup (b :: as))
    rcases List.mem_cons.1 h with rfl | h
    · exact p.1
    · exact Nat.le_trans (le_tup (b :: as) a h) p.2

/-! ## Descriptions -/

/-- A field of a constructor: of the type itself, or of the type named `c`. -/
inductive Fld where
  | self
  | of (c : Nat)
  deriving DecidableEq

/-- A plain inductive type: its name, its recursor's, how many constructors have no field (they come first) and each constructor's name
and fields. -/
structure Data where
  iT : Nat
  iRec : Nat
  z : Nat
  ctors : List (Nat × List Fld)

/-- The values at the recursive fields. -/
def selfs : List Fld → List Nat → List Nat
  | .self :: fs, a :: as => a :: selfs fs as
  | .of _ :: fs, _ :: as => selfs fs as
  | _, _ => []

theorem of_selfs : ∀ {fs : List Fld} {as : List Nat} {a : Nat}, a ∈ selfs fs as → a ∈ as ∧ Fld.self ∈ fs
  | .self :: fs, x :: as, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := of_selfs h; simp [this]
  | .of _ :: fs, x :: as, a, h => by have := of_selfs (fs := fs) h; simp [this]
  | [], _, _, h => by simp [selfs] at h
  | .self :: _, [], _, h => by simp [selfs] at h
  | .of _ :: _, [], _, h => by simp [selfs] at h

namespace Data
variable (S : Data)

abbrev n : Nat := S.ctors.length
def fs (j : Nat) : List Fld := (S.ctors.getD j (0, [])).2

/-- The constructors without fields come first, some have fields, and the first constructor is not recursive. -/
def ok : Bool := decide (S.z < S.n) && (List.range S.n).all (fun j => decide ((S.fs j).length = 0 ↔ j < S.z)) && !(S.fs 0).contains .self

/-- The number of constructor `j` at arguments with the numbers `as`. -/
def con (j : Nat) (as : List Nat) : Nat := if j < S.z then j else S.z + ((S.n - S.z) * tup as + (j - S.z))

def split (n : Nat) : Nat × List Nat :=
  if n < S.z then (n, []) else
    (S.z + (n - S.z) % (S.n - S.z), untup (S.fs (S.z + (n - S.z) % (S.n - S.z))).length ((n - S.z) / (S.n - S.z)))

variable {S} (h : S.ok = true)
include h

theorem ok_z : S.z < S.n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
theorem ok_fs {j : Nat} (hj : j < S.n) : (S.fs j).length = 0 ↔ j < S.z := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h; exact h.1.2 j hj
theorem ok_self : Fld.self ∉ S.fs 0 := by
  simp only [ok, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h; exact h.2

theorem split_con {j : Nat} {as : List Nat} (hj : j < S.n) (hl : as.length = (S.fs j).length) : S.split (S.con j as) = (j, as) := by
  have hz := ok_z h
  have hf := ok_fs h hj
  unfold con
  split
  · rename_i k
    rw [split, ite_eq_left k]
    rw [hf.2 k] at hl
    rw [List.length_eq_zero_iff.1 hl]
  · rename_i k
    have e1 : (S.z + ((S.n - S.z) * tup as + (j - S.z)) - S.z) = (S.n - S.z) * tup as + (j - S.z) := by omega
    have e2 : ((S.n - S.z) * tup as + (j - S.z)) % (S.n - S.z) = j - S.z := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have e3 : ((S.n - S.z) * tup as + (j - S.z)) / (S.n - S.z) = tup as := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    rw [split, ite_eq_right (by omega), e1, e2, e3, show S.z + (j - S.z) = j by omega, ← hl, untup_tup]

theorem split_lt (n : Nat) : (S.split n).1 < S.n ∧ (S.split n).2.length = (S.fs (S.split n).1).length := by
  have hz := ok_z h
  unfold split
  split
  · rename_i k; exact ⟨by show n < _; omega, ((ok_fs h (by omega)).2 k).symm⟩
  · exact ⟨by have := Nat.mod_lt (n - S.z) (show 0 < S.n - S.z by omega); show S.z + _ < _; omega, length_untup _ _⟩

theorem con_split (n : Nat) : S.con (S.split n).1 (S.split n).2 = n := by
  have hz := ok_z h
  have hl := (split_lt h n).1
  unfold split at hl ⊢
  split at hl
  · rename_i k; simp only [k, ite_true]; exact ite_eq_left k
  · rename_i k
    simp only [k, ite_false] at hl ⊢
    have hf := ok_fs h hl
    obtain ⟨a, ha⟩ : ∃ a, (S.fs (S.z + (n - S.z) % (S.n - S.z))).length = a + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by have := hf.1 e; omega
    rw [con, ite_eq_right (by omega), ha, tup_untup]
    have := Nat.div_add_mod (n - S.z) (S.n - S.z)
    omega

theorem lt_con {j : Nat} {as : List Nat} {a : Nat} (hj : j < S.n) (ha : a ∈ selfs (S.fs j) as) : a < S.con j as := by
  have hz := ok_z h
  obtain ⟨h1, h2⟩ := of_selfs ha
  have h0 : j ≠ 0 := fun e => ok_self h (e ▸ h2)
  have hk : ¬ j < S.z := fun k => by rw [List.length_eq_zero_iff.1 ((ok_fs h hj).2 k)] at h2; simp at h2
  have := le_tup as a h1
  have : tup as ≤ (S.n - S.z) * tup as := Nat.le_mul_of_pos_left _ (by omega)
  rw [con, ite_eq_right hk]
  omega

theorem lt_of_split {n a : Nat} (ha : a ∈ selfs (S.fs (S.split n).1) (S.split n).2) : a < n := by
  have := lt_con h (split_lt h n).1 ha
  rwa [con_split h] at this

omit h in
/-- Recursion on numbers read as terms: `alg` gets the constructor, its arguments' numbers and the values at the recursive ones. -/
def fold {X : Type _} (S : Data) (h : S.ok = true) (alg : Nat → List Nat → List X → X) (n : Nat) : X :=
  alg (S.split n).1 (S.split n).2 ((selfs (S.fs (S.split n).1) (S.split n).2).attach.map fun r => fold S h alg r.1)
termination_by n
decreasing_by exact lt_of_split h r.2

theorem fold_con {X : Type _} (alg : Nat → List Nat → List X → X) {j : Nat} {as : List Nat} (hj : j < S.n) (hl : as.length = (S.fs j).length) :
    S.fold h alg (S.con j as) = alg j as ((selfs (S.fs j) as).map (S.fold h alg)) := by
  rw [fold, List.attach_map_val (f := S.fold h alg), split_con h hj hl]

theorem ind {P : Nat → Prop} (step : ∀ j as, j < S.n → as.length = (S.fs j).length → (∀ r ∈ selfs (S.fs j) as, P r) → P (S.con j as)) (n : Nat) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := step _ _ (split_lt h n).1 (split_lt h n).2 fun r hr => ih r (lt_of_split h hr)
    rwa [con_split h] at this

/-! Induction, a constructor at a time. -/

variable {P : Nat → Prop}

omit h in
def StepF (S : Data) (P : Nat → Prop) (j : Nat) : List Nat → List Fld → Prop
  | ns, [] => P (S.con j ns)
  | ns, .self :: fs => ∀ a, P a → StepF S P j (ns ++ [a]) fs
  | ns, .of _ :: fs => ∀ a, StepF S P j (ns ++ [a]) fs

omit h in
def Steps (S : Data) (P : Nat → Prop) : Nat → List (Nat × List Fld) → Prop
  | _, [] => True
  | j, p :: cs => S.StepF P j [] p.2 ∧ Steps S P (j + 1) cs

omit h in
theorem StepF.to {j : Nat} : ∀ {fs : List Fld} {ns as : List Nat}, S.StepF P j ns fs → as.length = fs.length → (∀ r ∈ selfs fs as, P r) → P (S.con j (ns ++ as))
  | [], ns, [], h, _, _ => by rw [List.append_nil]; exact h
  | .self :: fs, ns, a :: as, h, hl, hr => by
    have := StepF.to (h a (hr a (by simp [selfs]))) (Nat.succ.inj hl) fun r hr' => hr r (by simp [selfs, hr'])
    rwa [List.append_assoc] at this
  | .of _ :: fs, ns, a :: as, h, hl, hr => by
    have := StepF.to (h a) (Nat.succ.inj hl) hr
    rwa [List.append_assoc] at this

omit h in
theorem Steps.get : ∀ {cs : List (Nat × List Fld)} {j₀ j : Nat}, S.Steps P j₀ cs → j < cs.length → S.StepF P (j₀ + j) [] (cs.getD j (0, [])).2
  | _ :: _, _, 0, h, _ => h.1
  | p :: cs, j₀, j + 1, h, hj => by
    have := Steps.get (cs := cs) (j₀ := j₀ + 1) (j := j) h.2 (Nat.lt_of_succ_lt_succ hj)
    rwa [show j₀ + 1 + j = j₀ + (j + 1) by omega] at this

theorem ind_ctors (hs : S.Steps P 0 S.ctors) : ∀ n, P n := ind h fun j as hj hl hr => by
  have := hs.get hj
  rw [Nat.zero_add] at this
  exact this.to hl hr

end Data

/-! ## The declarations -/

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app
abbrev nameE (c : Nat) : Expr := .const c []

/-- Places seen from under one more binder. -/
def up (l : List Nat) : List Nat := l.map (· + 1)

/-- The recursive ones among the fields so far, `r` being a new one at the field `f`. -/
def nxt (rs : List Nat) (r : Nat) : Fld → List Nat
  | .self => rs ++ [r]
  | .of _ => rs

/-- `m r₀ → … → m (K as)`, the motive `m` and the arguments being at the places `d` and `as`, `t` binders out. -/
def ihE (d K : Nat) (as : List Nat) : Nat → List Nat → Expr
  | t, [] => v (d + t) ⬝ Expr.mkApps (nameE K) (as.map fun i => v (i + t))
  | t, r :: rs => Pi (v (d + t) ⬝ v (r + t)) (ihE d K as (t + 1) rs)

/-- Under a motive and the minor premises: the places of those premises. -/
def places : List Nat → List (Nat × List Fld) → List Nat
  | l, [] => l
  | l, _ :: cs => places (up l ++ [0]) cs

namespace Data
variable (S : Data)

def fldE : Fld → Expr
  | .self => nameE S.iT
  | .of c => nameE c

/-- The type of the minor premise of the constructor `K`. -/
def minorE (K : Nat) : Nat → List Nat → List Nat → List Fld → Expr
  | d, as, rs, [] => ihE d K as 0 rs
  | d, as, rs, f :: fs => Pi (S.fldE f) (minorE K (d + 1) (up as ++ [0]) (nxt (up rs) 0 f) fs)

/-- The minor premises of `cs`, bound by `Q`, around `e`. -/
def telE (Q : Expr → Expr → Expr) : Nat → List (Nat × List Fld) → Expr → Expr
  | _, [], e => e
  | d, (K, fs) :: cs, e => Q (S.minorE K d [] [] fs) (telE Q (d + 1) cs e)

def motE : Expr := Pi (nameE S.iT) (.sort (.param 1))

/-- The type of the recursor. -/
def recTy : Expr := Pi S.motE (S.telE .forallE 0 S.ctors (Pi (nameE S.iT) (v (S.n + 1) ⬝ v 0)))

/-- `λ as, h as (rec … r₀) …`. -/
def bodyE : Nat → List Nat → List Nat → List Nat → List Fld → Expr
  | h, ps, as, rs, [] => Expr.mkApps (Expr.mkApps (v h) (as.map v)) (rs.map fun r => .app (Expr.mkApps (.const S.iRec [.param 1]) (ps.map v)) (v r))
  | h, ps, as, rs, f :: fs => L (S.fldE f) (bodyE (h + 1) (up ps) (up as ++ [0]) (nxt (up rs) 0 f) fs)

def rhs (j : Nat) (fs : List Fld) : Expr :=
  L S.motE (S.telE .lam 0 S.ctors (S.bodyE ((places [] S.ctors).getD j 0) (S.n :: places [] S.ctors) [] [] fs))

def rulesFrom : Nat → List (Nat × List Fld) → List RecRule
  | _, [] => []
  | j, (K, fs) :: cs => ⟨K, fs.length, S.rhs j fs⟩ :: rulesFrom (j + 1) cs

def info : RecInfo := ⟨S.iT, 0, 1, S.n, 0, S.rulesFrom 0 S.ctors, true⟩

theorem of_rulesFrom : ∀ {cs : List (Nat × List Fld)} {j : Nat} {r : RecRule}, r ∈ S.rulesFrom j cs →
    ∃ i p, cs[i]? = some p ∧ r = ⟨p.1, p.2.length, S.rhs (j + i) p.2⟩
  | [], _, _, h => by simp [rulesFrom] at h
  | (K, fs) :: cs, j, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, (K, fs), rfl, rfl⟩
    · obtain ⟨i, p, h1, rfl⟩ := of_rulesFrom h
      exact ⟨i + 1, p, h1, by rw [show j + 1 + i = j + (i + 1) by omega]⟩

end Data

/-! ## Values -/

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-- A number in the model. -/
noncomputable abbrev nu (n : Nat) : M.V := c n

def apps : M.V → List M.V → M.V
  | f, [] => f
  | f, a :: as => apps (M.app f a) as

/-- Products and functions of several arguments, whose domains do not depend on each other. -/
def piN : List M.V → M.V → M.V
  | [], B => B
  | T :: Ts, B => M.pi T fun _ => piN Ts B
def lamN : List M.V → List M.V → (List M.V → M.V) → M.V
  | [], acc, F => F acc
  | T :: Ts, acc, F => M.lam T fun x => lamN Ts (acc ++ [x]) F

/-- The type of a function of `k` numbers. -/
def conT : Nat → M.V
  | 0 => M.nat
  | k + 1 => M.pi M.nat fun _ => conT k

noncomputable def ihV (m T : M.V) : List Nat → M.V
  | [] => T
  | r :: rs => M.pi (M.app m (nu r)) fun _ => ihV m T rs

variable (M) in
/-- Motives into `Sort u`. -/
abbrev mot (u : Nat) : M.V := M.pi M.nat fun _ => M.U u

namespace Data
variable (S : Data)

noncomputable def minorV (m : M.V) (j : Nat) : List Nat → List Nat → List Fld → M.V
  | ns, rs, [] => ihV m (M.app m (nu (S.con j ns))) rs
  | ns, rs, f :: fs => fam fun n : Nat => minorV m j (ns ++ [n]) (nxt rs n f) fs

noncomputable def minsV (m : M.V) : Nat → List (Nat × List Fld) → List M.V
  | _, [] => []
  | j, p :: cs => S.minorV m j [] [] p.2 :: minsV m (j + 1) cs

/-- Recursion with the minor premises `hs`. -/
noncomputable def R (h : S.ok = true) (hs : List M.V) : Nat → M.V :=
  S.fold h fun j as xs => apps (apps (hs.getD j M.pt) (as.map nu)) xs

/-- The recursor and its type. -/
noncomputable def recV (h : S.ok = true) (u : Nat) : Pt M :=
  (M.lam (mot M u) fun m => lamN (S.minsV m 0 S.ctors) [] fun hs => fn (S.R h hs),
   M.pi (mot M u) fun m => piN (S.minsV m 0 S.ctors) (fam fun n : Nat => M.app m (nu n)))

/-- `p` is the constructor `j` after the arguments `ns`, with `k` more to come. -/
def Con (j : Nat) (ns : List Nat) (k : Nat) (p : Pt M) : Prop :=
  p.2 = conT k ∧ M.El p.1 p.2 ∧ ∀ as : List Nat, as.length = k → apps p.1 (as.map nu) = nu (S.con j (ns ++ as))

theorem R_con {S : Data} {h : S.ok = true} {hs : List M.V} {j : Nat} {as : List Nat} (hj : j < S.n) (hl : as.length = (S.fs j).length) :
    S.R h hs (S.con j as) = apps (apps (hs.getD j M.pt) (as.map nu)) ((selfs (S.fs j) as).map (S.R h hs)) := fold_con h _ hj hl

end Data

/-- What the values `C` give the names of `S`. -/
structure IsData (C : Vals M) (S : Data) : Prop where
  ok : S.ok = true
  type : ∀ us, C S.iT us = (M.nat, M.U 1)
  fld : ∀ p ∈ S.ctors, ∀ f ∈ p.2, ∀ c, f = .of c → C c [] = (M.nat, M.U 1)
  ctor : ∀ j p, S.ctors[j]? = some p → ∀ us, S.Con j [] p.2.length (C p.1 us)
  recr : ∀ ns, C S.iRec ns = S.recV ok (ns.getD 0 0)

/-! ## Elements -/

/-- An element of a represented set is one of the type. -/
theorem of_el {T : Type} [Rep M T] {x : M.V} (h : M.El x (D T)) : ∃ t : T, x = c t := ⟨r x, (cr x h).symm⟩

theorem apps_append : ∀ (as bs : List M.V) (f : M.V), apps f (as ++ bs) = apps (apps f as) bs
  | [], _, _ => rfl
  | a :: as, bs, f => apps_append as bs (M.app f a)

theorem nxt_selfs (rs : List Nat) (n : Nat) (f : Fld) (fs : List Fld) (as : List Nat) : nxt rs n f ++ selfs fs as = rs ++ selfs (f :: fs) (n :: as) := by
  cases f <;> simp [nxt, selfs]

theorem conT_eq : ∀ k, conT k = piN (List.replicate k M.nat) M.nat
  | 0 => rfl
  | k + 1 => congrArg (M.pi M.nat) (funext fun _ => conT_eq k)

/-- Elements, one by one. -/
def Els : List M.V → List M.V → Prop
  | [], [] => True
  | h :: hs, T :: Ts => M.El h T ∧ Els hs Ts
  | _, _ => False

theorem Els.len : ∀ {hs Ts : List M.V}, Els hs Ts → hs.length = Ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ (Els.len h.2)

theorem el_lamN {F : List M.V → M.V} {B : M.V} : ∀ {Ts acc : List M.V}, (∀ hs, Els hs Ts → M.El (F (acc ++ hs)) B) → M.El (lamN Ts acc F) (piN Ts B)
  | [], acc, h => by have := h [] trivial; rwa [List.append_nil] at this
  | T :: Ts, acc, h => M.lam_mem _ _ _ fun x hx => el_lamN fun hs hh => by
    have := h (x :: hs) ⟨hx, hh⟩
    rwa [List.append_assoc]

theorem apps_lamN {F : List M.V → M.V} : ∀ {Ts acc hs : List M.V}, Els hs Ts → apps (lamN Ts acc F) hs = F (acc ++ hs)
  | [], acc, [], _ => by rw [List.append_nil]; rfl
  | T :: Ts, acc, x :: hs, h => by
    show apps (M.app (M.lam T _) x) hs = _
    rw [M.beta _ _ _ h.1, apps_lamN h.2, List.append_assoc]; rfl

theorem el_ihs {m T : M.V} {g : Nat → M.V} : ∀ {rs : List Nat} {f : M.V}, M.El f (ihV m T rs) → (∀ r ∈ rs, M.El (g r) (M.app m (nu r))) →
    M.El (apps f (rs.map g)) T
  | [], _, hf, _ => hf
  | r :: rs, f, hf, h => el_ihs (rs := rs) (M.app_mem _ _ _ _ hf (h r (by simp))) fun r hr => h r (by simp [hr])

namespace Data
variable {S : Data}

theorem el_args {m : M.V} {j : Nat} : ∀ {fs : List Fld} {as ns rs : List Nat} {f : M.V}, M.El f (S.minorV m j ns rs fs) → as.length = fs.length →
    M.El (apps f (as.map nu)) (ihV m (M.app m (nu (S.con j (ns ++ as)))) (rs ++ selfs fs as))
  | [], [], ns, rs, f, hf, _ => by simpa [selfs, apps, minorV] using hf
  | f₀ :: fs, a :: as, ns, rs, f, hf, hl => by
    have := el_args (el_app (B := fun n : Nat => S.minorV m j (ns ++ [n]) (nxt rs n f₀) fs) hf a) (Nat.succ.inj hl)
    rwa [nxt_selfs, List.append_assoc] at this

theorem els_get {m : M.V} : ∀ {cs : List (Nat × List Fld)} {j₀ j : Nat} {hs : List M.V}, Els hs (S.minsV m j₀ cs) → j < cs.length →
    M.El (hs.getD j M.pt) (S.minorV m (j₀ + j) [] [] (cs.getD j (0, [])).2)
  | _ :: _, _, 0, _ :: _, h, _ => h.1
  | p :: cs, j₀, j + 1, x :: hs, h, hj => by
    have := els_get (cs := cs) (j₀ := j₀ + 1) (j := j) h.2 (Nat.lt_of_succ_lt_succ hj)
    rwa [show j₀ + 1 + j = j₀ + (j + 1) by omega] at this

theorem el_R (h : S.ok = true) {m : M.V} {hs : List M.V} (hh : Els hs (S.minsV m 0 S.ctors)) (n : Nat) : M.El (S.R h hs n) (M.app m (nu n)) := by
  refine ind h (P := fun n => M.El (S.R h hs n) (M.app m (nu n))) (fun j as hj hl ih => ?_) n
  rw [R_con hj hl]
  have := els_get hh hj
  rw [Nat.zero_add] at this
  have := el_args this hl
  rw [List.nil_append, List.nil_append] at this
  exact el_ihs this ih

theorem el_recV (h : S.ok = true) (u : Nat) : M.El (S.recV (M := M) h u).1 (S.recV (M := M) h u).2 :=
  M.lam_mem _ _ _ fun _ _ => el_lamN fun _ hh => el_fn fun n => el_R h hh n

end Data

/-! ## Terms -/

variable {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-- Instantiated levels. -/
theorem h_inst {e : Expr} (ps : List Nat) (us : List Level) {x T : M.V} (h : H C (ext ps (us.map (Level.eval ℓ)) ℓ) ρ e [] x T) :
    H C ℓ ρ (e.instLevels ps us) [] x T := by
  refine ⟨?_, h.2⟩
  show (sem M C ℓ ρ _).1 _ _ _
  rw [sem_instLevels]; exact h.1

/-- Terms that denote numbers. -/
def Dens (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (σ : List (Pt M)) : List Expr → List Nat → Prop
  | [], [] => True
  | e :: es, n :: ns => V C ℓ ρ e σ n ∧ Dens C ℓ ρ σ es ns
  | _, _ => False

/-- Terms that denote elements. -/
def HsE (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (σ : List (Pt M)) : List Expr → List M.V → List M.V → Prop
  | [], [], [] => True
  | e :: es, h :: hs, T :: Ts => H C ℓ ρ e σ h T ∧ HsE C ℓ ρ σ es hs Ts
  | _, _, _ => False

theorem HsE.els : ∀ {es : List Expr} {hs Ts : List M.V}, HsE C ℓ ρ σ es hs Ts → Els hs Ts
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨h.1.2, HsE.els h.2⟩

/-- Variables that are numbers. -/
def Nums (σ : List (Pt M)) : List Nat → List Nat → Prop
  | [], [] => True
  | i :: is, n :: ns => σ[i]? = some (nu n, M.nat) ∧ Nums σ is ns
  | _, _ => False

theorem Nums.up {p : Pt M} : ∀ {is ns : List Nat}, Nums σ is ns → Nums (p :: σ) (up is) ns
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, Nums.up h.2⟩

theorem Nums.snoc {i n : Nat} (hi : σ[i]? = some (nu n, M.nat)) : ∀ {is ns : List Nat}, Nums σ is ns → Nums σ (is ++ [i]) (ns ++ [n])
  | [], [], _ => ⟨hi, trivial⟩
  | _ :: _, _ :: _, h => ⟨h.1, Nums.snoc hi h.2⟩

theorem Nums.nxt {is ns : List Nat} {p : Pt M} {n : Nat} (hp : p = (nu n, M.nat)) (h : Nums σ is ns) (f : Fld) :
    Nums (p :: σ) (nxt (KernelData.up is) 0 f) (nxt ns n f) := by
  cases f with
  | self => exact h.up.snoc (by rw [hp]; rfl)
  | of _ => exact h.up

theorem Nums.dens {σ' : List (Pt M)} {t : Nat} (hs : ∀ i x, σ[i]? = some x → σ'[i + t]? = some x) : ∀ {is ns : List Nat}, Nums σ is ns →
    Dens C ℓ ρ σ' (is.map fun i => v (i + t)) ns
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨v_var (hs _ _ h.1), Nums.dens hs h.2⟩

/-- Variables that are elements. -/
def Looks (σ : List (Pt M)) : List Nat → List M.V → List M.V → Prop
  | [], [], [] => True
  | i :: is, h :: hs, T :: Ts => (σ[i]? = some (h, T) ∧ M.El h T) ∧ Looks σ is hs Ts
  | _, _, _ => False

theorem Looks.up {p : Pt M} : ∀ {is : List Nat} {hs Ts : List M.V}, Looks σ is hs Ts → Looks (p :: σ) (up is) hs Ts
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨h.1, Looks.up h.2⟩

theorem Looks.snoc {i : Nat} {x T : M.V} (hi : σ[i]? = some (x, T) ∧ M.El x T) : ∀ {is : List Nat} {hs Ts : List M.V}, Looks σ is hs Ts →
    Looks σ (is ++ [i]) (hs ++ [x]) (Ts ++ [T])
  | [], [], [], _ => ⟨hi, trivial⟩
  | _ :: _, _ :: _, _ :: _, h => ⟨h.1, Looks.snoc hi h.2⟩

theorem Looks.hsE : ∀ {is : List Nat} {hs Ts : List M.V}, Looks σ is hs Ts → HsE C ℓ ρ σ (is.map v) hs Ts
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨h_var h.1.1 h.1.2, Looks.hsE h.2⟩

theorem h_con : ∀ {es : List Expr} {as : List Nat} {f : Expr} {fv : M.V}, H C ℓ ρ f σ fv (conT as.length) → Dens C ℓ ρ σ es as →
    H C ℓ ρ (Expr.mkApps f es) σ (apps fv (as.map nu)) M.nat
  | [], [], _, _, hf, _ => hf
  | _ :: es, _ :: as, _, _, hf, h => h_con (es := es) (as := as) (h_app hf h.1) h.2

theorem h_redN {F : List M.V → M.V} {B : M.V} : ∀ {Ts acc hs : List M.V} {es : List Expr} {f : Expr}, H C ℓ ρ f σ (lamN Ts acc F) (piN Ts B) →
    HsE C ℓ ρ σ es hs Ts → H C ℓ ρ (Expr.mkApps f es) σ (F (acc ++ hs)) B
  | [], acc, [], [], _, hf, _ => by rw [List.append_nil]; exact hf
  | T :: Ts, acc, x :: hs, e :: es, _, hf, h => by
    have := h_redN (es := es) (Ts := Ts) (hs := hs) (acc := acc ++ [x]) (h_red (F := fun x => lamN Ts (acc ++ [x]) F) (B := fun _ => piN Ts B) hf h.1) h.2
    rwa [List.append_assoc] at this
  | [], _, _ :: _, es, _, _, h => by cases es <;> exact h.elim
  | _ :: _, _, [], es, _, _, h => by cases es <;> exact h.elim

theorem h_ihs {m T : M.V} {g : Nat → M.V} {q : Nat → Expr} : ∀ {is rs : List Nat} {f : Expr} {fv : M.V}, H C ℓ ρ f σ fv (ihV m T rs) → Nums σ is rs →
    (∀ i r, σ[i]? = some (nu r, M.nat) → H C ℓ ρ (q i) σ (g r) (M.app m (nu r))) → H C ℓ ρ (Expr.mkApps f (is.map q)) σ (apps fv (rs.map g)) T
  | [], [], _, _, hf, _, _ => hf
  | _ :: is, _ :: rs, _, _, hf, h, hq => h_ihs (is := is) (rs := rs) (h_app hf (hq _ _ h.1)) h.2 hq

/-- The conclusion of a minor premise. -/
theorem t_ih {d K q u : Nat} {as : List Nat} {m : M.V} (hd : σ[d]? = some (m, mot M u)) (hm : M.El m (mot M u))
    (hc : ∀ t σ', (∀ i x, σ[i]? = some x → σ'[i + t]? = some x) → H C ℓ ρ (Expr.mkApps (nameE K) (as.map fun i => v (i + t))) σ' (nu q) M.nat) :
    ∀ {rs rns : List Nat} {t : Nat} {σ' : List (Pt M)}, (∀ i x, σ[i]? = some x → σ'[i + t]? = some x) → Nums σ rs rns →
      Ty M C ℓ ρ (ihE d K as t rs) σ' (ihV m (M.app m (nu q)) rns)
  | [], [], t, _, hs, _ => h_ty (n := u) (h_app (B := fun _ => M.U u) (h_var (hs _ _ hd) hm) (hc t _ hs))
  | _ :: rs, _ :: rns, t, _, hs, h => ty_pi (h_ty (n := u) (h_app (B := fun _ => M.U u) (h_var (hs _ _ hd) hm) (h_var (hs _ _ h.1) (el (T := Nat) _))))
      fun _ _ => t_ih hd hm hc (rs := rs) (rns := rns) (t := t + 1) (fun i y hi => hs i y hi) h.2

namespace Data
variable {S : Data}

theorem h_args {m : M.V} {j : Nat} : ∀ {fs : List Fld} {as ns rs : List Nat} {es : List Expr} {f : Expr} {fv : M.V},
    H C ℓ ρ f σ fv (S.minorV m j ns rs fs) → Dens C ℓ ρ σ es as → as.length = fs.length →
    H C ℓ ρ (Expr.mkApps f es) σ (apps fv (as.map nu)) (ihV m (M.app m (nu (S.con j (ns ++ as)))) (rs ++ selfs fs as))
  | [], [], ns, rs, [], _, _, hf, _, _ => by simpa [selfs, apps, minorV, Expr.mkApps] using hf
  | f₀ :: fs, a :: as, ns, rs, e :: es, f, fv, hf, he, hl => by
    have := h_args (h_ap (B := fun n : Nat => S.minorV m j (ns ++ [n]) (nxt rs n f₀) fs) hf he.1) he.2 (Nat.succ.inj hl)
    rwa [nxt_selfs, List.append_assoc] at this

theorem t_fld (I : IsData C S) {p : Nat × List Fld} (hp : p ∈ S.ctors) {f : Fld} (hf : f ∈ p.2) : H C ℓ ρ (S.fldE f) σ M.nat (M.U 1) := by
  cases f with
  | self => exact h_const (I.type _) M.nat_U
  | of c => exact h_const (I.fld p hp _ hf c rfl) M.nat_U

theorem t_minor (I : IsData C S) {p : Nat × List Fld} {j u : Nat} (hp : S.ctors[j]? = some p) {m : M.V} (hm : M.El m (mot M u)) :
    ∀ {fs : List Fld} {σ : List (Pt M)} {d : Nat} {as rs ns rns : List Nat}, (∀ f ∈ fs, f ∈ p.2) → σ[d]? = some (m, mot M u) → Nums σ as ns → Nums σ rs rns →
      ns.length + fs.length = p.2.length → Ty M C ℓ ρ (S.minorE p.1 d as rs fs) σ (S.minorV m j ns rns fs)
  | [], σ, d, as, rs, ns, rns, _, hd, ha, hr, hl => by
    obtain ⟨c1, c2, c3⟩ := I.ctor j p hp []
    refine t_ih (t := 0) hd hm (fun t σ' hs => ?_) (fun _ _ h => h) hr
    have hl : ns.length = p.2.length := hl
    have := h_con (C := C) (ℓ := ℓ) (ρ := ρ) (h_const (c := p.1) (us := []) (x := (C p.1 []).1) (S := conT ns.length) (σ := σ') (by rw [hl, ← c1]; rfl) (by rw [hl, ← c1]; exact c2))
      (ha.dens hs)
    rwa [c3 ns hl, List.nil_append] at this
  | f :: fs, σ, d, as, rs, ns, rns, hf, hd, ha, hr, hl =>
    t_fam (h_ty (t_fld I (List.mem_of_getElem? hp) (hf f (by simp)))) fun n : Nat =>
      t_minor I hp hm (fun g hg => hf g (by simp [hg])) hd (ha.up.snoc rfl) (hr.nxt rfl f) (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega)

theorem h_type (I : IsData C S) : H C ℓ ρ (nameE S.iT) σ M.nat (M.U 1) := h_const (I.type _) M.nat_U

theorem t_mot (I : IsData C S) : Ty M C ℓ ρ S.motE σ (mot M (ℓ 1)) := ty_pi (h_ty (h_type I)) fun _ _ => t_sort _

/-- The minor premises as binders of a type. -/
theorem t_tel (I : IsData C S) {m B : M.V} {u : Nat} {e : Expr} (hm : M.El m (mot M u)) : ∀ {cs : List (Nat × List Fld)} {j d : Nat} {σ : List (Pt M)},
    (∀ i p, cs[i]? = some p → S.ctors[j + i]? = some p) → σ[d]? = some (m, mot M u) →
    (∀ σ' : List (Pt M), σ'[d + cs.length]? = some (m, mot M u) → Ty M C ℓ ρ e σ' B) → Ty M C ℓ ρ (S.telE .forallE d cs e) σ (piN (S.minsV m j cs) B)
  | [], _, _, σ, _, hd, h => h σ hd
  | p :: cs, j, d, σ, hc, hd, h => ty_pi (t_minor I (hc 0 p rfl) hm (fun _ h => h) hd trivial trivial (Nat.zero_add _)) fun _ _ =>
      t_tel I hm (cs := cs) (j := j + 1) (d := d + 1) (fun i q hq => by rw [show j + 1 + i = j + (i + 1) by omega]; exact hc (i + 1) q hq) hd
        fun σ' hσ => h σ' (by rw [show d + (p :: cs).length = d + 1 + cs.length by simp only [List.length_cons]; omega]; exact hσ)

/-- And of a function. -/
theorem h_tel (I : IsData C S) {m B : M.V} {u : Nat} {e : Expr} {F : List M.V → M.V} (hm : M.El m (mot M u)) :
    ∀ {cs : List (Nat × List Fld)} {j d : Nat} {σ : List (Pt M)} {is : List Nat} {hs Ts : List M.V},
    (∀ i p, cs[i]? = some p → S.ctors[j + i]? = some p) → σ[d]? = some (m, mot M u) → Looks σ is hs Ts →
    (∀ (σ' : List (Pt M)) (hs' : List M.V), σ'[d + cs.length]? = some (m, mot M u) → Looks σ' (places is cs) hs' (Ts ++ S.minsV m j cs) → H C ℓ ρ e σ' (F hs') B) →
    H C ℓ ρ (S.telE .lam d cs e) σ (lamN (S.minsV m j cs) hs F) (piN (S.minsV m j cs) B)
  | [], _, _, σ, _, hs, Ts, _, hd, hl, h => h σ hs hd (by rw [minsV, List.append_nil]; exact hl)
  | p :: cs, j, d, σ, is, hs, Ts, hc, hd, hl, h => h_lam (t_minor I (hc 0 p rfl) hm (fun _ h => h) hd trivial trivial (Nat.zero_add _)) fun x hx =>
      h_tel I hm (cs := cs) (j := j + 1) (d := d + 1) (is := up is ++ [0]) (hs := hs ++ [x]) (Ts := Ts ++ [S.minorV m j [] [] p.2])
        (fun i q hq => by rw [show j + 1 + i = j + (i + 1) by omega]; exact hc (i + 1) q hq) hd
        (hl.up.snoc ⟨rfl, hx⟩)
        fun σ' hs' hσ hl' => h σ' hs' (by rw [show d + (p :: cs).length = d + 1 + cs.length by simp only [List.length_cons]; omega]; exact hσ)
          (by rw [List.append_assoc] at hl'; exact hl')

/-- **The recursor's declared type denotes the set its value is taken in.** -/
theorem ty_rec (I : IsData C S) : Ty M C ℓ ρ S.recTy σ (S.recV (M := M) I.ok (ℓ 1)).2 :=
  ty_pi (t_mot I) fun m hm => t_tel I hm (fun i p h => by rwa [Nat.zero_add]) rfl fun σ' hσ =>
    t_fam (h_ty (h_type I)) fun n : Nat => h_ty (n := ℓ 1) (h_app (B := fun _ => M.U (ℓ 1)) (h_var (i := S.n + 1) (by rw [Nat.zero_add] at hσ; exact hσ) hm)
      (v_var (T := Nat) (i := 0) rfl))

/-- The recursor at a motive and minor premises. -/
theorem h_rec (I : IsData C S) {l : Level} {em : Expr} {es : List Expr} {m : M.V} {hs : List M.V} (hm : H C ℓ ρ em σ m (mot M (l.eval ℓ)))
    (hh : HsE C ℓ ρ σ es hs (S.minsV m 0 S.ctors)) :
    H C ℓ ρ (Expr.mkApps (.const S.iRec [l]) (em :: es)) σ (fn (S.R I.ok hs)) (fam fun n : Nat => M.app m (nu n)) :=
  h_redN (f := .app (.const S.iRec [l]) em) (es := es) (acc := []) (F := fun hs => fn (S.R I.ok hs))
    (h_red (F := fun m => lamN (S.minsV m 0 S.ctors) [] fun hs => fn (S.R I.ok hs)) (B := fun m => piN (S.minsV m 0 S.ctors) (fam fun n : Nat => M.app m (nu n)))
      (h_const (us := [l]) (I.recr _) (el_recV I.ok (l.eval ℓ))) hm) hh

/-! ## Rules -/

theorem looks_get {m : M.V} : ∀ {cs : List (Nat × List Fld)} {j₀ j : Nat} {is : List Nat} {hs : List M.V}, Looks σ is hs (S.minsV m j₀ cs) → j < cs.length →
    σ[is.getD j 0]? = some (hs.getD j M.pt, S.minorV m (j₀ + j) [] [] (cs.getD j (0, [])).2) ∧ M.El (hs.getD j M.pt) (S.minorV m (j₀ + j) [] [] (cs.getD j (0, [])).2)
  | _ :: _, _, 0, _ :: _, _ :: _, h, _ => h.1
  | p :: cs, j₀, j + 1, i :: is, x :: hs, h, hj => by
    have := looks_get (cs := cs) (j₀ := j₀ + 1) (j := j) h.2 (Nat.lt_of_succ_lt_succ hj)
    rwa [show j₀ + 1 + j = j₀ + (j + 1) by omega] at this
  | _ :: _, _, _, [], hs, h, _ => by cases hs <;> exact h.elim

/-- What a rule's right side is after the motive and the minor premises. -/
noncomputable def bodyV (g : Nat → M.V) (h : M.V) : List Nat → List Nat → List Fld → M.V
  | ns, rs, [] => apps (apps h (ns.map nu)) (rs.map g)
  | ns, rs, f :: fs => fn fun n : Nat => bodyV g h (ns ++ [n]) (nxt rs n f) fs
noncomputable def resV (S : Data) (m : M.V) (j : Nat) : List Nat → List Fld → M.V
  | ns, [] => M.app m (nu (S.con j ns))
  | ns, _ :: fs => fam fun n : Nat => resV S m j (ns ++ [n]) fs

theorem h_body (I : IsData C S) {p : Nat × List Fld} {j : Nat} (hp : S.ctors[j]? = some p) {m : M.V} {hs : List M.V} {hj : M.V} (hm : M.El m (mot M (ℓ 1))) :
    ∀ {fs : List Fld} {σ : List (Pt M)} {i d : Nat} {is as rs ns rns : List Nat}, (∀ f ∈ fs, f ∈ p.2) →
      (σ[i]? = some (hj, S.minorV m j [] [] p.2) ∧ M.El hj (S.minorV m j [] [] p.2)) → σ[d]? = some (m, mot M (ℓ 1)) → Looks σ is hs (S.minsV m 0 S.ctors) →
      Nums σ as ns → Nums σ rs rns → ns.length + fs.length = p.2.length → (∀ as', as'.length = fs.length → rns ++ selfs fs as' = selfs p.2 (ns ++ as')) →
      H C ℓ ρ (S.bodyE i (d :: is) as rs fs) σ (bodyV (S.R I.ok hs) hj ns rns fs) (S.resV m j ns fs)
  | [], σ, i, d, is, as, rs, ns, rns, _, hi, hd, hl, ha, hr, hn, hs' => by
    have hn : ns.length = p.2.length := hn
    have e : rns = selfs p.2 ns := by simpa [selfs] using hs' [] rfl
    have k := h_args (C := C) (ℓ := ℓ) (ρ := ρ) (h_var (C := C) (ℓ := ℓ) (ρ := ρ) hi.1 hi.2) (ha.dens (t := 0) (fun _ _ h => h)) hn
    rw [List.nil_append, List.nil_append, ← e] at k
    refine h_ihs (q := fun r => .app (Expr.mkApps (.const S.iRec [.param 1]) ((d :: is).map v)) (v r)) k hr fun i r h => ?_
    exact h_fap (F := S.R I.ok hs) (B := fun n : Nat => M.app m (nu n)) (h_rec I (l := .param 1) (h_var hd hm) hl.hsE) (v_var h)
  | f :: fs, σ, i, d, is, as, rs, ns, rns, hf, hi, hd, hl, ha, hr, hn, hs' =>
    h_fn (h_ty (t_fld I (List.mem_of_getElem? hp) (hf f (by simp)))) fun n : Nat =>
      h_body I hp hm (i := i + 1) (d := d + 1) (is := up is) (fun g hg => hf g (by simp [hg])) hi hd hl.up (ha.up.snoc rfl) (hr.nxt rfl f)
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)
        fun as' h' => by rw [nxt_selfs, hs' (n :: as') (congrArg Nat.succ h'), List.append_assoc]; rfl

theorem fs_get {j : Nat} {p : Nat × List Fld} (hp : S.ctors[j]? = some p) : j < S.n ∧ (S.ctors.getD j (0, [])).2 = p.2 := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hp
  exact ⟨hj, by rw [List.getD_eq_getElem?_getD, hp]; rfl⟩

theorem h_rhs (I : IsData C S) {p : Nat × List Fld} {j : Nat} (hp : S.ctors[j]? = some p) :
    H C ℓ ρ (S.rhs j p.2) [] (M.lam (mot M (ℓ 1)) fun m => lamN (S.minsV m 0 S.ctors) [] fun hs => bodyV (S.R I.ok hs) (hs.getD j M.pt) [] [] p.2)
      (M.pi (mot M (ℓ 1)) fun m => piN (S.minsV m 0 S.ctors) (S.resV m j [] p.2)) :=
  h_lam (t_mot I) fun m hm => h_tel I hm (is := []) (hs := []) (Ts := []) (fun i p h => by rwa [Nat.zero_add]) rfl trivial fun σ' hs hσ hl => by
    rw [List.nil_append] at hl
    rw [Nat.zero_add] at hσ
    obtain ⟨hj, e⟩ := fs_get hp
    have hi := looks_get hl hj
    rw [e, Nat.zero_add] at hi
    exact h_body I hp hm (fun _ h => h) hi hσ hl trivial trivial (Nat.zero_add _) fun _ _ => rfl

end Data

/-! ### Reading a spine back -/

/-- `f` denotes `F : T` or a proof. -/
def Only (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (f : Expr) (F T : M.V) : Prop := ∀ y S, Den M C ℓ ρ f [] y S → S = M.tr ∨ (y = F ∧ S = T)

/-- `f` denotes a proof alone. -/
def Proof (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (f : Expr) : Prop := ∀ y S, Den M C ℓ ρ f [] y S → S = M.tr

theorem Only.app {f a : Expr} {F A : M.V} {B : M.V → M.V} (h : Only C ℓ ρ f F (M.pi A B)) :
    Proof C ℓ ρ (.app f a) ∨ ∃ av, H C ℓ ρ a [] av A ∧ Only C ℓ ρ (.app f a) (M.app F av) (B av) := by
  have key : ∀ y S, Den M C ℓ ρ (.app f a) [] y S → S = M.tr ∨ ∃ av, H C ℓ ρ a [] av A ∧ y = M.app F av ∧ S = B av := by
    rintro y S (e | ⟨A', B', fv, av, hf, ef, ha, ea, rfl, rfl⟩)
    · exact .inl e
    by_cases ht : M.pi A' B' = M.tr
    · exact .inl ((M.pi_tr _ _).1 ht _ ea)
    rcases h _ _ hf with e | ⟨rfl, e⟩
    · exact absurd e ht
    · obtain ⟨rfl, hB⟩ := M.pi_inj _ _ _ _ _ ef ht e
      exact .inr ⟨av, ⟨ha, ea⟩, rfl, hB _ ea⟩
  by_cases k : ∃ av, H C ℓ ρ a [] av A
  · obtain ⟨av, hav⟩ := k
    refine .inr ⟨av, hav, fun y S d => (key y S d).imp_right ?_⟩
    rintro ⟨av', hav', rfl, rfl⟩
    obtain rfl := den_unique hav.1 hav'.1
    exact ⟨rfl, rfl⟩
  · exact .inl fun y S d => (key y S d).resolve_right fun ⟨av, hav, _⟩ => k ⟨av, hav⟩

theorem Only.apps {B : M.V} : ∀ {Ts : List M.V} {es : List Expr} {f : Expr} {F : M.V}, Only C ℓ ρ f F (piN Ts B) → es.length = Ts.length →
    Proof C ℓ ρ (Expr.mkApps f es) ∨ ∃ hs, HsE C ℓ ρ [] es hs Ts ∧ Only C ℓ ρ (Expr.mkApps f es) (apps F hs) B
  | [], [], _, _, h, _ => .inr ⟨[], trivial, h⟩
  | T :: Ts, e :: es, f, F, h, hl => by
    rcases Only.app (a := e) h with k | ⟨av, hav, k⟩
    · exact .inl fun y S d => spine_tr k es y S d
    · rcases Only.apps (es := es) k (Nat.succ.inj hl) with k | ⟨hs, hh, k⟩
      · exact .inl k
      · exact .inr ⟨av :: hs, ⟨hav, hh⟩, k⟩

theorem mkApps_append : ∀ (as bs : List Expr) (f : Expr), Expr.mkApps f (as ++ bs) = Expr.mkApps (Expr.mkApps f as) bs
  | [], _, _ => rfl
  | a :: as, bs, f => mkApps_append as bs (.app f a)

theorem HsE.nums : ∀ {k : Nat} {es : List Expr} {hs : List M.V}, HsE C ℓ ρ σ es hs (List.replicate k M.nat) → ∃ ns : List Nat, hs = ns.map nu ∧ ns.length = k ∧ Dens C ℓ ρ σ es ns
  | 0, [], [], _ => ⟨[], rfl, rfl, trivial⟩
  | k + 1, e :: es, h :: hs, H => by
    obtain ⟨ns, rfl, hl, hd⟩ := HsE.nums (k := k) H.2
    obtain ⟨n, rfl⟩ := (M.el_nat h).1 H.1.2
    exact ⟨n :: ns, rfl, congrArg Nat.succ hl, H.1, hd⟩
  | 0, _ :: _, hs, h => by cases hs <;> exact h.elim
  | _ + 1, [], hs, h => by cases hs <;> exact h.elim

namespace Data
variable {S : Data}

theorem h_fields {g : Nat → M.V} {m h : M.V} {j : Nat} : ∀ {fs : List Fld} {as ns rs : List Nat} {es : List Expr} {f : Expr}, H C ℓ ρ f σ (bodyV g h ns rs fs) (S.resV m j ns fs) →
    Dens C ℓ ρ σ es as → as.length = fs.length →
    H C ℓ ρ (Expr.mkApps f es) σ (KernelData.apps (KernelData.apps h ((ns ++ as).map nu)) ((rs ++ selfs fs as).map g)) (M.app m (nu (S.con j (ns ++ as))))
  | [], [], ns, rs, [], _, hf, _, _ => by simpa [selfs, bodyV, resV, Expr.mkApps] using hf
  | f₀ :: fs, a :: as, ns, rs, e :: es, f, hf, he, hl => by
    have := h_fields (h_fap (F := fun n : Nat => bodyV g h (ns ++ [n]) (nxt rs n f₀) fs) (B := fun n : Nat => S.resV m j (ns ++ [n]) fs) hf he.1) he.2 (Nat.succ.inj hl)
    rwa [nxt_selfs, List.append_assoc] at this

/-- **A rule of the recursor holds of its value.** -/
theorem rec_rule (I : IsData C S) {p : Nat × List Fld} {j : Nat} (hp : S.ctors[j]? = some p) {l : Level} {cus : List Level} {pre cargs : List Expr}
    (h1 : pre.length = S.n + 1) (h2 : cargs.length = p.2.length) {y T : M.V}
    (d : Den M C ℓ ρ (Expr.mkApps (.const S.iRec [l]) (pre ++ [Expr.mkApps (.const p.1 cus) cargs])) [] y T) :
    Den M C ℓ ρ (Expr.mkApps ((S.rhs j p.2).instLevels [1] [l]) (pre ++ cargs)) [] y T := by
  match pre, h1 with
  | em :: es, h1 =>
  have h1 : es.length = S.n := Nat.succ.inj h1
  obtain ⟨hj, e⟩ := fs_get hp
  have done : ∀ {f : Expr} {as : List Expr}, Proof C ℓ ρ f → Den M C ℓ ρ (Expr.mkApps f as) [] y T →
      Den M C ℓ ρ (Expr.mkApps ((S.rhs j p.2).instLevels [1] [l]) (em :: es ++ cargs)) [] y T := fun k d => by
    have e := spine_tr k _ _ _ d
    rw [den_pt d e, e]; exact den_esc _ _
  have o₀ : Only C ℓ ρ (.const S.iRec [l]) (S.recV I.ok (l.eval ℓ)).1 (S.recV I.ok (l.eval ℓ)).2 := by
    rintro y T (e | ⟨e, _⟩)
    · exact .inl e
    · rw [I.recr] at e; exact .inr ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
  rw [mkApps_append] at d
  rcases Only.app (a := em) o₀ with k | ⟨m, hm, o₁⟩
  · exact done k (by rw [← mkApps_append] at d; exact d)
  have ml : ∀ (cs : List (Nat × List Fld)) j, (S.minsV m j cs).length = cs.length := fun cs => by
    induction cs with
    | nil => intro _; rfl
    | cons _ _ ih => intro j; exact congrArg Nat.succ (ih (j + 1))
  rcases Only.apps (es := es) o₁ (by rw [ml]; exact h1) with k | ⟨hs, hh, o₂⟩
  · exact done k d
  rcases Only.app (a := Expr.mkApps (.const p.1 cus) cargs) o₂ with k | ⟨t, ht, o₃⟩
  · exact done (as := []) k d
  rcases o₃ _ _ d with e' | ⟨rfl, rfl⟩
  · rw [den_pt d e', e']; exact den_esc _ _
  -- the major premise is the constructor at some numbers
  obtain ⟨c1, c2, c3⟩ := I.ctor j p hp (cus.map (Level.eval ℓ))
  have oc : Only C ℓ ρ (.const p.1 cus) (C p.1 (cus.map (Level.eval ℓ))).1 (piN (List.replicate p.2.length M.nat) M.nat) := by
    rintro y T (e | ⟨e, _⟩)
    · exact .inl e
    · rw [← conT_eq, ← c1, e]; exact .inr ⟨rfl, rfl⟩
  rcases Only.apps (es := cargs) oc (by rw [List.length_replicate]; exact h2) with k | ⟨as, ha, o₄⟩
  · exact absurd (k _ _ ht.1) M.nat_ne_tr
  obtain ⟨ns, rfl, hl, hd⟩ := HsE.nums ha
  rcases o₄ _ _ ht.1 with e' | ⟨rfl, _⟩
  · exact absurd e' M.nat_ne_tr
  -- both sides
  have k := h_redN (acc := []) (F := fun hs => bodyV (S.R I.ok hs) (hs.getD j M.pt) [] [] p.2)
    (h_red (F := fun m => lamN (S.minsV m 0 S.ctors) [] fun hs => bodyV (S.R I.ok hs) (hs.getD j M.pt) [] [] p.2)
      (B := fun m => piN (S.minsV m 0 S.ctors) (S.resV m j [] p.2)) (h_inst (ℓ := ℓ) (ρ := ρ) [1] [l] (h_rhs I hp)) hm) hh
  have k := (h_fields k hd hl).1
  have hl' : ns.length = (S.fs j).length := by rw [hl, fs, e]
  rw [c3 ns hl]
  simp only [List.nil_append] at k ⊢
  have b1 : M.app (S.recV (M := M) I.ok (l.eval ℓ)).1 m = lamN (S.minsV m 0 S.ctors) [] fun hs => fn (S.R I.ok hs) := M.beta _ _ _ hm.2
  rw [b1, apps_lamN hh.els, List.nil_append, app_fn, rc, R_con hj hl', show S.fs j = p.2 from e, mkApps_append]
  exact k

end Data

/-! ## Lean's types -/

/-- `T` stands for the numbers, `enc t` for `t`. -/
class IsCode (M : SetModel.{w} N) (T : Type) [Rep M T] (enc : outParam (T → Nat)) : Prop where
  D_eq : D (M := M) T = M.nat
  c_eq : ∀ t : T, c (M := M) t = nu (enc t)
  surj : ∀ n, ∃ t, enc t = n

instance : IsCode M Nat fun n => n := ⟨rfl, fun _ => rfl, fun n => ⟨n, rfl⟩⟩

namespace Data
variable {S : Data} {T X : Type} [Rep M T] [Rep M X]

theorem con_nil {enc : T → Nat} [i : IsCode M T enc] {t : T} {j : Nat} {ns : List Nat} (h : enc t = S.con j ns) : S.Con (M := M) j ns 0 (c t, D T) :=
  ⟨i.D_eq, el t, fun as h0 => by
    obtain rfl := List.length_eq_zero_iff.1 h0
    rw [List.append_nil, ← h]; exact i.c_eq t⟩

theorem con_step {A B : Type} [Rep M A] [Rep M B] {enc : A → Nat} [i : IsCode M A enc] {f : A → B} {j k : Nat} {ns : List Nat}
    (h : ∀ a, S.Con (M := M) j (ns ++ [enc a]) k (c (f a), D B)) : S.Con (M := M) j ns (k + 1) (c f, D (A → B)) := by
  obtain ⟨a₀, _⟩ := i.surj 0
  refine ⟨?_, el f, fun as hl => ?_⟩
  · show M.pi (D A) (fun _ => D B) = M.pi M.nat fun _ => conT k
    rw [i.D_eq, show D (M := M) B = conT k from (h a₀).1]
  · match as, hl with
    | n :: as, hl =>
      obtain ⟨a, rfl⟩ := i.surj n
      show KernelData.apps (M.app (c f) (nu (enc a))) (as.map nu) = _
      rw [← i.c_eq a, app_c, (h a).2.2 as (Nat.succ.inj hl), List.append_assoc]; rfl

/-- The type of a minor premise when the motive is the one type `Y`. -/
def constV (Y : M.V) : Nat → List Fld → M.V
  | r, [] => ihs r
  | r, .self :: fs => M.pi M.nat fun _ => constV Y (r + 1) fs
  | r, .of _ :: fs => M.pi M.nat fun _ => constV Y r fs
where
  ihs : Nat → M.V
    | 0 => Y
    | r + 1 => M.pi Y fun _ => ihs r

theorem ihV_const {Y : M.V} : ∀ {rs : List Nat}, ihV (fn fun _ : Nat => Y) Y rs = constV.ihs Y rs.length
  | [] => rfl
  | r :: rs => by
    show M.pi (M.app (fn fun _ : Nat => Y) (nu r)) (fun _ => ihV _ Y rs) = M.pi Y fun _ => constV.ihs Y rs.length
    rw [app_fn, ihV_const (rs := rs)]

theorem minorV_const {Y : M.V} {j : Nat} : ∀ {fs : List Fld} {ns rs : List Nat}, S.minorV (fn fun _ : Nat => Y) j ns rs fs = constV Y rs.length fs
  | [], ns, rs => by
    show ihV _ (M.app (fn fun _ : Nat => Y) (nu _)) rs = constV.ihs Y rs.length
    rw [app_fn, ihV_const]
  | .self :: fs, ns, rs => by
    show (fam fun n : Nat => S.minorV _ j (ns ++ [n]) (rs ++ [n]) fs) = fam fun _ : Nat => constV Y (rs.length + 1) fs
    simp only [minorV_const (fs := fs), List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  | .of _ :: fs, ns, rs => by
    show (fam fun n : Nat => S.minorV _ j (ns ++ [n]) rs fs) = fam fun _ : Nat => constV Y rs.length fs
    simp only [minorV_const (fs := fs)]

/-- The minor premises then. -/
def constsV (Y : M.V) (cs : List (Nat × List Fld)) : List M.V := cs.map fun p => constV Y 0 p.2

theorem minsV_const {Y : M.V} : ∀ {cs : List (Nat × List Fld)} {j : Nat}, S.minsV (fn fun _ : Nat => Y) j cs = constsV Y cs
  | [], _ => rfl
  | p :: cs, j => by rw [minsV, minorV_const, minsV_const]; rfl

/-- **With a motive that is one type the recursor is Lean's**, `g` being what Lean's recursor makes of the same minor premises. -/
theorem v_rec {enc : T → Nat} [i : IsCode M T enc] (I : IsData C S) {R : Expr} {es : List Expr} {hs : List M.V} {g : T → X} (hR : ∀ p, IsT C ℓ ρ R (p :: σ) X)
    (hh : HsE C ℓ ρ σ es hs (constsV (D X) S.ctors)) (hg : ∀ t, S.R I.ok hs (enc t) = c (g t)) :
    V C ℓ ρ (Expr.mkApps (.const S.iRec [.succ .zero]) (L (nameE S.iT) R :: es)) σ g := by
  have hm : H C ℓ ρ (L (nameE S.iT) R) σ (fn fun _ : Nat => D X) (mot M 1) := h_fn (T := Nat) (h_ty (h_type I)) fun _ => hR _
  refine h_eq (h_rec I (l := .succ .zero) hm (by rw [minsV_const]; exact hh)) ?_ ?_
  · show M.lam M.nat _ = M.lam (D T) _
    rw [i.D_eq]
    refine M.lam_congr _ _ _ fun x hx => ?_
    obtain ⟨n, rfl⟩ := (M.el_nat x).1 hx
    obtain ⟨t, rfl⟩ := i.surj n
    show S.R I.ok hs (Rep.r (nu (enc t))) = c (g (Rep.r (nu (enc t))))
    rw [rc, ← i.c_eq t, rc, hg]
  · show M.pi M.nat _ = M.pi (D T) _
    rw [i.D_eq]
    exact M.pi_congr _ _ _ fun x _ => app_fn (fun _ : Nat => D X) _

end Data

/-- A number that is a term's is the number of the term it is read as. -/
theorem enc_dec {T : Type} {enc : T → Nat} {dec : Nat → T} (de : ∀ t, dec (enc t) = t) (surj : ∀ n, ∃ t, enc t = n) (n : Nat) : enc (dec n) = n := by
  obtain ⟨t, rfl⟩ := surj n
  rw [de]

namespace Data

def CtorsOk (C : Vals M) (S : Data) : Nat → List (Nat × List Fld) → Prop
  | _, [] => True
  | j, p :: cs => (∀ us, S.Con j [] p.2.length (C p.1 us)) ∧ CtorsOk C S (j + 1) cs

theorem CtorsOk.get {S : Data} {C : Vals M} : ∀ {cs : List (Nat × List Fld)} {j₀ j : Nat} {p : Nat × List Fld}, CtorsOk C S j₀ cs → cs[j]? = some p →
    ∀ us, S.Con (j₀ + j) [] p.2.length (C p.1 us)
  | _ :: _, _, 0, _, h, e => by obtain rfl := Option.some.inj e; exact h.1
  | _ :: cs, j₀, j + 1, p, h, e => by
    have := CtorsOk.get (cs := cs) (j₀ := j₀ + 1) (j := j) h.2 e
    rwa [show j₀ + 1 + j = j₀ + (j + 1) by omega] at this

/-- The names of the other types among the fields. -/
def others (S : Data) : List Nat := S.ctors.flatMap fun p => p.2.filterMap fun | .self => none | .of c => some c

end Data

/-- `IsData`, a constructor at a time. -/
theorem isData {C : Vals M} {S : Data} (ok : S.ok = true) (type : ∀ us, C S.iT us = (M.nat, M.U 1)) (fld : ∀ c ∈ S.others, C c [] = (M.nat, M.U 1))
    (ctor : S.CtorsOk C 0 S.ctors) (recr : ∀ ns, C S.iRec ns = S.recV ok (ns.getD 0 0)) : IsData C S :=
  ⟨ok, type, fun p hp f hf c e => fld c (List.mem_flatMap.2 ⟨p, hp, List.mem_filterMap.2 ⟨f, hf, by rw [e]⟩⟩),
    fun j p hp us => by have := ctor.get hp us; rwa [Nat.zero_add] at this, recr⟩

/-- An application of what stands for a function. -/
theorem app_of {A B : Type} [Rep M A] [Rep M B] {x y : M.V} {f : A → B} {a : A} (hx : x = c f) (hy : y = c a) : M.app x y = c (f a) := by
  rw [hx, hy, app_c]

/-- The recursor at a constructor, by its rule and what it is at the recursive fields. -/
macro "rec_case" : tactic => `(tactic| (
  refine (Data.R_con (by decide) rfl).trans ?_
  try dsimp only
  repeat first | assumption | refine app_of ?_ ?_ | rfl))

/-- Reading back the number of a constructor. -/
macro "code_case" : tactic => `(tactic| (
  refine (Data.fold_con _ _ (by decide) rfl).trans ?_
  conv => lhs; whnf
  try simp only [*]))

#assert_std_axioms Data.el_recV Data.ty_rec Data.rec_rule Data.v_rec Data.ind_ctors isData

end PanZk.ZkLean.KernelData

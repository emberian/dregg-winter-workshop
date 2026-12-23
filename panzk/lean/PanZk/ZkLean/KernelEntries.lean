-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelData

/-!
# PanZk.ZkLean.KernelEntries — a set model of an environment, a declaration at a time

`EntryOk C ci` says that the values `C` are right about the one declaration `ci`: its constant lies in what its type denotes, a definition has the
value of its body, and the rules of a recursor hold. `EnvModel.ofEntries` puts such facts about every declaration of a list together with what
projections need, which is about structures.
-/

namespace PanZk.ZkLean.KernelData

open PanZk.ZkLean
open PanZk.ZkLean.KernelModel hiding val entries constVal
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-- The rule `rule` of a recursor at any arguments. -/
def RuleOk (C : Vals M) (r : Nat) (lps : List Nat) (ri : RecInfo) (rule : RecRule) : Prop :=
  ∀ (us : List Level) (pre : List Expr) (cus : List Level) (cargs : List Expr) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (y T : M.V), us.length = lps.length →
    pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices → cargs.length = ri.nparams + rule.nfields →
    Den M C ℓ ρ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const rule.ctor cus) cargs])) [] y T →
    Den M C ℓ ρ (Expr.mkApps (rule.rhs.instLevels lps us) (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams)) [] y T

/-- What a declaration says beside its type. -/
def KindOk (C : Vals M) (n : Nat) (lps : List Nat) : ConstKind → Prop
  | .defn b => ∀ ns ℓ ρ, ns.length = lps.length → Den M C (ext lps ns ℓ) ρ b [] (C n ns).1 (C n ns).2
  | .recursor ri => ∀ rule ∈ ri.rules, RuleOk C n lps ri rule
  | _ => True

/-- The values `C` are right about a declaration. -/
def EntryOk (C : Vals M) (ci : ConstInfo) : Prop :=
  (∀ ns ℓ ρ, ns.length = ci.lparams.length → Ty M C (ext ci.lparams ns ℓ) ρ ci.type [] (C ci.name ns).2 ∧ M.El (C ci.name ns).1 (C ci.name ns).2) ∧
    KindOk C ci.name ci.lparams ci.kind

def AllOk (C : Vals M) : List ConstInfo → Prop
  | [] => True
  | ci :: cs => EntryOk C ci ∧ AllOk C cs

theorem AllOk.append {C : Vals M} : ∀ {as bs : List ConstInfo}, AllOk C as → AllOk C bs → AllOk C (as ++ bs)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, AllOk.append h.2 h'⟩

theorem AllOk.get {C : Vals M} : ∀ {cs : List ConstInfo} {ci : ConstInfo}, AllOk C cs → ci ∈ cs → EntryOk C ci
  | _ :: _, _, h, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact AllOk.get h.2 hm

/-! ## Closed terms -/

/-- No loose bound variable and no free one. -/
def shut (e : Expr) : Bool := e.bvarRange == 0 && !e.hasFVar

theorem sc_of : ∀ (e : Expr) (n : Nat), e.bvarRange ≤ n → e.hasFVar = false → Sc (fun _ => False) n e
  | .bvar i, n, h, _ => h
  | .fvar _, _, _, h => by simp [Expr.hasFVar] at h
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => trivial
  | .app f a, n, h, k => by
    simp only [Expr.bvarRange, Nat.max_le, Expr.hasFVar, Bool.or_eq_false_iff] at h k
    exact ⟨sc_of f n h.1 k.1, sc_of a n h.2 k.2⟩
  | .lam f a, n, h, k | .forallE f a, n, h, k => by
    simp only [Expr.bvarRange, Nat.max_le, Expr.hasFVar, Bool.or_eq_false_iff] at h k
    exact ⟨sc_of f n h.1 k.1, sc_of a (n + 1) (by omega) k.2⟩
  | .letE t a b, n, h, k => by
    simp only [Expr.bvarRange, Nat.max_le, Expr.hasFVar, Bool.or_eq_false_iff] at h k
    exact ⟨sc_of t n h.1.1 k.1.1, sc_of a n h.1.2 k.1.2, sc_of b (n + 1) (by omega) k.2⟩
  | .proj _ _ e, n, h, k => sc_of e n h k

theorem sc_shut {e : Expr} (h : shut e = true) : Sc (fun _ => False) 0 e := by
  simp only [shut, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact sc_of e 0 (by omega) h.2

/-- The expressions of a declaration beside its type. -/
def bodies : ConstKind → List Expr
  | .defn e | .thm e => [e]
  | .recursor r => r.rules.map RecRule.rhs
  | _ => []

def AllShut (cs : List ConstInfo) : Prop := ∀ ci ∈ cs, shut ci.type = true ∧ ∀ e ∈ bodies ci.kind, shut e = true

instance (cs : List ConstInfo) : Decidable (AllShut cs) := inferInstanceAs (Decidable (∀ ci ∈ cs, _ ∧ ∀ e ∈ _, _))

/-! ## Reading an environment -/

section Read
variable {env : Env}

theorem find_env {c : Nat} {ci : ConstInfo} (h : env.find? c = some ci) : ci ∈ env.consts ∧ ci.name = c :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem defn_env {c : Nat} {lps : List Nat} {b : Expr} (h : env.defnVal? c = some (lps, b)) : ∃ ty, (⟨c, lps, ty, .defn b⟩ : ConstInfo) ∈ env.consts := by
  unfold Env.defnVal? at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := find_env hf
    exact ⟨_, hm⟩
  · contradiction

theorem rec_env {r : Nat} {lps : List Nat} {ri : RecInfo} (h : env.recInfo? r = some (lps, ri)) :
    ∃ ty, (⟨r, lps, ty, .recursor ri⟩ : ConstInfo) ∈ env.consts := by
  unfold Env.recInfo? at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := find_env hf
    exact ⟨_, hm⟩
  · contradiction

/-- A type with one constructor and no recursion, which has projections. -/
def isStruct (ci : ConstInfo) : Bool := match ci.kind with
  | .induct i => decide (i.ctors.length = 1 ∧ i.nindices = 0 ∧ i.isRec = false)
  | _ => false

theorem struct_env {s k : Nat} {info : IndInfo} (h : env.structInfo? s = some (info, k)) : ∃ ci ∈ env.consts, ci.name = s ∧ isStruct ci = true := by
  unfold Env.structInfo? Env.indInfo? at h
  split at h
  · rename_i j hj
    split at hj
    · rename_i hf
      simp only [Option.some.injEq] at hj
      subst hj
      obtain ⟨hm, rfl⟩ := find_env hf
      refine ⟨_, hm, rfl, ?_⟩
      split at h
      · rename_i hk
        split at h
        · rename_i hi; simp [isStruct, hk, hi]
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Read

/-- **A set model of an environment**, from its declarations and what its projections say. -/
noncomputable def ofEntries {cs : List ConstInfo} (C : Vals M) (hs : AllShut cs) (h : AllOk C cs)
    (proj : ∀ s us params e i F ℓ ρ x S, projType ⟨cs, none⟩ s us params e i = some F → Ty M C ℓ ρ (Expr.mkApps (.const s us) params) [] S →
      Den M C ℓ ρ e [] x S → M.El x S → ∃ v T, Ty M C ℓ ρ F [] T ∧ M.El v T ∧ ∀ e', Den M C ℓ ρ e' [] x S → Den M C ℓ ρ (.proj s i e') [] v T)
    (projStruct : ∀ s info k i cus (cargs : List Expr) f ℓ ρ v T, Env.structInfo? ⟨cs, none⟩ s = some (info, k) → cargs[info.nparams + i]? = some f →
      Den M C ℓ ρ (.proj s i (Expr.mkApps (.const k cus) cargs)) [] v T → Den M C ℓ ρ f [] v T) : EnvModel M ⟨cs, none⟩ where
  C := C
  closed := fun _ _ hf => sc_shut (hs _ (find_env hf).1).1
  typed := fun c ci ns ℓ ρ hf hl => by
    obtain ⟨hm, rfl⟩ := find_env hf
    exact (h.get hm).1 ns ℓ ρ hl
  defn_closed := fun _ _ _ hf => by
    obtain ⟨_, hm⟩ := defn_env hf
    exact sc_shut ((hs _ hm).2 _ (by simp [bodies]))
  defn := fun c lps b ns ℓ ρ hf hl => by
    obtain ⟨_, hm⟩ := defn_env hf
    exact (h.get hm).2 ns ℓ ρ hl
  rule_closed := fun _ _ _ _ rule hf hk => by
    obtain ⟨_, hm⟩ := rec_env hf
    exact sc_shut ((hs _ hm).2 _ (List.mem_map.2 ⟨rule, List.mem_of_find?_eq_some hk, rfl⟩))
  rule := fun r us lps ri pre k cus cargs rule ℓ ρ y T hf hk hl hp hc d => by
    obtain ⟨_, hm⟩ := rec_env hf
    have e : rule.ctor = k := by simpa using List.find?_some hk
    subst e
    exact (h.get hm).2 rule (List.mem_of_find?_eq_some hk) us pre cus cargs ℓ ρ y T hl hp hc d
  proj := proj
  projStruct := projStruct
  lits := by intro nat z sc h; cases h

/-! ## Declarations of one kind -/

variable {C : Vals M}

/-- A constant that stands for an element of a Lean type. -/
theorem ok_lean {T : Type} [Rep M T] {i : Nat} {ty : Expr} {kd : ConstKind} (t : T) (h : C i [] = (c t, D T)) (ht : ∀ ℓ ρ, IsT C ℓ ρ ty [] T)
    (hk : KindOk C i [] kd := by exact trivial) : EntryOk C ⟨i, [], ty, kd⟩ := by
  refine ⟨fun ns ℓ ρ hl => ?_, hk⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  show Ty M C ℓ ρ ty [] (C i []).2 ∧ M.El (C i []).1 (C i []).2
  rw [h]
  exact ⟨h_ty (ht ℓ ρ), el t⟩

/-- A definition, whose body denotes the same. -/
theorem ok_defn {T : Type} [Rep M T] {i : Nat} {ty b : Expr} (t : T) (h : C i [] = (c t, D T)) (ht : ∀ ℓ ρ, IsT C ℓ ρ ty [] T)
    (hb : ∀ ℓ ρ, V C ℓ ρ b [] t) : EntryOk C ⟨i, [], ty, .defn b⟩ := ok_lean t h ht fun ns ℓ ρ hl => by
  obtain rfl := List.length_eq_zero_iff.1 hl
  show Den M C ℓ ρ b [] (C i []).1 (C i []).2
  rw [h]; exact (hb ℓ ρ).1

/-- A plain inductive type. -/
theorem ok_type {S : Data} (I : IsData C S) {info : IndInfo} : EntryOk C ⟨S.iT, [], .sort (.succ .zero), .induct info⟩ :=
  ⟨fun ns ℓ ρ _ => by
    show Ty M C _ ρ _ [] (C S.iT ns).2 ∧ M.El (C S.iT ns).1 (C S.iT ns).2
    rw [I.type]; exact ⟨t_sort _, M.nat_U⟩, trivial⟩

/-- Its recursor. -/
theorem ok_rec {S : Data} (I : IsData C S) : EntryOk C ⟨S.iRec, [1], S.recTy, .recursor S.info⟩ := by
  refine ⟨fun ns ℓ ρ hl => ?_, ?_⟩
  · match ns, hl with
    | [n], _ =>
      show Ty M C (ext [1] [n] ℓ) ρ S.recTy [] (C S.iRec [n]).2 ∧ M.El (C S.iRec [n]).1 (C S.iRec [n]).2
      rw [I.recr]
      exact ⟨Data.ty_rec I, Data.el_recV I.ok n⟩
  · intro rule hr us pre cus cargs ℓ ρ y T hl hp hc d
    obtain ⟨j, p, hj, rfl⟩ := S.of_rulesFrom hr
    match us, hl with
    | [l], _ =>
      have hp : pre.length = S.n + 1 := by simpa [Data.info, Nat.add_comm] using hp
      have hc : cargs.length = p.2.length := by simpa [Data.info] using hc
      have k := Data.rec_rule I hj hp hc d
      show Den M C ℓ ρ (Expr.mkApps _ (pre.take (0 + 1 + S.n) ++ cargs.drop 0)) [] y T
      rw [List.take_of_length_le (by omega), List.drop_zero, Nat.zero_add]
      exact k

#assert_std_axioms ofEntries ok_defn ok_type ok_rec

end PanZk.ZkLean.KernelData

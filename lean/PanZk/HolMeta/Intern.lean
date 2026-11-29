import Std.Data.HashMap.Lemmas
import PanZk.OpenTheory.Check

open PanZk.OpenTheory

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

private theorem eqOfAnd₂ {α β : Type} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]
    {a a' : α} {b b' : β} (h : (a == a' && b == b') = true) : a = a' ∧ b = b' := by
  obtain ⟨ha, hb⟩ := splitAnd h
  exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩

private theorem eqOfAnd₃ {α β γ : Type} [BEq α] [BEq β] [BEq γ]
    [LawfulBEq α] [LawfulBEq β] [LawfulBEq γ]
    {a a' : α} {b b' : β} {c c' : γ}
    (h : (a == a' && (b == b' && c == c')) = true) : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨ha, hbc⟩ := splitAnd h
  obtain ⟨hb, hc⟩ := splitAnd hbc
  exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb, beq_iff_eq.mp hc⟩

theorem otName_beq (a b : OTName) : (a == b) = (a.comps == b.comps) :=
  rfl

instance : LawfulBEq OTName where
  rfl {a} := by
    rw [otName_beq]
    exact BEq.rfl
  eq_of_beq {a b} h := by
    have hc : a.comps = b.comps := by
      rw [otName_beq] at h
      exact beq_iff_eq.mp h
    cases a
    cases b
    cases hc
    rfl

instance : LawfulBEq TyProvKey where
  rfl {a} := by
    cases a
    · rfl
    · rename_i pred vars
      show instBEqTyProvKey.beq (TyProvKey.def pred vars) (TyProvKey.def pred vars) = true
      simp only [instBEqTyProvKey.beq]
      rw [BEq.rfl, BEq.rfl]
      rfl
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · obtain ⟨hp, hv⟩ := eqOfAnd₂ h
      simp [hp, hv]

instance : LawfulBEq CProvKey where
  rfl {a} := by
    cases a
    · rfl
    · rename_i rhs
      show instBEqCProvKey.beq (CProvKey.def rhs) (CProvKey.def rhs) = true
      simp only [instBEqCProvKey.beq]
      exact BEq.rfl
    · rename_i name prov
      show instBEqCProvKey.beq (CProvKey.abs name prov) (CProvKey.abs name prov) = true
      simp only [instBEqCProvKey.beq]
      rw [BEq.rfl, BEq.rfl]
      rfl
    · rename_i name prov
      show instBEqCProvKey.beq (CProvKey.rep name prov) (CProvKey.rep name prov) = true
      simp only [instBEqCProvKey.beq]
      rw [BEq.rfl, BEq.rfl]
      rfl
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · exact congrArg CProvKey.def (beq_iff_eq.mp h)
    · cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hn, hp⟩ := eqOfAnd₂ h
      simp [hn, hp]
    · cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hn, hp⟩ := eqOfAnd₂ h
      simp [hn, hp]

instance : LawfulBEq TyKey where
  rfl {a} := by
    cases a with
    | var n =>
      show instBEqTyKey.beq (TyKey.var n) (TyKey.var n) = true
      simp only [instBEqTyKey.beq]
      exact BEq.rfl
    | op name prov args =>
      show instBEqTyKey.beq (TyKey.op name prov args) (TyKey.op name prov args) = true
      simp only [instBEqTyKey.beq]
      rw [BEq.rfl, BEq.rfl, BEq.rfl]
      rfl
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · exact congrArg TyKey.var (beq_iff_eq.mp h)
    · cases h
    · cases h
    · obtain ⟨hn, hp, ha⟩ := eqOfAnd₃ h
      simp [hn, hp, ha]

instance : LawfulBEq TmKey where
  rfl {a} := by
    cases a with
    | const name prov ty =>
      show instBEqTmKey.beq (TmKey.const name prov ty) (TmKey.const name prov ty) = true
      simp only [instBEqTmKey.beq]
      rw [BEq.rfl, BEq.rfl, BEq.rfl]
      rfl
    | fvar name ty =>
      show instBEqTmKey.beq (TmKey.fvar name ty) (TmKey.fvar name ty) = true
      simp only [instBEqTmKey.beq]
      rw [BEq.rfl, BEq.rfl]
      rfl
    | bvar i ty =>
      show instBEqTmKey.beq (TmKey.bvar i ty) (TmKey.bvar i ty) = true
      simp only [instBEqTmKey.beq]
      rw [BEq.rfl, BEq.rfl]
      rfl
    | app f a ty =>
      show instBEqTmKey.beq (TmKey.app f a ty) (TmKey.app f a ty) = true
      simp only [instBEqTmKey.beq]
      rw [BEq.rfl, BEq.rfl, BEq.rfl]
      rfl
    | abs bty body ty =>
      show instBEqTmKey.beq (TmKey.abs bty body ty) (TmKey.abs bty body ty) = true
      simp only [instBEqTmKey.beq]
      rw [BEq.rfl, BEq.rfl, BEq.rfl]
      rfl
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · obtain ⟨hn, hp, ht⟩ := eqOfAnd₃ h; simp [hn, hp, ht]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hn, ht⟩ := eqOfAnd₂ h; simp [hn, ht]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hi, ht⟩ := eqOfAnd₂ h; simp [hi, ht]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hf, ha, ht⟩ := eqOfAnd₃ h; simp [hf, ha, ht]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨hb, hbody, ht⟩ := eqOfAnd₃ h; simp [hb, hbody, ht]

instance : LawfulBEq InstKey where
  rfl {a} := by
    cases a
    show instBEqInstKey.beq _ _ = true
    simp [instBEqInstKey.beq]
  eq_of_beq {a b} h := by
    cases a
    cases b
    have h' : instBEqInstKey.beq _ _ = true := h
    simp only [instBEqInstKey.beq, Bool.and_eq_true, beq_iff_eq] at h'
    simp [h'.1, h'.2]

instance : LawfulBEq TmVarKey where
  rfl {a} := by
    cases a
    show instBEqTmVarKey.beq _ _ = true
    simp [instBEqTmVarKey.beq]
  eq_of_beq {a b} h := by
    cases a
    cases b
    have h' : instBEqTmVarKey.beq _ _ = true := h
    simp only [instBEqTmVarKey.beq, Bool.and_eq_true, beq_iff_eq] at h'
    simp [h'.1, h'.2]

instance : LawfulBEq CloseKey where
  rfl {a} := by
    cases a
    show instBEqCloseKey.beq _ _ = true
    simp [instBEqCloseKey.beq]
  eq_of_beq {a b} h := by
    cases a
    cases b
    have h' : instBEqCloseKey.beq _ _ = true := h
    simp only [instBEqCloseKey.beq, Bool.and_eq_true, beq_iff_eq] at h'
    simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-!
Identity of interned terms.

The checker treats equal ids as alpha-equality. That reading is sound only
when a store never holds two different terms with one id. `internTm` and
`internTy` are the only constructors, and each fresh id is `tmCount`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

def tmImage (s : Store) (t : Term) : Prop :=
  ∃ key, s.tms.get? key = some t

def tyImage (s : Store) (t : HolType) : Prop :=
  ∃ key, s.tys.get? key = some t

structure InternInv (s : Store) : Prop where
  tmLt : ∀ t, tmImage s t → t.id < s.tmCount
  tmKeyOk : ∀ key t, s.tms.get? key = some t → tmKey t.kind = key
  tmUniq : ∀ t₁ t₂, tmImage s t₁ → tmImage s t₂ → t₁.id = t₂.id → t₁ = t₂
  tyLt : ∀ t, tyImage s t → t.id < s.tyCount
  tyKeyOk : ∀ key t, s.tys.get? key = some t → tyKey t.kind = key
  tyUniq : ∀ t₁ t₂, tyImage s t₁ → tyImage s t₂ → t₁.id = t₂.id → t₁ = t₂

theorem empty_internInv (opt : CheckOptions) : InternInv (Store.empty opt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ⟨_, hk⟩
    simp [Store.empty] at hk
  · intro _ _ hk
    simp [Store.empty] at hk
  · intro _ _ ⟨_, hk⟩ _ _
    simp [Store.empty] at hk
  · intro t ⟨_, hk⟩
    simp [Store.empty] at hk
  · intro _ _ hk
    simp [Store.empty] at hk
  · intro _ _ ⟨_, hk⟩ _ _
    simp [Store.empty] at hk

def insertTm (s : Store) (kind : TKind) : Store where
  tyCount := s.tyCount
  tys := s.tys
  tmCount := s.tmCount + 1
  tms := s.tms.insert (tmKey kind) (Term.mk s.tmCount kind)
  tyCache := s.tyCache
  tmCache := s.tmCache
  closeCache := s.closeCache
  instCache := s.instCache
  stack := s.stack
  dict := s.dict
  exports := s.exports
  version := s.version
  commands := s.commands
  options := s.options

def insertTy (s : Store) (kind : TyKind) : Store where
  tyCount := s.tyCount + 1
  tys := s.tys.insert (tyKey kind) (HolType.mk s.tyCount kind)
  tmCount := s.tmCount
  tms := s.tms
  tyCache := s.tyCache
  tmCache := s.tmCache
  closeCache := s.closeCache
  instCache := s.instCache
  stack := s.stack
  dict := s.dict
  exports := s.exports
  version := s.version
  commands := s.commands
  options := s.options

theorem internTm_step (kind : TKind) (s : Store) :
    internTm kind s =
      match s.tms.get? (tmKey kind) with
      | some found => .ok found s
      | none => .ok (Term.mk s.tmCount kind) (insertTm s kind) :=
  rfl

theorem internTy_step (kind : TyKind) (s : Store) :
    internTy kind s =
      match s.tys.get? (tyKey kind) with
      | some found => .ok found s
      | none => .ok (HolType.mk s.tyCount kind) (insertTy s kind) :=
  rfl

/-- Inserting a fresh term id keeps the intern invariant. The new id is the
old counter, which is strictly above every id already in the map. -/
theorem insertTm_inv (s : Store) (inv : InternInv s) (kind : TKind) :
    InternInv (insertTm s kind) := by
  unfold insertTm
  refine ⟨?_, ?_, ?_, inv.tyLt, inv.tyKeyOk, inv.tyUniq⟩
  · intro t ⟨k, hk⟩
    rw [Std.HashMap.get?_insert] at hk
    cases hbeq : tmKey kind == k
    · simp [hbeq] at hk
      exact Nat.lt_succ_of_lt (inv.tmLt t ⟨k, hk⟩)
    · simp [hbeq] at hk
      cases hk
      exact Nat.lt_succ_self s.tmCount
  · intro k t hk
    rw [Std.HashMap.get?_insert] at hk
    cases hbeq : tmKey kind == k
    · simp [hbeq] at hk
      exact inv.tmKeyOk k t hk
    · simp [hbeq] at hk
      cases hk
      simp only [Term.kind]
      exact eq_of_beq hbeq
  · intro t₁ t₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hid
    rw [Std.HashMap.get?_insert] at hk₁
    rw [Std.HashMap.get?_insert] at hk₂
    cases h₁ : tmKey kind == k₁
    · cases h₂ : tmKey kind == k₂
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        exact inv.tmUniq t₁ t₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hid
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        cases hk₂
        have hlt := inv.tmLt t₁ ⟨k₁, hk₁⟩
        simp [Term.id] at hid
        exact absurd hid (Nat.ne_of_lt hlt)
    · cases h₂ : tmKey kind == k₂
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        cases hk₁
        have hlt := inv.tmLt t₂ ⟨k₂, hk₂⟩
        simp [Term.id] at hid
        exact absurd hid.symm (Nat.ne_of_lt hlt)
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        cases hk₁
        cases hk₂
        rfl

theorem insertTy_inv (s : Store) (inv : InternInv s) (kind : TyKind) :
    InternInv (insertTy s kind) := by
  unfold insertTy
  refine ⟨inv.tmLt, inv.tmKeyOk, inv.tmUniq, ?_, ?_, ?_⟩
  · intro t ⟨k, hk⟩
    rw [Std.HashMap.get?_insert] at hk
    cases hbeq : tyKey kind == k
    · simp [hbeq] at hk
      exact Nat.lt_succ_of_lt (inv.tyLt t ⟨k, hk⟩)
    · simp [hbeq] at hk
      cases hk
      exact Nat.lt_succ_self s.tyCount
  · intro k t hk
    rw [Std.HashMap.get?_insert] at hk
    cases hbeq : tyKey kind == k
    · simp [hbeq] at hk
      exact inv.tyKeyOk k t hk
    · simp [hbeq] at hk
      cases hk
      simp only [HolType.kind]
      exact eq_of_beq hbeq
  · intro t₁ t₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hid
    rw [Std.HashMap.get?_insert] at hk₁
    rw [Std.HashMap.get?_insert] at hk₂
    cases h₁ : tyKey kind == k₁
    · cases h₂ : tyKey kind == k₂
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        exact inv.tyUniq t₁ t₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hid
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        cases hk₂
        have hlt := inv.tyLt t₁ ⟨k₁, hk₁⟩
        simp [HolType.id] at hid
        exact absurd hid (Nat.ne_of_lt hlt)
    · cases h₂ : tyKey kind == k₂
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        cases hk₁
        have hlt := inv.tyLt t₂ ⟨k₂, hk₂⟩
        simp [HolType.id] at hid
        exact absurd hid.symm (Nat.ne_of_lt hlt)
      · simp [h₁] at hk₁
        simp [h₂] at hk₂
        cases hk₁
        cases hk₂
        rfl

theorem internTm_preserves (kind : TKind) (s : Store) (inv : InternInv s) :
    ∃ tm s', internTm kind s = .ok tm s' ∧ InternInv s' ∧ tmImage s' tm ∧
      tmKey tm.kind = tmKey kind := by
  cases hg : s.tms.get? (tmKey kind) with
  | some found =>
    refine ⟨found, s, ?_, inv, ⟨tmKey kind, hg⟩, inv.tmKeyOk _ _ hg⟩
    rw [internTm_step, hg]
  | none =>
    refine ⟨Term.mk s.tmCount kind, insertTm s kind, ?_, insertTm_inv s inv kind, ?_, rfl⟩
    · rw [internTm_step, hg]
    · refine ⟨tmKey kind, ?_⟩
      unfold insertTm
      simp

theorem internTy_preserves (kind : TyKind) (s : Store) (inv : InternInv s) :
    ∃ ty s', internTy kind s = .ok ty s' ∧ InternInv s' ∧ tyImage s' ty ∧
      tyKey ty.kind = tyKey kind := by
  cases hg : s.tys.get? (tyKey kind) with
  | some found =>
    refine ⟨found, s, ?_, inv, ⟨tyKey kind, hg⟩, inv.tyKeyOk _ _ hg⟩
    rw [internTy_step, hg]
  | none =>
    refine ⟨HolType.mk s.tyCount kind, insertTy s kind, ?_, insertTy_inv s inv kind, ?_, rfl⟩
    · rw [internTy_step, hg]
    · refine ⟨tyKey kind, ?_⟩
      unfold insertTy
      simp

end PanZk.HolMeta

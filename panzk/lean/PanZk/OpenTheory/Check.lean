import Dsig.Tactics.StdAxioms
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
OpenTheory article checker (versions 5 and 6).

The stack is a list whose head is the top. A command that pops two objects
pops the top first, and that top is the object the article pushed second.
Terms are hash-consed de Bruijn terms: the binder name is not part of the
key, so alpha-equal terms are the same id. `defineTypeOp` puts the kernel's
names `a` and `r` back when it builds the abstraction and representation
theorems. Type substitution does not walk into a type operator's defining
predicate.
-/

namespace PanZk.OpenTheory

open Std

structure OTName where
  comps : List String
  deriving DecidableEq, Repr, BEq, Hashable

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

def OTName.pp (n : OTName) : String :=
  match n.comps with
  | [] => "<global>"
  | ss => joinDot ss
where
  joinDot : List String → String
    | [] => ""
    | [s] => s
    | s :: ss => s ++ "." ++ joinDot ss

inductive TyProvKey where
  | undef
  | def (pred : Nat) (vars : List String)
  deriving BEq, Hashable, Repr

inductive TyKey where
  | var (n : String)
  | op (name : OTName) (prov : TyProvKey) (args : List Nat)
  deriving BEq, Hashable, Repr

inductive CProvKey where
  | undef
  | def (rhs : Nat)
  | abs (name : OTName) (prov : TyProvKey)
  | rep (name : OTName) (prov : TyProvKey)
  deriving BEq, Hashable, Repr

inductive TmKey where
  | const (name : OTName) (prov : CProvKey) (ty : Nat)
  | fvar (name : OTName) (ty : Nat)
  | bvar (i : Nat) (ty : Nat)
  | app (f a : Nat) (ty : Nat)
  | abs (bty : Nat) (body : Nat) (ty : Nat)
  deriving BEq, Hashable, Repr

/-- A subterm and the number of binders above it: the key of the memo tables of one closing or one
instantiation. -/
structure InstKey where
  k : Nat
  tm : Nat
  deriving BEq, Hashable, Repr

structure TmVarKey where
  name : OTName
  ty : Nat
  deriving BEq, Hashable, Repr

mutual
  inductive TyProv where
    | undef
    | def (pred : Term) (vars : List String)

  inductive HolType where
    | mk (id : Nat) (kind : TyKind)

  inductive TyKind where
    | var (n : String)
    | op (name : OTName) (prov : TyProv) (args : List HolType)

  inductive CProv where
    | undef
    | def (rhs : Term)
    | abs (name : OTName) (prov : TyProv)
    | rep (name : OTName) (prov : TyProv)

  inductive Term where
    | mk (id : Nat) (kind : TKind)

  inductive TKind where
    | const (name : OTName) (prov : CProv) (ty : HolType)
    | fvar (name : OTName) (ty : HolType)
    | bvar (i : Nat) (ty : HolType)
    | app (f a : Term) (ty : HolType)
    | abs (bty : HolType) (body : Term) (ty : HolType)
end

/-! ## Structural equality

The deriving handler does not take this nested mutual block, so equality is a Boolean function
with its correctness lemmas, and `DecidableEq HolType` is built from `tyBeq_iff`. -/

mutual
def tyBeq : HolType → HolType → Bool
  | .mk i k, .mk i' k' => i == i' && tyKindBeq k k'
def tyKindBeq : TyKind → TyKind → Bool
  | .var n, .var n' => n == n'
  | .op n p as, .op n' p' as' => n == n' && tyProvBeq p p' && tyListBeq as as'
  | _, _ => false
def tyProvBeq : TyProv → TyProv → Bool
  | .undef, .undef => true
  | .def pr vs, .def pr' vs' => tmBeq pr pr' && vs == vs'
  | _, _ => false
def tyListBeq : List HolType → List HolType → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => tyBeq t t' && tyListBeq ts ts'
  | _, _ => false
def cProvBeq : CProv → CProv → Bool
  | .undef, .undef => true
  | .def r, .def r' => tmBeq r r'
  | .abs n p, .abs n' p' => n == n' && tyProvBeq p p'
  | .rep n p, .rep n' p' => n == n' && tyProvBeq p p'
  | _, _ => false
def tmBeq : Term → Term → Bool
  | .mk i k, .mk i' k' => i == i' && kindBeq k k'
def kindBeq : TKind → TKind → Bool
  | .const n p ty, .const n' p' ty' => n == n' && cProvBeq p p' && tyBeq ty ty'
  | .fvar n ty, .fvar n' ty' => n == n' && tyBeq ty ty'
  | .bvar i ty, .bvar i' ty' => i == i' && tyBeq ty ty'
  | .app f a ty, .app f' a' ty' => tmBeq f f' && tmBeq a a' && tyBeq ty ty'
  | .abs b x ty, .abs b' x' ty' => tyBeq b b' && tmBeq x x' && tyBeq ty ty'
  | _, _ => false
end

mutual
theorem tyBeq_eq : (a b : HolType) → tyBeq a b = true → a = b
  | .mk i k, .mk i' k', h => by
    simp only [tyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyKindBeq_eq k k' h.2]
theorem tyKindBeq_eq : (a b : TyKind) → tyKindBeq a b = true → a = b
  | .var n, .var n', h => by
    simp only [tyKindBeq, beq_iff_eq] at h
    rw [h]
  | .op n p as, .op n' p' as', h => by
    simp only [tyKindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyProvBeq_eq p p' h.1.2, tyListBeq_eq as as' h.2]
  | .var _, .op _ _ _, h => by simp [tyKindBeq] at h
  | .op _ _ _, .var _, h => by simp [tyKindBeq] at h
theorem tyProvBeq_eq : (a b : TyProv) → tyProvBeq a b = true → a = b
  | .undef, .undef, _ => rfl
  | .def pr vs, .def pr' vs', h => by
    simp only [tyProvBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [tmBeq_eq pr pr' h.1, h.2]
  | .undef, .def _ _, h => by simp [tyProvBeq] at h
  | .def _ _, .undef, h => by simp [tyProvBeq] at h
theorem tyListBeq_eq : (a b : List HolType) → tyListBeq a b = true → a = b
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by
    simp only [tyListBeq, Bool.and_eq_true] at h
    rw [tyBeq_eq t t' h.1, tyListBeq_eq ts ts' h.2]
  | [], _ :: _, h => by simp [tyListBeq] at h
  | _ :: _, [], h => by simp [tyListBeq] at h
theorem cProvBeq_eq : (a b : CProv) → cProvBeq a b = true → a = b
  | .undef, .undef, _ => rfl
  | .def r, .def r', h => by
    simp only [cProvBeq] at h
    rw [tmBeq_eq r r' h]
  | .abs n p, .abs n' p', h => by
    simp only [cProvBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyProvBeq_eq p p' h.2]
  | .rep n p, .rep n' p', h => by
    simp only [cProvBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyProvBeq_eq p p' h.2]
  | .undef, .def _, h | .undef, .abs _ _, h | .undef, .rep _ _, h
  | .def _, .undef, h | .def _, .abs _ _, h | .def _, .rep _ _, h
  | .abs _ _, .undef, h | .abs _ _, .def _, h | .abs _ _, .rep _ _, h
  | .rep _ _, .undef, h | .rep _ _, .def _, h | .rep _ _, .abs _ _, h => by
    simp [cProvBeq] at h
theorem tmBeq_eq : (a b : Term) → tmBeq a b = true → a = b
  | .mk i k, .mk i' k', h => by
    simp only [tmBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, kindBeq_eq k k' h.2]
theorem kindBeq_eq : (a b : TKind) → kindBeq a b = true → a = b
  | .const n p ty, .const n' p' ty', h => by
    simp only [kindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, cProvBeq_eq p p' h.1.2, tyBeq_eq ty ty' h.2]
  | .fvar n ty, .fvar n' ty', h => by
    simp only [kindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyBeq_eq ty ty' h.2]
  | .bvar i ty, .bvar i' ty', h => by
    simp only [kindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyBeq_eq ty ty' h.2]
  | .app f a ty, .app f' a' ty', h => by
    simp only [kindBeq, Bool.and_eq_true] at h
    rw [tmBeq_eq f f' h.1.1, tmBeq_eq a a' h.1.2, tyBeq_eq ty ty' h.2]
  | .abs b x ty, .abs b' x' ty', h => by
    simp only [kindBeq, Bool.and_eq_true] at h
    rw [tyBeq_eq b b' h.1.1, tmBeq_eq x x' h.1.2, tyBeq_eq ty ty' h.2]
  | .const .., .fvar .., h | .const .., .bvar .., h | .const .., .app .., h
  | .const .., .abs .., h | .fvar .., .const .., h | .fvar .., .bvar .., h
  | .fvar .., .app .., h | .fvar .., .abs .., h | .bvar .., .const .., h
  | .bvar .., .fvar .., h | .bvar .., .app .., h | .bvar .., .abs .., h
  | .app .., .const .., h | .app .., .fvar .., h | .app .., .bvar .., h
  | .app .., .abs .., h | .abs .., .const .., h | .abs .., .fvar .., h
  | .abs .., .bvar .., h | .abs .., .app .., h => by simp [kindBeq] at h
end

mutual
theorem tyBeq_refl : (a : HolType) → tyBeq a a = true
  | .mk i k => by simp only [tyBeq, beq_self_eq_true, tyKindBeq_refl k, Bool.and_self]
theorem tyKindBeq_refl : (a : TyKind) → tyKindBeq a a = true
  | .var n => by simp only [tyKindBeq, beq_self_eq_true]
  | .op n p as => by
    simp only [tyKindBeq, beq_self_eq_true, tyProvBeq_refl p, tyListBeq_refl as, Bool.and_self]
theorem tyProvBeq_refl : (a : TyProv) → tyProvBeq a a = true
  | .undef => by simp only [tyProvBeq]
  | .def pr vs => by simp only [tyProvBeq, tmBeq_refl pr, beq_self_eq_true, Bool.and_self]
theorem tyListBeq_refl : (a : List HolType) → tyListBeq a a = true
  | [] => by simp only [tyListBeq]
  | t :: ts => by simp only [tyListBeq, tyBeq_refl t, tyListBeq_refl ts, Bool.and_self]
theorem cProvBeq_refl : (a : CProv) → cProvBeq a a = true
  | .undef => by simp only [cProvBeq]
  | .def r => by simp only [cProvBeq, tmBeq_refl r]
  | .abs n p => by simp only [cProvBeq, beq_self_eq_true, tyProvBeq_refl p, Bool.and_self]
  | .rep n p => by simp only [cProvBeq, beq_self_eq_true, tyProvBeq_refl p, Bool.and_self]
theorem tmBeq_refl : (a : Term) → tmBeq a a = true
  | .mk i k => by simp only [tmBeq, beq_self_eq_true, kindBeq_refl k, Bool.and_self]
theorem kindBeq_refl : (a : TKind) → kindBeq a a = true
  | .const n p ty => by
    simp only [kindBeq, beq_self_eq_true, cProvBeq_refl p, tyBeq_refl ty, Bool.and_self]
  | .fvar n ty => by simp only [kindBeq, beq_self_eq_true, tyBeq_refl ty, Bool.and_self]
  | .bvar i ty => by simp only [kindBeq, beq_self_eq_true, tyBeq_refl ty, Bool.and_self]
  | .app f a ty => by simp only [kindBeq, tmBeq_refl f, tmBeq_refl a, tyBeq_refl ty, Bool.and_self]
  | .abs b x ty => by simp only [kindBeq, tyBeq_refl b, tmBeq_refl x, tyBeq_refl ty, Bool.and_self]
end

theorem tmBeq_iff {a b : Term} : tmBeq a b = true ↔ a = b :=
  ⟨tmBeq_eq a b, fun h => h ▸ tmBeq_refl a⟩

theorem tyBeq_iff {a b : HolType} : tyBeq a b = true ↔ a = b :=
  ⟨tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩

instance : DecidableEq HolType := fun _ _ => decidable_of_iff _ tyBeq_iff

def HolType.id : HolType → Nat
  | .mk i _ => i

def HolType.kind : HolType → TyKind
  | .mk _ k => k

def Term.id : Term → Nat
  | .mk i _ => i

def Term.kind : Term → TKind
  | .mk _ k => k

def Term.typeOf : Term → HolType
  | .mk _ (.const _ _ ty) => ty
  | .mk _ (.fvar _ ty) => ty
  | .mk _ (.bvar _ ty) => ty
  | .mk _ (.app _ _ ty) => ty
  | .mk _ (.abs _ _ ty) => ty

def tyProvKey : TyProv → TyProvKey
  | .undef => .undef
  | .def pred vars => .def pred.id vars

def tyKey : TyKind → TyKey
  | .var n => .var n
  | .op name prov args => .op name (tyProvKey prov) (args.map (·.id))

def cProvKey : CProv → CProvKey
  | .undef => .undef
  | .def rhs => .def rhs.id
  | .abs name prov => .abs name (tyProvKey prov)
  | .rep name prov => .rep name (tyProvKey prov)

def tmKey : TKind → TmKey
  | .const name prov ty => .const name (cProvKey prov) ty.id
  | .fvar name ty => .fvar name ty.id
  | .bvar i ty => .bvar i ty.id
  | .app f a ty => .app f.id a.id ty.id
  | .abs bty body ty => .abs bty.id body.id ty.id

def boolName : OTName := ⟨["bool"]⟩
def arrowName : OTName := ⟨["->"]⟩
def eqName : OTName := ⟨["="]⟩
def aName : OTName := ⟨["a"]⟩
def rName : OTName := ⟨["r"]⟩

structure Ax where
  hyps : List Term
  concl : Term

inductive DefTag where
  | cdef (name : OTName) (rhs : Term)
  /-- A type definition, with the existence theorem it was made from: the
  witness, and the axioms and definitions that theorem recorded. -/
  | tdef (name abs rep : OTName) (vars : List String) (pred : Term) (wit : Term)
      (waxs : List Ax) (wdefs : List DefTag)

structure Thm where
  hyps : List Term
  concl : Term
  axioms : List Ax
  defs : List DefTag

inductive Obj where
  | num (n : Int)
  | name (n : OTName)
  | ty (t : HolType)
  | tyop (name : OTName) (prov : TyProv)
  | const (name : OTName) (prov : CProv)
  | var (name : OTName) (ty : HolType)
  | tm (t : Term)
  | thm (th : Thm)
  | nil
  | cons (hd tl : Obj)

def Obj.tag : Obj → String
  | .num _ => "num"
  | .name _ => "name"
  | .ty _ => "ty"
  | .tyop _ _ => "tyop"
  | .const _ _ => "const"
  | .var _ _ => "var"
  | .tm _ => "tm"
  | .thm _ => "thm"
  | .nil => "nil"
  | .cons _ _ => "cons"

structure CheckOptions where
  /-- Skip the alpha side-condition of `eqMp`. Used only to show that the real
  side-condition is what rejects a bad article. -/
  weakEqMp : Bool := false
  /-- Skip the free-variable side-condition of `absThm`. Used only to show
  that the real side-condition is what rejects a bad article. -/
  weakAbs : Bool := false
  /-- Accept any application of a constant named `=` as an equation. Used
  only to show that the type check in `destEq` is what rejects a bad article. -/
  weakEq : Bool := false
  /-- Accept a constant term at any type. Used only to show that the instance
  check in `constTerm` is what rejects a bad article. -/
  weakConstTerm : Bool := false

inductive Token where
  | num (n : Int)
  | name (n : OTName)
  | cmd (c : String)

structure Store where
  tyCount : Nat
  tys : HashMap TyKey HolType
  tmCount : Nat
  tms : HashMap TmKey Term
  tyCache : HashMap Nat HolType
  tmCache : HashMap Nat Term
  closeCache : HashMap InstKey Term
  instCache : HashMap InstKey Term
  stack : List Obj
  dict : HashMap Nat Obj
  exports : List Thm
  version : Nat
  commands : Nat
  options : CheckOptions

structure Report where
  version : Nat
  commands : Nat
  stackSize : Nat
  termCount : Nat
  typeCount : Nat
  exports : List Thm

abbrev M := EStateM String Store

def Store.empty (opt : CheckOptions) : Store where
  tyCount := 0
  tys := {}
  tmCount := 0
  tms := {}
  tyCache := {}
  tmCache := {}
  closeCache := {}
  instCache := {}
  stack := []
  dict := {}
  exports := []
  version := 5
  commands := 0
  options := opt

def push (o : Obj) : M Unit :=
  modify fun s => { s with stack := o :: s.stack }

def pop : M Obj := do
  match (← get).stack with
  | o :: rest =>
    modify fun s => { s with stack := rest }
    return o
  | [] => throw "pop on an empty stack"

def peek : M Obj := do
  match (← get).stack with
  | o :: _ => return o
  | [] => throw "peek on an empty stack"

def internTy (kind : TyKind) : M HolType := fun s =>
  let key := tyKey kind
  match s.tys.get? key with
  | some found => .ok found s
  | none =>
    let ty := HolType.mk s.tyCount kind
    .ok ty { s with tyCount := s.tyCount + 1, tys := s.tys.insert key ty }

def internTm (kind : TKind) : M Term := fun s =>
  let key := tmKey kind
  match s.tms.get? key with
  | some found => .ok found s
  | none =>
    let tm := Term.mk s.tmCount kind
    .ok tm { s with tmCount := s.tmCount + 1, tms := s.tms.insert key tm }

def mkTyVar (n : String) : M HolType := internTy (.var n)

def mkBool : M HolType := internTy (.op boolName .undef [])

def mkArrow (a b : HolType) : M HolType := internTy (.op arrowName .undef [a, b])

def mkApp (f a : Term) : M Term := fun s =>
  match f.typeOf.kind with
  | .op name .undef [dom, cod] =>
    if name != arrowName then .error "app: function type" s
    else if dom.id != a.typeOf.id then .error "app: argument type mismatch" s
    else internTm (.app f a cod) s
  | _ => .error "app: function type" s

def mkAbs (bty : HolType) (body : Term) : M Term := fun s =>
  match mkArrow bty body.typeOf s with
  | .ok ty s' => internTm (.abs bty body ty) s'
  | .error e s' => .error e s'

def destArrow (t : HolType) : M (HolType × HolType) := do
  match t.kind with
  | .op name .undef [a, b] =>
    if name == arrowName then return (a, b) else throw "not a function type"
  | _ => throw "not a function type"

def mkBvar (i : Nat) (ty : HolType) : M Term := internTm (.bvar i ty)

def mkFvar (name : OTName) (ty : HolType) : M Term := internTm (.fvar name ty)

def destApp (t : Term) : M (Term × Term) := fun s =>
  match t.kind with
  | .app f a _ => .ok (f, a) s
  | _ => .error "not an application" s

def destAbs (t : Term) : M (HolType × Term) := do
  match t.kind with
  | .abs bty body _ => return (bty, body)
  | _ => throw "not an abstraction"

def isEqConst (t : Term) : Bool :=
  match t.kind with
  | .const name .undef _ => name == eqName
  | _ => false

def isBoolTy (ty : HolType) : Bool :=
  match ty.kind with
  | .op name .undef [] => name == boolName
  | _ => false

/-- A constant named `=` can be given any type by `constTerm`. Only at a type
`α → α → bool` is it equality, so the two sides must have one type and the
application must be boolean. Without the check, `appThm` turns two such
applications into a real equation. -/
def destEq (t : Term) : M (Term × Term) := fun s =>
  match destApp t s with
  | .error e s => .error e s
  | .ok (f, r) s =>
    match destApp f s with
    | .error e s => .error e s
    | .ok (eq, l) s =>
      if !isEqConst eq then .error "not an equality" s
      else if !s.options.weakEq && (l.typeOf.id != r.typeOf.id || !isBoolTy t.typeOf) then
        .error "not an equality: the constant = is not at an equality type" s
      else .ok (l, r) s

def mkEq (l r : Term) : M Term := fun s =>
  if l.typeOf.id != r.typeOf.id then .error "eq: side types differ" s
  else
    match mkBool s with
    | .error e s => .error e s
    | .ok b s =>
      match mkArrow l.typeOf b s with
      | .error e s => .error e s
      | .ok arr s =>
        match mkArrow l.typeOf arr s with
        | .error e s => .error e s
        | .ok eqTy s =>
          match internTm (.const eqName .undef eqTy) s with
          | .error e s => .error e s
          | .ok eqc s =>
            match mkApp eqc l s with
            | .error e s => .error e s
            | .ok el s => mkApp el r s

mutual
def substTy (sigma : HashMap String HolType) (t : HolType) : M HolType := do
  if let some r := (← get).tyCache.get? t.id then
    return r
  let r ← match t with
    | .mk _ (.var n) => pure (sigma.getD n t)
    | .mk _ (.op name prov args) => do
      let args' ← substTyList sigma args
      internTy (.op name prov args')
  modify fun st => { st with tyCache := st.tyCache.insert t.id r }
  return r
termination_by sizeOf t

def substTyList (sigma : HashMap String HolType) (ts : List HolType) : M (List HolType) := do
  match ts with
  | [] => return []
  | u :: us =>
    let u' ← substTy sigma u
    let us' ← substTyList sigma us
    return u' :: us'
termination_by sizeOf ts
end

def substTm (sigma : HashMap String HolType) (smap : HashMap TmVarKey Term) (t : Term) : M Term := do
  if let some r := (← get).tmCache.get? t.id then
    return r
  let r ← match t with
    | .mk _ (.const name prov ty) => do
      internTm (.const name prov (← substTy sigma ty))
    | .mk _ (.fvar name ty) => do
      let ty' ← substTy sigma ty
      match smap.get? ⟨name, ty'.id⟩ with
      | some rep =>
        if rep.typeOf.id != ty'.id then throw "subst: replacement has the wrong type"
        pure rep
      | none => internTm (.fvar name ty')
    | .mk _ (.bvar i ty) => internTm (.bvar i (← substTy sigma ty))
    | .mk _ (.app f a _) => mkApp (← substTm sigma smap f) (← substTm sigma smap a)
    | .mk _ (.abs bty body _) => mkAbs (← substTy sigma bty) (← substTm sigma smap body)
  modify fun st => { st with tmCache := st.tmCache.insert t.id r }
  return r
termination_by sizeOf t

/-- Replace the variable `name : ty` by index `k`. A subterm without the variable comes back as itself. -/
def closeAt (k : Nat) (name : OTName) (ty : HolType) (t : Term) : M Term := do
  match t with
  | .mk _ (.fvar n tty) =>
    if tty.id == ty.id && n == name then mkBvar k ty else pure t
  | .mk _ (.bvar _ _) => pure t
  | .mk _ (.const _ _ _) => pure t
  | .mk i (.app f a _) =>
    if let some r := (← get).closeCache.get? ⟨k, i⟩ then
      return r
    let f' ← closeAt k name ty f
    let a' ← closeAt k name ty a
    let r ← if f'.id == f.id && a'.id == a.id then pure t else mkApp f' a'
    modify fun st => { st with closeCache := st.closeCache.insert ⟨k, i⟩ r }
    return r
  | .mk i (.abs bty body _) =>
    if let some r := (← get).closeCache.get? ⟨k, i⟩ then
      return r
    let body' ← closeAt (k + 1) name ty body
    let r ← if body'.id == body.id then pure t else mkAbs bty body'
    modify fun st => { st with closeCache := st.closeCache.insert ⟨k, i⟩ r }
    return r
termination_by sizeOf t

def closeTerm (name : OTName) (ty : HolType) (body : Term) : M Term := do
  modify fun s => { s with closeCache := ∅ }
  closeAt 0 name ty body

def mkAbsVar (name : OTName) (ty : HolType) (body : Term) : M Term := do
  mkAbs ty (← closeTerm name ty body)

/-- `arg` is locally closed, so it is not shifted under binders. -/
def instAt (k : Nat) (arg : Term) (t : Term) : M Term := do
  match t with
  | .mk _ (.bvar i ty) =>
    if i == k then pure arg
    else if i > k then mkBvar (i - 1) ty
    else pure t
  | .mk _ (.fvar _ _) => pure t
  | .mk _ (.const _ _ _) => pure t
  | .mk i (.app f a _) =>
    if let some r := (← get).instCache.get? ⟨k, i⟩ then
      return r
    let f' ← instAt k arg f
    let a' ← instAt k arg a
    let r ← if f'.id == f.id && a'.id == a.id then pure t else mkApp f' a'
    modify fun st => { st with instCache := st.instCache.insert ⟨k, i⟩ r }
    return r
  | .mk i (.abs bty body _) =>
    if let some r := (← get).instCache.get? ⟨k, i⟩ then
      return r
    let body' ← instAt (k + 1) arg body
    let r ← if body'.id == body.id then pure t else mkAbs bty body'
    modify fun st => { st with instCache := st.instCache.insert ⟨k, i⟩ r }
    return r
termination_by sizeOf t

def instTerm (arg body : Term) : M Term := do
  modify fun s => { s with instCache := ∅ }
  instAt 0 arg body

def collectFree.go (t : Term) (seen : HashSet Nat) (acc : HashSet TmVarKey) :
    HashSet Nat × HashSet TmVarKey :=
  if seen.contains t.id then
    (seen, acc)
  else
    let seen := seen.insert t.id
    match t with
    | .mk _ (.fvar n ty) => (seen, acc.insert ⟨n, ty.id⟩)
    | .mk _ (.app f a _) =>
      let (seen, acc) := collectFree.go f seen acc
      collectFree.go a seen acc
    | .mk _ (.abs _ body _) => collectFree.go body seen acc
    | .mk _ (.const _ _ _) => (seen, acc)
    | .mk _ (.bvar _ _) => (seen, acc)
termination_by sizeOf t

def collectFree (t : Term) : HashSet TmVarKey :=
  (collectFree.go t ∅ ∅).2

mutual
def collectTyVarsTy (t : HolType) (acc : HashSet String) : HashSet String :=
  match t with
  | .mk _ (.var n) => acc.insert n
  | .mk _ (.op _ _ args) => collectTyVarsTyList args acc
termination_by sizeOf t

def collectTyVarsTyList (ts : List HolType) (acc : HashSet String) : HashSet String :=
  match ts with
  | [] => acc
  | t :: ts => collectTyVarsTyList ts (collectTyVarsTy t acc)
termination_by sizeOf ts
end

/-- Completed type ids and the variables collected so far. Type ids and term ids
are separate namespaces. Only completed types go in the cache. -/
abbrev TyVarCache := HashSet Nat × HashSet String

mutual
def collectTyVarsTyMemo (t : HolType) (acc : TyVarCache) : TyVarCache :=
  if acc.1.contains t.id then acc
  else
    let out := match t with
      | .mk _ (.var n) => (acc.1, acc.2.insert n)
      | .mk _ (.op _ _ args) => collectTyVarsTyListMemo args acc
    (out.1.insert t.id, out.2)
termination_by sizeOf t

def collectTyVarsTyListMemo (ts : List HolType) (acc : TyVarCache) : TyVarCache :=
  match ts with
  | [] => acc
  | t :: ts => collectTyVarsTyListMemo ts (collectTyVarsTyMemo t acc)
termination_by sizeOf ts
end

/-- One term traversal for both the tree specification and the interned type visitor. -/
def collectTyVarsTm.walk {α : Type} (visit : HolType → α → α)
    (t : Term) (seen : HashSet Nat) (acc : α) : HashSet Nat × α :=
  if seen.contains t.id then
    (seen, acc)
  else
    let seen := seen.insert t.id
    match t with
    | .mk _ (.const _ _ ty) => (seen, visit ty acc)
    | .mk _ (.fvar _ ty) => (seen, visit ty acc)
    | .mk _ (.bvar _ ty) => (seen, visit ty acc)
    | .mk _ (.app f a _) =>
      let (seen, acc) := collectTyVarsTm.walk visit f seen acc
      collectTyVarsTm.walk visit a seen acc
    | .mk _ (.abs bty body _) =>
      collectTyVarsTm.walk visit body seen (visit bty acc)
termination_by sizeOf t

abbrev collectTyVarsTm.go := collectTyVarsTm.walk collectTyVarsTy

def collectTyVarsTm (t : Term) : HashSet String :=
  (collectTyVarsTm.walk collectTyVarsTyMemo t ∅ (∅, ∅)).2.2

def insertHyp (x : Term) : List Term → List Term
  | [] => [x]
  | y :: ys =>
    if x.id == y.id then y :: ys
    else if x.id < y.id then x :: y :: ys
    else y :: insertHyp x ys

def normalizeHyps (xs : List Term) : List Term :=
  xs.foldl (fun acc x => insertHyp x acc) []

def unionHyps (xs ys : List Term) : List Term :=
  xs.foldl (fun acc x => insertHyp x acc) ys

/-- Check adjacent ids once. A theorem is public data, so a caller can
also supply hypotheses that have not yet been normalized. -/
private def strictIds : List Term → Bool
  | [] | [_] => true
  | x :: y :: ys => decide (x.id < y.id) && strictIds (y :: ys)

private theorem strictIds_pairwise (xs : List Term) (h : strictIds xs) :
    xs.Pairwise (fun x y => x.id < y.id) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [strictIds, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := ih h.2
      refine .cons (fun z hz => ?_) ht
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ht).1 z hz)

private theorem unionHyps_cons (xs : List Term) (y : Term) (ys : List Term)
    (lt : ∀ x ∈ xs, y.id < x.id) :
    unionHyps xs (y :: ys) = y :: unionHyps xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    have h := lt x List.mem_cons_self
    simp only [unionHyps, List.foldl_cons, insertHyp, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h),
      Bool.false_eq_true, Nat.not_lt_of_ge (Nat.le_of_lt h), ↓reduceIte]
    exact ih _ (fun z hz => lt z (List.mem_cons_of_mem _ hz))

/-- Merge a strictly increasing left input into the right one. At equal
ids keep the right term, even if its other fields differ. -/
private def mergeHyps : List Term → List Term → List Term → List Term
  | [], ys, acc => acc.reverse ++ ys
  | xs, [], acc => acc.reverse ++ xs
  | x :: xs, y :: ys, acc =>
    if x.id < y.id then mergeHyps xs (y :: ys) (x :: acc)
    else if x.id = y.id then mergeHyps xs ys (y :: acc)
    else mergeHyps (x :: xs) ys (y :: acc)
termination_by xs ys _ => xs.length + ys.length

private theorem mergeHyps_eq (xs ys acc : List Term)
    (h : xs.Pairwise (fun x y => x.id < y.id)) :
    mergeHyps xs ys acc = acc.reverse ++ unionHyps xs ys := by
  induction xs, ys, acc using mergeHyps.induct with
  | case1 => simp [mergeHyps, unionHyps]
  | case2 xs acc hne =>
    have : unionHyps xs [] = xs := by
      clear acc hne
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨lt, ht⟩ := List.pairwise_cons.mp h
        change unionHyps xs [x] = _
        rw [unionHyps_cons xs x [] lt, ih ht]
    simp [mergeHyps, this]
  | case3 x xs y ys acc lt ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    rw [mergeHyps, ite_eq_left lt, ih ht]
    change _ = _ ++ unionHyps xs (insertHyp x (y :: ys))
    rw [insertHyp, ite_eq_right (by simpa using Nat.ne_of_lt lt), ite_eq_left lt, unionHyps_cons xs x _ hx]
    simp
  | case4 x xs y ys acc nlt eq ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    rw [mergeHyps, ite_eq_right nlt, ite_eq_left eq, ih ht]
    change _ = _ ++ unionHyps xs (insertHyp x (y :: ys))
    rw [insertHyp, ite_eq_left (beq_iff_eq.mpr eq), unionHyps_cons xs y _ (eq ▸ hx)]
    simp
  | case5 x xs y ys acc nlt ne ih =>
    have lt : y.id < x.id := by omega
    have hy : ∀ z ∈ x :: xs, y.id < z.id := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact lt
      · exact Nat.lt_trans lt ((List.pairwise_cons.mp h).1 z hz)
    rw [mergeHyps, ite_eq_right nlt, ite_eq_right ne, ih h, unionHyps_cons _ _ _ hy]
    simp

def unionHypsFast (xs ys : List Term) : List Term :=
  if strictIds xs then mergeHyps xs ys [] else xs.foldl (fun acc x => insertHyp x acc) ys

def normalizeHypsFast (xs : List Term) : List Term := unionHypsFast xs []

@[csimp] theorem unionHyps_eq_fast : unionHyps = unionHypsFast := by
  funext xs ys
  unfold unionHypsFast
  split
  · next h => simp [mergeHyps_eq _ _ _ (strictIds_pairwise xs h)]
  · rfl

@[csimp] theorem normalizeHyps_eq_fast : normalizeHyps = normalizeHypsFast := by
  funext xs
  exact congrFun (congrFun unionHyps_eq_fast xs) []

#assert_std_axioms unionHyps_eq_fast normalizeHyps_eq_fast

def diffHyps (xs ys : List Term) : List Term :=
  xs.filter fun x => !ys.any fun y => x.id == y.id

def sameHyps (xs ys : List Term) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun p => p.1.id == p.2.id

def sortUnique (msg : String) (xs : List Term) : M (List Term) := do
  let mut acc : List Term := []
  for x in xs do
    if acc.any (fun y => y.id == x.id) then
      throw msg
    acc := insertHyp x acc
  return acc

private def uniqueLoop (msg : String) (xs acc : List Term) : M (List Term) :=
  forIn xs acc fun x ys => do
    if ys.any (fun y => y.id == x.id) then throw msg
    pure (.yield (insertHyp x ys))

private theorem uniqueLoop_sorted (msg : String) (xs acc : List Term)
    (h : xs.Pairwise (fun x y => x.id < y.id))
    (lt : ∀ x ∈ xs, ∀ y ∈ acc, y.id < x.id) :
    uniqueLoop msg xs acc = pure (unionHyps xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    have miss : ¬ (acc.any fun y => y.id == x.id) = true := by
      rw [List.any_eq_true]
      rintro ⟨y, hy, he⟩
      exact Nat.ne_of_lt (lt x List.mem_cons_self y hy) (beq_iff_eq.mp he)
    rw [uniqueLoop, List.forIn_cons]
    simp only [ite_eq_right miss, pure_bind]
    apply ih _ ht
    intro z hz y hy
    have sub : ∀ ys : List Term, y ∈ insertHyp x ys → y = x ∨ y ∈ ys := by
      intro ys
      induction ys with
      | nil => simp [insertHyp]
      | cons a ys ih =>
        rw [insertHyp]
        split
        · exact Or.inr
        · split <;> simp only [List.mem_cons] <;> grind
    rcases sub acc hy with rfl | hy
    · exact hx z hz
    · exact lt z (List.mem_cons_of_mem _ hz) y hy

def sortUniqueFast (msg : String) (xs : List Term) : M (List Term) :=
  if strictIds xs then pure xs else uniqueLoop msg xs []

@[csimp] theorem sortUnique_eq_fast : sortUnique = sortUniqueFast := by
  funext msg xs
  unfold sortUniqueFast
  split
  · next h =>
    have hi : unionHyps xs [] = xs := by
      rw [unionHyps_eq_fast, unionHypsFast, ite_eq_left h]
      cases xs <;> simp [mergeHyps]
    have he := uniqueLoop_sorted msg xs [] (strictIds_pairwise xs h) (by simp)
    rw [hi] at he
    simpa [uniqueLoop, sortUnique] using he
  · simp [sortUnique, uniqueLoop]

#assert_std_axioms sortUnique_eq_fast

def axEq (a b : Ax) : Bool :=
  a.concl.id == b.concl.id && sameHyps a.hyps b.hyps

/-- Two lists agree position by position. -/
def allEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && allEq eq xs ys
  | _, _ => false

/-- The union of two lists up to `eq`, first copies kept. The two theorems of a rule mostly record the same
list, or one of them nothing. -/
def mergeBy {α : Type} (eq : α → α → Bool) (a b : List α) : List α :=
  if a.isEmpty then b
  else if allEq eq b a then a
  else b.foldl (fun acc x => if acc.any (eq x) then acc else acc ++ [x]) a

def mergeAxs (a b : List Ax) : List Ax := mergeBy axEq a b

def defEq : DefTag → DefTag → Bool
  | .cdef n r, .cdef n' r' => r.id == r'.id && n == n'
  | .tdef n a r vs p _ _ _, .tdef n' a' r' vs' p' _ _ _ =>
      p.id == p'.id && n == n' && a == a' && r == r' && vs == vs'
  | _, _ => false

/-- The union of two definition lists. Tags `defEq` identifies are kept
once, the first copy: two copies of a type definition may differ in the
existence theorem they carry, and either one is a valid record. -/
def mergeDefs (a b : List DefTag) : List DefTag := mergeBy defEq a b

/-- The recorded dependency lists retain their first representatives.
The set indexes keys only, so we never have to enumerate it. -/
private def mergeKeys {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) :
    List α → HashSet κ → List α → List α
  | [], _, rev => rev.reverse
  | x :: xs, seen, rev =>
    if seen.contains (key x) then mergeKeys key xs seen rev
    else mergeKeys key xs (seen.insert (key x)) (x :: rev)

private theorem mergeKeys_eq {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (key : α → κ) (eq : α → α → Bool) (he : ∀ x y, eq x y = (key x == key y))
    (xs : List α) (seen : HashSet κ) (rev : List α)
    (hs : ∀ x, seen.contains (key x) = rev.reverse.any (eq x)) :
    mergeKeys key xs seen rev =
      xs.foldl (fun acc x => if acc.any (eq x) then acc else acc ++ [x]) rev.reverse := by
  induction xs generalizing seen rev with
  | nil => rfl
  | cons x xs ih =>
    rw [mergeKeys, List.foldl_cons, hs]
    split
    · exact ih _ _ hs
    · rw [ih, List.reverse_cons]
      intro y
      simp [hs, he, Bool.or_comm, BEq.comm]

private def mergeByKey {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ)
    (eq : α → α → Bool) (a b : List α) :=
  if a.isEmpty then b
  else if b.isEmpty || allEq eq b a then a
  else mergeKeys key b (.ofList (a.map key)) a.reverse

private theorem mergeByKey_eq {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (key : α → κ) (eq : α → α → Bool) (he : ∀ x y, eq x y = (key x == key y))
    (a b : List α) : mergeByKey key eq a b = mergeBy eq a b := by
  cases b with
  | nil => simp [mergeByKey, mergeBy]
  | cons x xs =>
    have hs : ∀ x, (HashSet.ofList (a.map key)).contains (key x) = a.reverse.reverse.any (eq x) := by
      intro y
      rw [Bool.eq_iff_iff]
      simp only [HashSet.contains_ofList, List.contains_iff_mem, List.mem_map,
        List.reverse_reverse, List.any_eq_true, he, beq_iff_eq]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    simp [mergeByKey, mergeBy, mergeKeys_eq key eq he _ _ _ hs]

private def axKey (a : Ax) := (a.concl.id, a.hyps.map Term.id)

private theorem sameHyps_ids (xs ys : List Term) :
    sameHyps xs ys = (xs.map Term.id == ys.map Term.id) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameHyps]
  | cons x xs ih =>
    cases ys with
    | nil => simp [sameHyps]
    | cons y ys =>
      specialize ih ys
      rw [Bool.eq_iff_iff] at ih ⊢
      simp [sameHyps] at ih ⊢
      grind

private def defKey : DefTag → Nat × OTName × Option (OTName × OTName × List String)
  | .cdef n r => (r.id, n, none)
  | .tdef n a r vs p _ _ _ => (p.id, n, some (a, r, vs))

def mergeAxsFast := mergeByKey axKey axEq
def mergeDefsFast := mergeByKey defKey defEq

@[csimp] theorem mergeAxs_eq_fast : mergeAxs = mergeAxsFast := by
  funext a b
  exact (mergeByKey_eq axKey axEq (by
    intro x y
    rw [Bool.eq_iff_iff]
    simp [axEq, axKey, sameHyps_ids]) a b).symm

@[csimp] theorem mergeDefs_eq_fast : mergeDefs = mergeDefsFast := by
  funext a b
  exact (mergeByKey_eq defKey defEq (by
    intro x y
    rw [Bool.eq_iff_iff]
    cases x <;> cases y <;> simp [defEq, defKey, and_assoc]) a b).symm

#assert_std_axioms mergeAxs_eq_fast mergeDefs_eq_fast

def hypsBool (b : HolType) : List Term → Bool
  | [] => true
  | h :: hs => h.typeOf.id == b.id && hypsBool b hs

def mkThm (hyps : List Term) (concl : Term) (axs : List Ax) (defs : List DefTag) : M Thm := fun s =>
  let hyps := normalizeHyps hyps
  match mkBool s with
  | .error e s => .error e s
  | .ok b s =>
    if concl.typeOf.id != b.id then .error "conclusion is not boolean" s
    else if hypsBool b hyps = false then .error "hypothesis is not boolean" s
    else .ok { hyps, concl, axioms := axs, defs := defs } s

def ruleRefl (t : Term) : M Thm := fun s =>
  match mkEq t t s with
  | .error e s => .error e s
  | .ok eq s => mkThm [] eq [] [] s

def ruleAssume (t : Term) : M Thm := fun s =>
  match mkBool s with
  | .error e s => .error e s
  | .ok b s =>
    if t.typeOf.id != b.id then .error "assume: term is not boolean" s
    else mkThm [t] t [] [] s

def ruleAxiom (hs : List Term) (concl : Term) : M Thm := do
  let hyps ← sortUnique "alpha-equivalent hypotheses in sequent" hs
  let th ← mkThm hyps concl [] []
  return { th with axioms := [{ hyps := th.hyps, concl := th.concl }] }

def ruleAbs (vname : OTName) (vty : HolType) (th : Thm) : M Thm := do
  let (l, r) ← destEq th.concl
  for h in th.hyps do
    if !(← get).options.weakAbs && (collectFree h).contains ⟨vname, vty.id⟩ then
      throw "abs: variable is free in a hypothesis"
  let concl ← mkEq (← mkAbsVar vname vty l) (← mkAbsVar vname vty r)
  mkThm th.hyps concl th.axioms th.defs

def ruleApp (th1 th2 : Thm) : M Thm := do
  let (l1, r1) ← destEq th1.concl
  let (l2, r2) ← destEq th2.concl
  let concl ← mkEq (← mkApp l1 l2) (← mkApp r1 r2)
  mkThm (unionHyps th1.hyps th2.hyps) concl (mergeAxs th1.axioms th2.axioms)
    (mergeDefs th1.defs th2.defs)

def ruleEqMp (th1 th2 : Thm) : M Thm := fun s =>
  match destEq th1.concl s with
  | .error e s => .error e s
  | .ok (lhs, rhs) s =>
    if !s.options.weakEqMp && lhs.id != th2.concl.id then
      .error "eqMp: left-hand side is not alpha-equivalent to the theorem" s
    else
      mkThm (unionHyps th1.hyps th2.hyps) rhs (mergeAxs th1.axioms th2.axioms)
        (mergeDefs th1.defs th2.defs) s

def ruleDeduct (th1 th2 : Thm) : M Thm := fun s =>
  let t := th1.concl
  let u := th2.concl
  let hyps := unionHyps (diffHyps th1.hyps [u]) (diffHyps th2.hyps [t])
  match mkEq t u s with
  | .error e s => .error e s
  | .ok eq s =>
    mkThm hyps eq (mergeAxs th1.axioms th2.axioms) (mergeDefs th1.defs th2.defs) s

def ruleBeta (t : Term) : M Thm := do
  let (f, arg) ← destApp t
  let (_, body) ← destAbs f
  mkThm [] (← mkEq t (← instTerm arg body)) [] []

def isSameVar (tm : Term) (name : OTName) (ty : HolType) : Bool :=
  match tm.kind with
  | .fvar n tty => n == name && tty.id == ty.id
  | _ => false

/-- Keep the loop used in the store-invariant proofs. Lean's List.mapM
implements the same left-to-right effects with cons and one reverse. -/
private def collectList {α β : Type} (xs : List α) (f : α → M β) (acc : List β) : M (List β) :=
  forIn xs acc fun x ys => do pure (.yield (ys ++ [← f x]))

private def collectListFast {α β : Type} (xs : List α) (f : α → M β) (acc : List β) : M (List β) :=
  (acc ++ ·) <$> xs.mapM f

@[csimp] private theorem collectList_eq_fast : @collectList = @collectListFast := by
  funext α β xs f acc
  unfold collectListFast
  induction xs generalizing acc with
  | nil => simp [collectList]
  | cons x xs ih =>
    rw [collectList, List.forIn_cons]
    simp only [bind_assoc, pure_bind, ← collectList.eq_def xs f, ih, List.mapM_cons]
    simp [map_bind]

#assert_std_axioms collectList_eq_fast

/-- The term map is keyed by the variable's type *after* type substitution.
The pairs themselves record the types written in the article. An identity
pair does not erase an earlier replacement; the last non-identity pair wins.
Identity type pairs are dropped after the last assignment wins. -/
def ruleSubst (tyPairs : List (String × HolType))
    (tmPairs : List ((OTName × HolType) × Term)) (th : Thm) : M Thm := do
  modify fun s => { s with tyCache := ∅, tmCache := ∅ }
  let mut sigma : HashMap String HolType := {}
  for (name, ty) in tyPairs do
    sigma := sigma.insert name ty
  let mut sigma' : HashMap String HolType := {}
  for (name, ty) in sigma.toList do
    let drop := match ty.kind with
      | .var n => n == name
      | _ => false
    if !drop then
      sigma' := sigma'.insert name ty
  let mut smap : HashMap TmVarKey Term := {}
  for ((vname, vty), tm) in tmPairs do
    if isSameVar tm vname vty then
      pure ()
    else if tm.typeOf.id != vty.id then
      throw "subst: replacement has the wrong type"
    else
      smap := smap.insert ⟨vname, vty.id⟩ tm
  let hyps ← collectList th.hyps (substTm sigma' smap) []
  let concl ← substTm sigma' smap th.concl
  mkThm hyps concl th.axioms th.defs

def ruleSym (th : Thm) : M Thm := do
  let (eqL, _) ← destApp th.concl
  let (eq, l) ← destApp eqL
  let th0 ← ruleRefl l
  let thRand ← ruleApp (← ruleRefl eq) th
  let th1 ← ruleApp thRand th0
  ruleEqMp th1 th0

def ruleTrans (th1 th2 : Thm) : M Thm := do
  let (tm, _) ← destApp th1.concl
  let th3 ← ruleApp (← ruleRefl tm) th2
  ruleEqMp th3 th1

def ruleProveHyp (th1 th2 : Thm) : M Thm := do
  ruleEqMp (← ruleDeduct th1 th2) th1

def ruleRator (th : Thm) (tm : Term) : M Thm := do
  ruleApp th (← ruleRefl tm)

def ruleRand (tm : Term) (th : Thm) : M Thm := do
  ruleApp (← ruleRefl tm) th

def ruleDefineConst (name : OTName) (rhs : Term) : M (CProv × Thm × DefTag) := do
  if !(collectFree rhs).isEmpty then throw "defineConst: term is not closed"
  let ty := rhs.typeOf
  let extra := collectTyVarsTm rhs
  let allowed := (collectTyVarsTyMemo ty (∅, ∅)).2
  if !extra.all allowed.contains then
    throw "defineConst: extra type variables in the term"
  let prov : CProv := .def rhs
  let cTm ← internTm (.const name prov ty)
  let dtag : DefTag := .cdef name rhs
  let th ← mkThm [] (← mkEq cTm rhs) [] [dtag]
  return (prov, th, dtag)

structure TypeDef where
  name : OTName
  prov : TyProv
  absConst : OTName
  absProv : CProv
  repConst : OTName
  repProv : CProv
  absRep : Thm
  repAbs : Thm

def ruleDefineTypeOp (name absN repN : OTName) (tyvars : List String) (th : Thm) : M TypeDef := do
  if !th.hyps.isEmpty then throw "defineTypeOp: hypotheses in the existence theorem"
  let (p, witness) ← destApp th.concl
  if !(collectFree p).isEmpty then throw "defineTypeOp: predicate is not closed"
  let mut seen : List String := []
  for v in tyvars do
    if seen.contains v then throw "defineTypeOp: duplicate type variables"
    seen := v :: seen
  let pvars := collectTyVarsTm p
  if !tyvars.all pvars.contains || !pvars.all (fun v => tyvars.contains v) then
    throw "defineTypeOp: supplied type variables differ from the predicate"
  let (rTy, cod) ← destArrow p.typeOf
  if cod.id != (← mkBool).id then throw "defineTypeOp: predicate is not a predicate"
  if witness.typeOf.id != rTy.id then throw "defineTypeOp: witness has the wrong type"
  let prov : TyProv := .def p tyvars
  let args ← collectList tyvars (mkTyVar) []
  let aTy ← internTy (.op name prov args)
  let absTy ← mkArrow rTy aTy
  let repTy ← mkArrow aTy rTy
  let absProv : CProv := .abs name prov
  let repProv : CProv := .rep name prov
  let absTm ← internTm (.const absN absProv absTy)
  let repTm ← internTm (.const repN repProv repTy)
  let aVar ← mkFvar aName aTy
  let lhs ← mkAbsVar aName aTy (← mkApp absTm (← mkApp repTm aVar))
  let rhs ← mkAbsVar aName aTy aVar
  let dtag : DefTag := .tdef name absN repN tyvars p witness th.axioms th.defs
  let defs := mergeDefs th.defs [dtag]
  let absRep ← mkThm [] (← mkEq lhs rhs) th.axioms defs
  let rVar ← mkFvar rName rTy
  let inner ← mkEq (← mkApp repTm (← mkApp absTm rVar)) rVar
  let lhs2 ← mkAbsVar rName rTy inner
  let rhs2 ← mkAbsVar rName rTy (← mkApp p rVar)
  let repAbs ← mkThm [] (← mkEq lhs2 rhs2) th.axioms defs
  return {
    name, prov, absConst := absN, absProv, repConst := repN, repProv, absRep, repAbs
  }

def ruleDefineTypeOpLegacy (name absN repN : OTName) (tyvars : List String) (th : Thm) : M TypeDef := do
  let td ← ruleDefineTypeOp name absN repN tyvars th
  let (_, rhsAbs) ← destEq td.absRep.concl
  let (bty, _) ← destAbs rhsAbs
  let aTm ← mkFvar aName bty
  let th0 ← ruleRator td.absRep aTm
  let (eqL, rhsTm) ← destApp th0.concl
  let (eqC, lhsTm) ← destApp eqL
  let th1 ← ruleRand eqC (← ruleBeta lhsTm)
  let th2 ← ruleApp th1 (← ruleBeta rhsTm)
  let absRep ← ruleEqMp th2 th0
  let (lhsAbs, _) ← destEq td.repAbs.concl
  let (rty, _) ← destAbs lhsAbs
  let rTm ← mkFvar rName rty
  let th0b ← ruleRator td.repAbs rTm
  let (eqL2, rhsTm2) ← destApp th0b.concl
  let (iffC, lhsTm2) ← destApp eqL2
  let th1b ← ruleRand iffC (← ruleBeta lhsTm2)
  let th2b ← ruleApp th1b (← ruleBeta rhsTm2)
  let repAbs ← ruleSym (← ruleEqMp th2b th0b)
  return { td with absRep, repAbs }

private abbrev DefBatch := HashMap TmVarKey Term × List ((OTName × HolType) × Term) ×
    List Thm × List (OTName × CProv)

private def DefBatch.flipLists (b : DefBatch) : DefBatch :=
  (b.1, b.2.1.reverse, b.2.2.1.reverse, b.2.2.2.reverse)

private def recordDef {α : Type} (rev : Bool) (x : α) (xs : List α) :=
  if rev then x :: xs else xs ++ [x]

private def defineBatch (rev : Bool) (nvs : List (OTName × OTName × HolType))
    (init : DefBatch) : M DefBatch :=
  forIn nvs init fun (name, vname, vty) (vm, smap, defThms, consts) => do
    let key : TmVarKey := ⟨vname, vty.id⟩
    match vm.get? key with
    | none =>
      throw "defineConstList: variable is not an assumption"
      pure (.yield (vm, smap, defThms, consts))
    | some rhs =>
      let (prov, dth, _) ← ruleDefineConst name rhs
      let tm ← internTm (.const name prov vty)
      pure (.yield (vm.erase key, recordDef rev ((vname, vty), tm) smap,
        recordDef rev dth defThms, recordDef rev (name, prov) consts))

private def defineBatchSpec := defineBatch false

private def defineBatchFast (xs : List (OTName × OTName × HolType)) (b : DefBatch) :=
  DefBatch.flipLists <$> defineBatch true xs (DefBatch.flipLists b)

@[csimp] private theorem defineBatch_eq_fast : defineBatchSpec = defineBatchFast := by
  funext xs b
  unfold defineBatchSpec defineBatchFast
  induction xs generalizing b with
  | nil => simp [defineBatch, DefBatch.flipLists]
  | cons x xs ih =>
    obtain ⟨name, vname, vty⟩ := x
    obtain ⟨vm, smap, ds, cs⟩ := b
    rw [defineBatch, defineBatch, List.forIn_cons, List.forIn_cons]
    simp only [DefBatch.flipLists]
    cases h : vm.get? ⟨vname, vty.id⟩ with
    | none => rfl
    | some rhs =>
      simp only [bind_assoc, pure_bind, map_bind]
      congr 1
      funext a
      congr 1
      funext t
      have hstep := ih (vm.erase ⟨vname, vty.id⟩, smap ++ [((vname, vty), t)],
        ds ++ [a.2.1], cs ++ [(name, a.1)])
      simp only [DefBatch.flipLists, List.reverse_append, List.reverse_singleton,
        List.singleton_append] at hstep
      exact hstep

#assert_std_axioms defineBatch_eq_fast

def ruleDefineConstList (nvs : List (OTName × OTName × HolType)) (th : Thm) :
    M (List (OTName × CProv) × Thm) := do
  let mut vm : HashMap TmVarKey Term := {}
  for h in th.hyps do
    let (l, r) ← destEq h
    match l.kind with
    | .fvar n ty =>
      let key : TmVarKey := ⟨n, ty.id⟩
      if vm.contains key then throw "defineConstList: repeated variables in assumptions"
      vm := vm.insert key r
    | _ => throw "defineConstList: assumption is not an equation of a variable"
  if !(collectFree th.concl).all (fun k => vm.contains k) then
    throw "defineConstList: additional free variables in the conclusion"
  let (remaining, smap, defThms, consts) ← defineBatchSpec nvs (vm, [], [], [])
  if !remaining.isEmpty then throw "defineConstList: additional assumptions"
  let mut cur ← ruleSubst [] smap th
  for dth in defThms do
    cur ← ruleProveHyp dth cur
  return (consts, cur)

def objsToList (o : Obj) : Except String (List Obj) :=
  go o []
where
  go : Obj → List Obj → Except String (List Obj)
    | .nil, acc => .ok acc.reverse
    | .cons h t, acc => go t (h :: acc)
    | _, _ => .error "not a list"

def readList (o : Obj) : M (List Obj) := do
  match objsToList o with
  | .ok xs => return xs
  | .error e => throw e

def destPair (o : Obj) : M (Obj × Obj) := do
  match ← readList o with
  | [a, b] => return (a, b)
  | _ => throw "not a pair"

def expectName : Obj → M OTName
  | .name n => return n
  | o => throw s!"expected a name, got {o.tag}"

def expectTy : Obj → M HolType
  | .ty t => return t
  | o => throw s!"expected a type, got {o.tag}"

def expectTm : Obj → M Term
  | .tm t => return t
  | o => throw s!"expected a term, got {o.tag}"

def expectThm : Obj → M Thm
  | .thm th => return th
  | o => throw s!"expected a theorem, got {o.tag}"

def expectVar : Obj → M (OTName × HolType)
  | .var n ty => return (n, ty)
  | o => throw s!"expected a variable, got {o.tag}"

def expectConst : Obj → M (OTName × CProv)
  | .const n p => return (n, p)
  | o => throw s!"expected a constant, got {o.tag}"

def expectTyOp : Obj → M (OTName × TyProv)
  | .tyop n p => return (n, p)
  | o => throw s!"expected a type operator, got {o.tag}"

def popIndex : M Nat := do
  match ← pop with
  | .num n =>
    if n < 0 then throw "negative index" else return n.toNat
  | o => throw s!"expected a number, got {o.tag}"

mutual
/-- Match a pattern type against an interned target, extending `σ`. Types
are interned, so identifiers decide equality. -/
def tyMatch (pat tgt : HolType) (σ : HashMap String HolType) : Option (HashMap String HolType) :=
  match pat with
  | .mk _ (.var n) =>
    match σ.get? n with
    | some t => if t.id == tgt.id then some σ else none
    | none => some (σ.insert n tgt)
  | .mk _ (.op name prov args) =>
    match tgt.kind with
    | .op name' prov' args' =>
      if name == name' && tyProvKey prov == tyProvKey prov' then tyMatchList args args' σ
      else none
    | .var _ => none

def tyMatchList (pats tgts : List HolType) (σ : HashMap String HolType) :
    Option (HashMap String HolType) :=
  match pats, tgts with
  | [], [] => some σ
  | p :: ps, t :: ts =>
    match tyMatch p t σ with
    | some σ' => tyMatchList ps ts σ'
    | none => none
  | _, _ => none
end

/-- The first argument of a type operator application. -/
def firstArg (ty : HolType) : HolType :=
  match ty.kind with
  | .op _ _ (a :: _) => a
  | _ => ty

def patVar (v : String) : HolType := .mk 0 (.var v)

def patBool : HolType := .mk 0 (.op boolName .undef [])

def patArrow (a b : HolType) : HolType := .mk 0 (.op arrowName .undef [a, b])

/-- The generic types of the undefined constants HOL's base is built on:
primitive equality, and the constants the root article `bool_defs` takes as
primitive, `T`, `F`, `~`, `/\`, `\/`, `==>`, `!`, `?` and `@`. HOL4's
`mk_thy_const` builds them only at instances of these types. Any other
undefined constant has no generic type. -/
def primPat (name : OTName) : Option HolType :=
  if name == eqName then some (patArrow (patVar "a") (patArrow (patVar "a") patBool))
  else if name == ⟨["HOL4", "bool", "T"]⟩ || name == ⟨["HOL4", "bool", "F"]⟩ then some patBool
  else if name == ⟨["HOL4", "bool", "~"]⟩ then some (patArrow patBool patBool)
  else if name == ⟨["HOL4", "bool", "/\\"]⟩ || name == ⟨["HOL4", "bool", "\\/"]⟩ ||
      name == ⟨["HOL4", "min", "==>"]⟩ then some (patArrow patBool (patArrow patBool patBool))
  else if name == ⟨["HOL4", "bool", "!"]⟩ || name == ⟨["HOL4", "bool", "?"]⟩ then
    some (patArrow (patArrow (patVar "a") patBool) patBool)
  else if name == ⟨["HOL4", "min", "@"]⟩ then
    some (patArrow (patArrow (patVar "a") patBool) (patVar "a"))
  else none

/-- The generic type of a constant, when it has one: a defined constant's
right-hand side's type; `r -> A` and `A -> r` for the maps of a defined type
`A` with representing type `r`; `primPat`'s type for an undefined constant
in its table. Other undefined constants have none. -/
def genPat (name : OTName) : CProv → Option HolType
  | .def rhs => some rhs.typeOf
  | .abs tname tprov =>
    match tprov with
    | .def p vs => some (patArrow (firstArg p.typeOf) (.mk 0 (.op tname tprov (vs.map patVar))))
    | .undef => none
  | .rep tname tprov =>
    match tprov with
    | .def p vs => some (patArrow (.mk 0 (.op tname tprov (vs.map patVar))) (firstArg p.typeOf))
    | .undef => none
  | .undef => primPat name

/-- A constant may occur only at an instance of its generic type. An
undefined constant outside `primPat`'s table has none and may occur at any
type. -/
def constTypeOk (name : OTName) (prov : CProv) (ty : HolType) : Bool :=
  match genPat name prov with
  | some pat => (tyMatch pat ty {}).isSome
  | none => true

private def readConstVars (xs : List Obj) : M (List (OTName × OTName × HolType)) :=
  forIn xs [] fun item acc => do
    let (nv, vv) ← destPair item
    let nm ← expectName nv
    let (vn, vt) ← expectVar vv
    pure (.yield (acc ++ [(nm, vn, vt)]))

private def readConstVarsFast (xs : List Obj) : M (List (OTName × OTName × HolType)) :=
  collectListFast xs (fun item => do
    let (nv, vv) ← destPair item
    let nm ← expectName nv
    let (vn, vt) ← expectVar vv
    pure (nm, vn, vt)) []

@[csimp] private theorem readConstVars_eq_fast : readConstVars = readConstVarsFast := by
  funext xs
  simp [readConstVars, readConstVarsFast, ← collectList_eq_fast, collectList]

private def readTyVars (xs : List Obj) : M (List String) :=
  forIn xs [] fun x acc => do
    let xn ← expectName x
    if xn.comps.length > 1 then throw "defineTypeOp: type variable is not a global name"
    pure (.yield (acc ++ [xn.comps.head?.getD ""]))

private def readTyVarsFast (xs : List Obj) : M (List String) :=
  collectListFast xs (fun x => do
    let xn ← expectName x
    if xn.comps.length > 1 then throw "defineTypeOp: type variable is not a global name"
    pure (xn.comps.head?.getD "")) []

@[csimp] private theorem readTyVars_eq_fast : readTyVars = readTyVarsFast := by
  funext xs
  simp [readTyVars, readTyVarsFast, ← collectList_eq_fast, collectList, apply_ite (Functor.map _)]

private def readTyPairs (xs : List Obj) : M (List (String × HolType)) :=
  forIn xs [] fun item acc => do
    let (a, b) ← destPair item
    let nm ← expectName a
    let ty ← expectTy b
    if nm.comps.length > 1 then throw "subst: type variable is not a global name"
    pure (.yield (acc ++ [(nm.comps.head?.getD "", ty)]))

private def readTyPairsFast (xs : List Obj) : M (List (String × HolType)) :=
  collectListFast xs (fun item => do
    let (a, b) ← destPair item
    let nm ← expectName a
    let ty ← expectTy b
    if nm.comps.length > 1 then throw "subst: type variable is not a global name"
    pure (nm.comps.head?.getD "", ty)) []

@[csimp] private theorem readTyPairs_eq_fast : readTyPairs = readTyPairsFast := by
  funext xs
  simp [readTyPairs, readTyPairsFast, ← collectList_eq_fast, collectList, apply_ite (Functor.map _)]

private def readTmPairs (xs : List Obj) : M (List ((OTName × HolType) × Term)) :=
  forIn xs [] fun item acc => do
    let (a, b) ← destPair item
    let (vn, vt) ← expectVar a
    let tm ← expectTm b
    pure (.yield (acc ++ [((vn, vt), tm)]))

private def readTmPairsFast (xs : List Obj) : M (List ((OTName × HolType) × Term)) :=
  collectListFast xs (fun item => do
    let (a, b) ← destPair item
    let (vn, vt) ← expectVar a
    let tm ← expectTm b
    pure ((vn, vt), tm)) []

@[csimp] private theorem readTmPairs_eq_fast : readTmPairs = readTmPairsFast := by
  funext xs
  simp [readTmPairs, readTmPairsFast, ← collectList_eq_fast, collectList]

#assert_std_axioms readConstVars_eq_fast readTyVars_eq_fast readTyPairs_eq_fast readTmPairs_eq_fast

def runCmd (cmd : String) : M Unit := do
  match cmd with
  | "absTerm" =>
    let b ← expectTm (← pop)
    let (n, ty) ← expectVar (← pop)
    push (.tm (← mkAbsVar n ty b))
  | "absThm" =>
    let th ← expectThm (← pop)
    let (n, ty) ← expectVar (← pop)
    push (.thm (← ruleAbs n ty th))
  | "appTerm" =>
    let a ← expectTm (← pop)
    let f ← expectTm (← pop)
    push (.tm (← mkApp f a))
  | "appThm" =>
    let a ← expectThm (← pop)
    let f ← expectThm (← pop)
    push (.thm (← ruleApp f a))
  | "assume" =>
    push (.thm (← ruleAssume (← expectTm (← pop))))
  | "axiom" =>
    let c ← expectTm (← pop)
    let hs ← readList (← pop)
    let ts ← collectList hs (expectTm) []
    push (.thm (← ruleAxiom ts c))
  | "betaConv" =>
    push (.thm (← ruleBeta (← expectTm (← pop))))
  | "cons" =>
    let t ← pop
    let h ← pop
    match t with
    | .nil => push (.cons h t)
    | .cons _ _ => push (.cons h t)
    | _ => throw "cons: tail is not a list"
  | "const" =>
    push (.const (← expectName (← pop)) .undef)
  | "constTerm" =>
    let ty ← expectTy (← pop)
    let (n, prov) ← expectConst (← pop)
    if !(← get).options.weakConstTerm && !constTypeOk n prov ty then
      throw "constTerm: the type is not an instance of the constant's type"
    push (.tm (← internTm (.const n prov ty)))
  | "deductAntisym" =>
    let b ← expectThm (← pop)
    let a ← expectThm (← pop)
    push (.thm (← ruleDeduct a b))
  | "def" =>
    let i ← popIndex
    let o ← peek
    modify fun s => { s with dict := s.dict.insert i o }
  | "defineConst" =>
    let t ← expectTm (← pop)
    let n ← expectName (← pop)
    let (prov, th, _) ← ruleDefineConst n t
    push (.const n prov)
    push (.thm th)
  | "defineConstList" =>
    let th ← expectThm (← pop)
    let items ← readList (← pop)
    let nvs ← readConstVars items
    let (cs, th2) ← ruleDefineConstList nvs th
    let mut o : Obj := .nil
    for c in cs.reverse do
      o := .cons (.const c.1 c.2) o
    push o
    push (.thm th2)
  | "defineTypeOp" =>
    let th ← expectThm (← pop)
    let vs ← readList (← pop)
    let rep ← expectName (← pop)
    let ab ← expectName (← pop)
    let nm ← expectName (← pop)
    let tyvars ← readTyVars vs
    let td ←
      if (← get).version ≥ 6 then ruleDefineTypeOp nm ab rep tyvars th
      else ruleDefineTypeOpLegacy nm ab rep tyvars th
    push (.tyop td.name td.prov)
    push (.const td.absConst td.absProv)
    push (.const td.repConst td.repProv)
    push (.thm td.absRep)
    push (.thm td.repAbs)
  | "eqMp" =>
    let b ← expectThm (← pop)
    let a ← expectThm (← pop)
    push (.thm (← ruleEqMp a b))
  | "hdTl" =>
    match ← pop with
    | .cons h t =>
      push h
      push t
    | _ => throw "hdTl: empty list"
  | "nil" => push .nil
  | "opType" =>
    let ls ← readList (← pop)
    let (n, prov) ← expectTyOp (← pop)
    let args ← collectList ls (expectTy) []
    push (.ty (← internTy (.op n prov args)))
  | "pop" =>
    let _ ← pop
    pure ()
  | "pragma" =>
    let _ ← pop
    pure ()
  | "proveHyp" =>
    let b ← expectThm (← pop)
    let a ← expectThm (← pop)
    push (.thm (← ruleProveHyp a b))
  | "ref" =>
    let i ← popIndex
    match (← get).dict.get? i with
    | some o => push o
    | none => throw s!"ref: no dictionary entry {i}"
  | "refl" =>
    push (.thm (← ruleRefl (← expectTm (← pop))))
  | "remove" =>
    let i ← popIndex
    match (← get).dict.get? i with
    | some o =>
      modify fun s => { s with dict := s.dict.erase i }
      push o
    | none => throw s!"remove: no dictionary entry {i}"
  | "subst" =>
    let th ← expectThm (← pop)
    let (tyL, tmL) ← destPair (← pop)
    let tyPairs ← readTyPairs (← readList tyL)
    let tmPairs ← readTmPairs (← readList tmL)
    push (.thm (← ruleSubst tyPairs tmPairs th))
  | "sym" =>
    if (← get).version < 6 then throw "sym is not supported in this article version"
    push (.thm (← ruleSym (← expectThm (← pop))))
  | "thm" =>
    let c ← expectTm (← pop)
    let hs ← readList (← pop)
    let p ← expectThm (← pop)
    let ts ← collectList hs (expectTm) []
    let declared ← sortUnique "thm: alpha-equivalent hypotheses in sequent" ts
    if !sameHyps declared p.hyps || c.id != p.concl.id then
      throw "thm: sequent is not alpha-equivalent to the theorem"
    let bool ← mkBool
    for h in declared do
      if h.typeOf.id != bool.id then throw "thm: hypothesis is not boolean"
    if c.typeOf.id != bool.id then throw "thm: conclusion is not boolean"
    modify fun s => { s with exports :=
      { hyps := declared, concl := c, axioms := p.axioms, defs := p.defs } :: s.exports }
  | "trans" =>
    if (← get).version < 6 then throw "trans is not supported in this article version"
    let b ← expectThm (← pop)
    let a ← expectThm (← pop)
    push (.thm (← ruleTrans a b))
  | "typeOp" =>
    push (.tyop (← expectName (← pop)) .undef)
  | "var" =>
    let ty ← expectTy (← pop)
    let n ← expectName (← pop)
    push (.var n ty)
  | "varTerm" =>
    let (n, ty) ← expectVar (← pop)
    push (.tm (← mkFvar n ty))
  | "varType" =>
    let n ← expectName (← pop)
    if n.comps.length > 1 then throw s!"varType: non-global name {n.pp}"
    push (.ty (← mkTyVar (n.comps.head?.getD "")))
  | "version" => throw "misplaced version command"
  | other => throw s!"unknown command {other}"

def execToken (line : Nat) (tok : Token) : M Unit := do
  try
    match tok with
    | .num n => push (.num n)
    | .name n => push (.name n)
    | .cmd c => runCmd c
    modify fun s => { s with commands := s.commands + 1 }
  catch e =>
    let shown := match tok with
      | .num _ => "num"
      | .name _ => "name"
      | .cmd c => c
    throw s!"line {line} ({shown}): {e}"

def finishNum (s : String) (n : Nat) (digits : Nat) (c0 : Char) (neg : Bool) : Except String Int :=
  if digits == 0 then throw s!"malformed number {s}"
  else if digits > 1 && c0 == '0' then throw s!"malformed number {s}"
  else return if neg then -(n : Int) else n

def parseNumFrom (s : String) (fuel : Nat) (p : String.Pos.Raw) (n : Nat) (digits : Nat)
    (c0 : Char) (neg : Bool) : Except String Int :=
  match fuel with
  | 0 => finishNum s n digits c0 neg
  | fuel + 1 =>
    if String.Pos.Raw.atEnd s p then finishNum s n digits c0 neg
    else
      let c := String.Pos.Raw.get s p
      if !c.isDigit then throw s!"malformed number {s}"
      else
        parseNumFrom s fuel (String.Pos.Raw.next s p)
          (n * 10 + (c.toNat - '0'.toNat)) (digits + 1) c0 neg

def parseNum (s : String) : Except String Int := do
  let mut neg := false
  let mut p : String.Pos.Raw := ⟨0⟩
  match s.front? with
  | some '-' =>
    neg := true
    p := String.Pos.Raw.next s p
  | some c =>
    if !c.isDigit then throw s!"malformed number {s}"
  | none => throw s!"malformed number {s}"
  if String.Pos.Raw.atEnd s p then throw s!"malformed number {s}"
  let c0 := String.Pos.Raw.get s p
  if !c0.isDigit then throw s!"malformed number {s}"
  parseNumFrom s s.utf8ByteSize (String.Pos.Raw.next s p) (c0.toNat - '0'.toNat) 1 c0 neg

def parseNameGo (s : String) (fuel : Nat) (p : String.Pos.Raw) (atStart : Bool)
    (buf : String) (comps : List String) : Except String OTName := do
  match fuel with
  | 0 => throw s!"bad name {s}"
  | fuel + 1 =>
    if String.Pos.Raw.atEnd s p then
      throw s!"bad name {s}"
    else
      let c := String.Pos.Raw.get s p
      let p' := String.Pos.Raw.next s p
      if atStart then
        if c != '"' then throw s!"bad name {s}"
        else parseNameGo s fuel p' false "" []
      else if c == '"' then
        if !String.Pos.Raw.atEnd s p' then throw s!"bad name {s}"
        else
          let comps := (buf :: comps).reverse
          let comps := if comps == [""] then [] else comps
          return ⟨comps⟩
      else if c == '\\' then
        if String.Pos.Raw.atEnd s p' then throw "truncated escape"
        else
          let e := String.Pos.Raw.get s p'
          let p'' := String.Pos.Raw.next s p'
          let ch ← match e with
            | '\\' => pure '\\'
            | 'n' => pure '\n'
            | 't' => pure '\t'
            | '"' => pure '"'
            | '.' => pure '.'
            | _ => throw s!"bad escape \\{e}"
          parseNameGo s fuel p'' false (buf.push ch) comps
      else if c == '.' then
        parseNameGo s fuel p' false "" (buf :: comps)
      else
        parseNameGo s fuel p' false (buf.push c) comps

def parseName (s : String) : Except String OTName :=
  parseNameGo s s.utf8ByteSize ⟨0⟩ true "" []

def looksNum (s : String) : Bool :=
  match s.front? with
  | some c =>
    if c.isDigit then true
    else if c == '-' then
      let p := String.Pos.Raw.next s ⟨0⟩
      !String.Pos.Raw.atEnd s p && (String.Pos.Raw.get s p).isDigit
    else false
  | none => false

def classify (s : String) : Except String Token := do
  match s.front? with
  | some '"' => return .name (← parseName s)
  | _ =>
    if looksNum s then return .num (← parseNum s) else return .cmd s

def tokenize (text : String) : Except String (List (Nat × Token)) := do
  let mut n : Nat := 0
  let mut acc : List (Nat × Token) := []
  for line in text.splitOn "\n" do
    n := n + 1
    let s := line.trimAscii.toString
    if s.isEmpty || s.front == '#' then
      continue
    acc := (n, ← classify s) :: acc
  return acc.reverse

def consumeVersion (toks : List (Nat × Token)) : Except String (Nat × List (Nat × Token)) :=
  match toks with
  | (_, .num n) :: (line, .cmd "version") :: rest =>
    if n == 5 || n == 6 then .ok (n.toNat, rest)
    else .error s!"line {line}: unsupported article version {n}"
  | _ => .ok (5, toks)

def drive (version : Nat) (toks : List (Nat × Token)) : M Report := do
  modify fun s => { s with version := version }
  for (line, tok) in toks do
    execToken line tok
  let s ← get
  return {
    version := s.version
    commands := s.commands
    stackSize := s.stack.length
    termCount := s.tmCount
    typeCount := s.tyCount
    exports := s.exports.reverse
  }

def checkText (text : String) (opt : CheckOptions := {}) : Except String Report := do
  let toks ← tokenize text
  let (version, toks) ← consumeVersion toks
  match EStateM.run (drive version toks) (Store.empty opt) with
  | .ok r _ => return r
  | .error e _ => throw e

def binderAt : List String → Nat → String
  | [], i => s!"#{i}"
  | b :: _, 0 => b
  | _ :: bs, i + 1 => binderAt bs i

def ppTerm (fuel : Nat) (binders : List String) (t : Term) : String :=
  match fuel with
  | 0 => "…"
  | fuel + 1 =>
    match t.kind with
    | .bvar i _ => binderAt binders i
    | .fvar n _ => n.pp
    | .const n _ _ => n.pp
    | .abs _ body _ =>
      let nm := s!"x{binders.length}"
      "(\\" ++ nm ++ ". " ++ ppTerm fuel (nm :: binders) body ++ ")"
    | .app f a _ => "(" ++ ppTerm fuel binders f ++ " " ++ ppTerm fuel binders a ++ ")"

def ppComma : List String → String
  | [] => ""
  | [s] => s
  | s :: ss => s ++ ", " ++ ppComma ss

def ppThm (th : Thm) : String :=
  let hs := th.hyps.map (ppTerm 9 [])
  if hs.isEmpty then "|- " ++ ppTerm 9 [] th.concl
  else ppComma hs ++ " |- " ++ ppTerm 9 [] th.concl

end PanZk.OpenTheory

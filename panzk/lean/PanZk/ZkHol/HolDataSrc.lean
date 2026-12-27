-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseSrc

/-!
# HOL4's first data types, in Lean

`itself`, `num`, `ind`, `one`, products, sums and options, and what the articles of `articles/pancake` from `bool` to `option` take about them without
proof: 28 statements, theorems here (`dx0` to `dx27`, in the order of `HolBase.dataAxioms`).

Each proof uses a subset of the givens of `HolBaseSrc` and two groups more, all true of Lean's own types. `sb`, `mk`, `vl` with `vm`, `vp`, `vi` are `Subtype`: HOL makes a new
type in the same way, from a predicate on an old one. `N`, `nz`, `ns` with `ni`, `nn`, `nd` are the natural numbers, which are both `num` and the infinite type `ind`.

A data type is a subtype of a type of predicates: `(x, y)` is `fun k => k x y`, `INL x` is `fun p q => p x`, `NONE` is `fun d p => d`. HOL's types have elements and Lean's need
not, so `holTy R Q` is the `r : R` with `Q r` when some `r` has it, and any `r` otherwise. It has an element whatever `Q` is, `holEl`.
-/

namespace PanZk.ZkHol.HolBaseSrc

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ## Constants of `bool` and `combin` that the statements mention -/

section
variable (E : (α : Type) → α → α → Prop)

def holEx1 (A : Type) (P : A → Prop) : Prop :=
  holAnd (holEx A P) (holAll A (fun x => holAll A (fun y => holImp (holAnd (P x) (P y)) (E A x y))))
def holO (A B C : Type) (f : C → B) (g : A → C) : A → B := fun x => f (g x)
def holOneOne (A B : Type) (f : A → B) : Prop :=
  holAll A (fun x => holAll A (fun y => holImp (E B (f x) (f y)) (E A x y)))
def holOnto (A B : Type) (f : A → B) : Prop := holAll B (fun y => holEx A (fun x => E B y (f x)))

end

/-! ## Types cut out by a predicate -/

def holP (R : Type) (Q : R → Prop) : R → Prop := fun r => holEx R Q → Q r

section
variable (E : (α : Type) → α → α → Prop) (rf : ∀ (α : Type) (a : α), E α a a)
  (ch : (α : Type) → α → (α → Prop) → α) (cs : ∀ (α : Type) (a : α) (P : α → Prop) (x : α), P x → P (ch α a P))
  (sb : (α : Type) → (α → Prop) → Type) (mk : (α : Type) → (P : α → Prop) → (x : α) → P x → sb α P)
  (vl : (α : Type) → (P : α → Prop) → sb α P → α)

def holTy (R : Type) (Q : R → Prop) : Type := sb R (holP R Q)
def holAbs (R : Type) (Q : R → Prop) (x : R) (h : Q x) : holTy sb R Q := mk R (holP R Q) x (fun _ => h)
def holRep (R : Type) (Q : R → Prop) (s : holTy sb R Q) : R := vl R (holP R Q) s
def holEl (R : Type) (Q : R → Prop) (r : R) : holTy sb R Q :=
  mk R (holP R Q) (ch R r Q) (fun h => h (Q (ch R r Q)) (fun x hx => cs R r Q x hx))

/-! ## `itself` and `one` -/

def itQ (A : Type) : (A → Prop) → Prop := fun P => E (A → Prop) P (fun _ => holT)
def holItself (A : Type) : Type := holTy sb (A → Prop) (itQ E A)
def itAbs (A : Type) (_ : A → Prop) : holItself E sb A :=
  holAbs sb mk (A → Prop) (itQ E A) (fun _ => holT) (rf (A → Prop) (fun _ => holT))
def itRep (A : Type) (s : holItself E sb A) : A → Prop := holRep sb vl (A → Prop) (itQ E A) s
def itEl (A : Type) : holItself E sb A := itAbs E rf sb mk A (fun _ => holT)

def oneQ : Prop → Prop := fun p => E Prop p holT
def holOne : Type := holTy sb Prop (oneQ E)
def oneEl : holOne E sb := holAbs sb mk Prop (oneQ E) holT (rf Prop holT)

/-! ## Products -/

def pairR (A B : Type) (a : A) (b : B) : (A → B → Prop) → Prop := fun k => k a b
def pairQ (A B : Type) : ((A → B → Prop) → Prop) → Prop :=
  fun r => holEx A (fun a => holEx B (fun b => E ((A → B → Prop) → Prop) r (pairR A B a b)))
def holProd (A B : Type) : Type := holTy sb ((A → B → Prop) → Prop) (pairQ E A B)
def prodEl (A B : Type) : holProd E sb A B := holEl ch cs sb mk ((A → B → Prop) → Prop) (pairQ E A B) (fun _ => holF)
include rf in
theorem pairQ_pair (A B : Type) (a : A) (b : B) : pairQ E A B (pairR A B a b) :=
  fun _ k => k a (fun _ k => k b (rf ((A → B → Prop) → Prop) (pairR A B a b)))
def holPair (A B : Type) (a : A) (b : B) : holProd E sb A B :=
  holAbs sb mk ((A → B → Prop) → Prop) (pairQ E A B) (pairR A B a b) (pairQ_pair E rf A B a b)
def holFst (A B : Type) (a : A) (p : holProd E sb A B) : A :=
  ch A a (fun x => holEx B (fun y => E (holProd E sb A B) p (holPair E rf sb mk A B x y)))
def holSnd (A B : Type) (b : B) (p : holProd E sb A B) : B :=
  ch B b (fun y => holEx A (fun x => E (holProd E sb A B) p (holPair E rf sb mk A B x y)))

/-! ## Sums -/

def inlR (A B : Type) (a : A) : (A → Prop) → (B → Prop) → Prop := fun p _ => p a
def inrR (A B : Type) (b : B) : (A → Prop) → (B → Prop) → Prop := fun _ q => q b
def sumQ (A B : Type) : ((A → Prop) → (B → Prop) → Prop) → Prop := fun r =>
  holOr (holEx A (fun a => E ((A → Prop) → (B → Prop) → Prop) r (inlR A B a)))
    (holEx B (fun b => E ((A → Prop) → (B → Prop) → Prop) r (inrR A B b)))
def holSum (A B : Type) : Type := holTy sb ((A → Prop) → (B → Prop) → Prop) (sumQ E A B)
def sumEl (A B : Type) : holSum E sb A B := holEl ch cs sb mk ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (fun _ _ => holF)
include rf in
theorem sumQ_inl (A B : Type) (a : A) : sumQ E A B (inlR A B a) :=
  fun _ l _ => l (fun _ k => k a (rf ((A → Prop) → (B → Prop) → Prop) (inlR A B a)))
include rf in
theorem sumQ_inr (A B : Type) (b : B) : sumQ E A B (inrR A B b) :=
  fun _ _ l => l (fun _ k => k b (rf ((A → Prop) → (B → Prop) → Prop) (inrR A B b)))
def holInl (A B : Type) (a : A) : holSum E sb A B :=
  holAbs sb mk ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (inlR A B a) (sumQ_inl E rf A B a)
def holInr (A B : Type) (b : B) : holSum E sb A B :=
  holAbs sb mk ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (inrR A B b) (sumQ_inr E rf A B b)
def holIsl (A B : Type) (s : holSum E sb A B) : Prop := holEx A (fun a => E (holSum E sb A B) s (holInl E rf sb mk A B a))
def holIsr (A B : Type) (s : holSum E sb A B) : Prop := holEx B (fun b => E (holSum E sb A B) s (holInr E rf sb mk A B b))
def holOutl (A B : Type) (a : A) (s : holSum E sb A B) : A := ch A a (fun x => E (holSum E sb A B) s (holInl E rf sb mk A B x))
def holOutr (A B : Type) (b : B) (s : holSum E sb A B) : B := ch B b (fun y => E (holSum E sb A B) s (holInr E rf sb mk A B y))
/-- The function on a sum that is `f` on the left and `g` on the right. -/
def sumRec (A B C : Type) (c : C) (f : A → C) (g : B → C) (s : holSum E sb A B) : C :=
  ch C c (fun y => holOr
    (holEx A (fun a => holAnd (E (holSum E sb A B) s (holInl E rf sb mk A B a)) (E C y (f a))))
    (holEx B (fun b => holAnd (E (holSum E sb A B) s (holInr E rf sb mk A B b)) (E C y (g b)))))

/-! ## Options -/

def noneR (A : Type) : Prop → (A → Prop) → Prop := fun d _ => d
def someR (A : Type) (a : A) : Prop → (A → Prop) → Prop := fun _ p => p a
def optQ (A : Type) : (Prop → (A → Prop) → Prop) → Prop := fun r =>
  holOr (E (Prop → (A → Prop) → Prop) r (noneR A)) (holEx A (fun a => E (Prop → (A → Prop) → Prop) r (someR A a)))
def holOption (A : Type) : Type := holTy sb (Prop → (A → Prop) → Prop) (optQ E A)
include rf in
theorem optQ_none (A : Type) : optQ E A (noneR A) := fun _ l _ => l (rf (Prop → (A → Prop) → Prop) (noneR A))
include rf in
theorem optQ_some (A : Type) (a : A) : optQ E A (someR A a) :=
  fun _ _ l => l (fun _ k => k a (rf (Prop → (A → Prop) → Prop) (someR A a)))
def holNone (A : Type) : holOption E sb A := holAbs sb mk (Prop → (A → Prop) → Prop) (optQ E A) (noneR A) (optQ_none E rf A)
def holSome (A : Type) (a : A) : holOption E sb A :=
  holAbs sb mk (Prop → (A → Prop) → Prop) (optQ E A) (someR A a) (optQ_some E rf A a)
def holIsSome (A : Type) (o : holOption E sb A) : Prop := holEx A (fun a => E (holOption E sb A) o (holSome E rf sb mk A a))
def holIsNone (A : Type) (o : holOption E sb A) : Prop := E (holOption E sb A) o (holNone E rf sb mk A)
/-- The function on options that is `c` at `NONE` and `f` at `SOME`. -/
def optRec (A C : Type) (c : C) (f : A → C) (o : holOption E sb A) : C :=
  ch C c (fun y => holOr (holAnd (E (holOption E sb A) o (holNone E rf sb mk A)) (E C y c))
    (holEx A (fun a => holAnd (E (holOption E sb A) o (holSome E rf sb mk A a)) (E C y (f a)))))
def holMap (A B : Type) (f : A → B) (o : holOption E sb A) : holOption E sb B :=
  optRec E rf ch sb mk A (holOption E sb B) (holNone E rf sb mk B) (fun a => holSome E rf sb mk B (f a)) o

end

/-! ## The theorems -/

section
variable (E : (α : Type) → α → α → Prop)
  (rf : ∀ (α : Type) (a : α), E α a a)
  (mp : ∀ P Q : Prop, E Prop P Q → P → Q)
  (cg : ∀ (α β : Type) (f g : α → β) (x y : α), E (α → β) f g → E α x y → E β (f x) (g y))
  (fx : ∀ (α β : Type) (f g : α → β), (∀ x : α, E β (f x) (g x)) → E (α → β) f g)
  (px : ∀ P Q : Prop, (P → Q) → (Q → P) → E Prop P Q)
  (ch : (α : Type) → α → (α → Prop) → α)
  (cs : ∀ (α : Type) (a : α) (P : α → Prop) (x : α), P x → P (ch α a P))
  (sb : (α : Type) → (α → Prop) → Type)
  (mk : (α : Type) → (P : α → Prop) → (x : α) → P x → sb α P)
  (vl : (α : Type) → (P : α → Prop) → sb α P → α)
  (vm : ∀ (α : Type) (P : α → Prop) (x : α) (h : P x), E α (vl α P (mk α P x h)) x)
  (vp : ∀ (α : Type) (P : α → Prop) (s : sb α P), P (vl α P s))
  (vi : ∀ (α : Type) (P : α → Prop) (s t : sb α P), E α (vl α P s) (vl α P t) → E (sb α P) s t)
  (N : Type) (nz : N) (ns : N → N)
  (ni : ∀ m n : N, E N (ns m) (ns n) → E N m n)
  (nn : ∀ n : N, E N (ns n) nz → ∀ p : Prop, p)
  (nd : ∀ P : N → Prop, P nz → (∀ n : N, P n → P (ns n)) → ∀ n : N, P n)

local notation "It" => holItself E sb
local notation "One" => holOne E sb
local notation "Pr" => holProd E sb
local notation "Pa" => holPair E rf sb mk
local notation "Fs" => holFst E rf ch sb mk
local notation "Sn" => holSnd E rf ch sb mk
local notation "Su" => holSum E sb
local notation "Il" => holInl E rf sb mk
local notation "Ir" => holInr E rf sb mk
local notation "Op" => holOption E sb
local notation "No" => holNone E rf sb mk
local notation "So" => holSome E rf sb mk

include rf mp cg in
theorem sub1 (α : Type) (P : α → Prop) (x y : α) (h : E α x y) (p : P x) : P y :=
  mp (P x) (P y) (cg α Prop P P x y (rf (α → Prop) P) h) p
include rf mp cg in
theorem tran (α : Type) (a b c : α) (h : E α a b) (k : E α b c) : E α a c := sub1 E rf mp cg α (fun z => E α a z) b c k h
include rf cg in
theorem ap1 (α β : Type) (f : α → β) (x y : α) (h : E α x y) : E β (f x) (f y) := cg α β f f x y (rf (α → β) f) h
include px in
theorem untrue (p : Prop) (h : p → holF) : E Prop p holF := px p holF h (fun f => f p)

include vp in
theorem rep_ok (R : Type) (Q : R → Prop) (x : R) (h : Q x) (s : holTy sb R Q) : Q (holRep sb vl R Q s) :=
  vp R (holP R Q) s (fun _ k => k x h)
include rf mp cg vm vi in
/-- What represents an element is all there is to it. -/
theorem abs_of (R : Type) (Q : R → Prop) (s : holTy sb R Q) (x : R) (h : Q x) (e : E R (holRep sb vl R Q s) x) :
    E (holTy sb R Q) s (holAbs sb mk R Q x h) :=
  vi R (holP R Q) s (holAbs sb mk R Q x h)
    (tran E rf mp cg R (holRep sb vl R Q s) x (vl R (holP R Q) (holAbs sb mk R Q x h)) e
      (sym E rf mp cg R (vl R (holP R Q) (holAbs sb mk R Q x h)) x (vm R (holP R Q) x (fun _ => h))))
include rf mp cg vm in
theorem abs_inj (R : Type) (Q : R → Prop) (x y : R) (hx : Q x) (hy : Q y)
    (e : E (holTy sb R Q) (holAbs sb mk R Q x hx) (holAbs sb mk R Q y hy)) : E R x y :=
  tran E rf mp cg R x (vl R (holP R Q) (holAbs sb mk R Q x hx)) y
    (sym E rf mp cg R (vl R (holP R Q) (holAbs sb mk R Q x hx)) x (vm R (holP R Q) x (fun _ => hx)))
    (tran E rf mp cg R (vl R (holP R Q) (holAbs sb mk R Q x hx)) (vl R (holP R Q) (holAbs sb mk R Q y hy)) y
      (ap1 E rf cg (holTy sb R Q) R (vl R (holP R Q)) (holAbs sb mk R Q x hx) (holAbs sb mk R Q y hy) e)
      (vm R (holP R Q) y (fun _ => hy)))

include mp cg vm vp vi in
theorem pair_cases (A B : Type) (a : A) (b : B) (p : Pr A B) : holEx A (fun x => holEx B (fun y => E (Pr A B) p (Pa A B x y))) :=
  fun _ k => rep_ok sb vl vp ((A → B → Prop) → Prop) (pairQ E A B) (pairR A B a b) (pairQ_pair E rf A B a b) p _
    (fun x h => k x (fun _ k => h _ (fun y e =>
      k y (abs_of E rf mp cg sb mk vl vm vi ((A → B → Prop) → Prop) (pairQ E A B) p (pairR A B x y) (pairQ_pair E rf A B x y) e))))
include mp cg vm in
theorem pair_inj (A B : Type) (x a : A) (y b : B) (e : E (Pr A B) (Pa A B x y) (Pa A B a b)) : holAnd (E A x a) (E B y b) :=
  sub1 E rf mp cg ((A → B → Prop) → Prop) (fun r => r (fun u v => holAnd (E A x u) (E B y v))) (pairR A B x y) (pairR A B a b)
    (abs_inj E rf mp cg sb mk vl vm ((A → B → Prop) → Prop) (pairQ E A B) (pairR A B x y) (pairR A B a b) (pairQ_pair E rf A B x y)
      (pairQ_pair E rf A B a b) e)
    (fun _ k => k (rf A x) (rf B y))
include cg in
theorem pair_cong (A B : Type) (x a : A) (y b : B) (e : E A x a) (f : E B y b) : E (Pr A B) (Pa A B x y) (Pa A B a b) :=
  cg B (Pr A B) (Pa A B x) (Pa A B a) y b (cg A (B → Pr A B) (Pa A B) (Pa A B) x a (rf (A → B → Pr A B) (Pa A B)) e) f
include mp cg cs vm in
theorem fst_pair (A B : Type) (a x : A) (y : B) : E A (Fs A B a (Pa A B x y)) x :=
  cs A a (fun u => holEx B (fun v => E (Pr A B) (Pa A B x y) (Pa A B u v))) x (fun _ k => k y (rf (Pr A B) (Pa A B x y))) _
    (fun v e => pair_inj E rf mp cg sb mk vl vm A B x (Fs A B a (Pa A B x y)) y v e _ (fun e _ => sym E rf mp cg A x (Fs A B a (Pa A B x y)) e))
include mp cg cs vm in
theorem snd_pair (A B : Type) (b : B) (x : A) (y : B) : E B (Sn A B b (Pa A B x y)) y :=
  cs B b (fun v => holEx A (fun u => E (Pr A B) (Pa A B x y) (Pa A B u v))) y (fun _ k => k x (rf (Pr A B) (Pa A B x y))) _
    (fun u e => pair_inj E rf mp cg sb mk vl vm A B x u y (Sn A B b (Pa A B x y)) e _ (fun _ e => sym E rf mp cg B y (Sn A B b (Pa A B x y)) e))

include mp cg vm vp vi in
theorem sum_cases (A B : Type) (a : A) (s : Su A B) :
    holOr (holEx A (fun x => E (Su A B) s (Il A B x))) (holEx B (fun y => E (Su A B) s (Ir A B y))) :=
  fun _ l r => rep_ok sb vl vp ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (inlR A B a) (sumQ_inl E rf A B a) s _
    (fun h => l (fun _ k => h _ (fun x e =>
      k x (abs_of E rf mp cg sb mk vl vm vi ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) s (inlR A B x) (sumQ_inl E rf A B x) e))))
    (fun h => r (fun _ k => h _ (fun y e =>
      k y (abs_of E rf mp cg sb mk vl vm vi ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) s (inrR A B y) (sumQ_inr E rf A B y) e))))
include mp cg vm in
theorem inl_inj (A B : Type) (x y : A) (e : E (Su A B) (Il A B x) (Il A B y)) : E A x y :=
  sub1 E rf mp cg ((A → Prop) → (B → Prop) → Prop) (fun r => r (fun u => E A x u) (fun _ => holF)) (inlR A B x) (inlR A B y)
    (abs_inj E rf mp cg sb mk vl vm ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (inlR A B x) (inlR A B y) (sumQ_inl E rf A B x) (sumQ_inl E rf A B y) e)
    (rf A x)
include mp cg vm in
theorem inr_inj (A B : Type) (x y : B) (e : E (Su A B) (Ir A B x) (Ir A B y)) : E B x y :=
  sub1 E rf mp cg ((A → Prop) → (B → Prop) → Prop) (fun r => r (fun _ => holF) (fun u => E B x u)) (inrR A B x) (inrR A B y)
    (abs_inj E rf mp cg sb mk vl vm ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (inrR A B x) (inrR A B y) (sumQ_inr E rf A B x) (sumQ_inr E rf A B y) e)
    (rf B x)
include mp cg vm in
theorem inl_inr (A B : Type) (x : A) (y : B) (e : E (Su A B) (Il A B x) (Ir A B y)) : holF :=
  sub1 E rf mp cg ((A → Prop) → (B → Prop) → Prop) (fun r => r (fun _ => holT) (fun _ => holF)) (inlR A B x) (inrR A B y)
    (abs_inj E rf mp cg sb mk vl vm ((A → Prop) → (B → Prop) → Prop) (sumQ E A B) (inlR A B x) (inrR A B y) (sumQ_inl E rf A B x) (sumQ_inr E rf A B y) e)
    (fun _ a => a)
include mp cg cs vm in
theorem rec_inl (A B C : Type) (c : C) (f : A → C) (g : B → C) (x : A) :
    E C (sumRec E rf ch sb mk A B C c f g (Il A B x)) (f x) :=
  cs C c (fun y => holOr
      (holEx A (fun a => holAnd (E (Su A B) (Il A B x) (Il A B a)) (E C y (f a))))
      (holEx B (fun b => holAnd (E (Su A B) (Il A B x) (Ir A B b)) (E C y (g b))))) (f x)
    (fun _ l _ => l (fun _ k => k x (fun _ k => k (rf (Su A B) (Il A B x)) (rf C (f x))))) _
    (fun h => h _ (fun a h => h _ (fun e e' => tran E rf mp cg C (sumRec E rf ch sb mk A B C c f g (Il A B x)) (f a) (f x) e'
      (ap1 E rf cg A C f a x (sym E rf mp cg A x a (inl_inj E rf mp cg sb mk vl vm A B x a e))))))
    (fun h => h _ (fun b h => h _ (fun e _ => inl_inr E rf mp cg sb mk vl vm A B x b e _)))
include mp cg cs vm in
theorem rec_inr (A B C : Type) (c : C) (f : A → C) (g : B → C) (x : B) :
    E C (sumRec E rf ch sb mk A B C c f g (Ir A B x)) (g x) :=
  cs C c (fun y => holOr
      (holEx A (fun a => holAnd (E (Su A B) (Ir A B x) (Il A B a)) (E C y (f a))))
      (holEx B (fun b => holAnd (E (Su A B) (Ir A B x) (Ir A B b)) (E C y (g b))))) (g x)
    (fun _ _ l => l (fun _ k => k x (fun _ k => k (rf (Su A B) (Ir A B x)) (rf C (g x))))) _
    (fun h => h _ (fun a h => h _ (fun e _ => inl_inr E rf mp cg sb mk vl vm A B a x (sym E rf mp cg (Su A B) (Ir A B x) (Il A B a) e) _)))
    (fun h => h _ (fun b h => h _ (fun e e' => tran E rf mp cg C (sumRec E rf ch sb mk A B C c f g (Ir A B x)) (g b) (g x) e'
      (ap1 E rf cg B C g b x (sym E rf mp cg B x b (inr_inj E rf mp cg sb mk vl vm A B x b e))))))

include mp cg vm vp vi in
theorem opt_cases (A : Type) (o : Op A) : holOr (E (Op A) o (No A)) (holEx A (fun x => E (Op A) o (So A x))) :=
  fun _ l r => rep_ok sb vl vp (Prop → (A → Prop) → Prop) (optQ E A) (noneR A) (optQ_none E rf A) o _
    (fun e => l (abs_of E rf mp cg sb mk vl vm vi (Prop → (A → Prop) → Prop) (optQ E A) o (noneR A) (optQ_none E rf A) e))
    (fun h => r (fun _ k => h _ (fun x e =>
      k x (abs_of E rf mp cg sb mk vl vm vi (Prop → (A → Prop) → Prop) (optQ E A) o (someR A x) (optQ_some E rf A x) e))))
include mp cg vm in
theorem some_inj (A : Type) (x y : A) (e : E (Op A) (So A x) (So A y)) : E A x y :=
  sub1 E rf mp cg (Prop → (A → Prop) → Prop) (fun r => r holF (fun u => E A x u)) (someR A x) (someR A y)
    (abs_inj E rf mp cg sb mk vl vm (Prop → (A → Prop) → Prop) (optQ E A) (someR A x) (someR A y) (optQ_some E rf A x) (optQ_some E rf A y) e) (rf A x)
include mp cg vm in
theorem none_some (A : Type) (x : A) (e : E (Op A) (No A) (So A x)) : holF :=
  sub1 E rf mp cg (Prop → (A → Prop) → Prop) (fun r => r holT (fun _ => holF)) (noneR A) (someR A x)
    (abs_inj E rf mp cg sb mk vl vm (Prop → (A → Prop) → Prop) (optQ E A) (noneR A) (someR A x) (optQ_none E rf A) (optQ_some E rf A x) e) (fun _ a => a)
include mp cg cs vm in
theorem rec_none (A C : Type) (c : C) (f : A → C) : E C (optRec E rf ch sb mk A C c f (No A)) c :=
  cs C c (fun y => holOr (holAnd (E (Op A) (No A) (No A)) (E C y c))
      (holEx A (fun a => holAnd (E (Op A) (No A) (So A a)) (E C y (f a))))) c
    (fun _ l _ => l (fun _ k => k (rf (Op A) (No A)) (rf C c))) _
    (fun h => h _ (fun _ e => e)) (fun h => h _ (fun a h => h _ (fun e _ => none_some E rf mp cg sb mk vl vm A a e _)))
include mp cg cs vm in
theorem rec_some (A C : Type) (c : C) (f : A → C) (x : A) : E C (optRec E rf ch sb mk A C c f (So A x)) (f x) :=
  cs C c (fun y => holOr (holAnd (E (Op A) (So A x) (No A)) (E C y c))
      (holEx A (fun a => holAnd (E (Op A) (So A x) (So A a)) (E C y (f a))))) (f x)
    (fun _ _ l => l (fun _ k => k x (fun _ k => k (rf (Op A) (So A x)) (rf C (f x))))) _
    (fun h => h _ (fun e _ => none_some E rf mp cg sb mk vl vm A x (sym E rf mp cg (Op A) (So A x) (No A) e) _))
    (fun h => h _ (fun a h => h _ (fun e e' => tran E rf mp cg C (optRec E rf ch sb mk A C c f (So A x)) (f a) (f x) e'
      (ap1 E rf cg A C f a x (sym E rf mp cg A x a (some_inj E rf mp cg sb mk vl vm A x a e))))))

/-! ## What the articles take without proof

After specializing the givens, `HolBase.data_typed` applies each axiom to three types and an element of each of the first two, then to its free variables. -/

include rf mp cg ni nn in
theorem dx0 (A B C : Type) (_ : A) (_ : B) : holEx (N → N) (fun f => holAnd (holOneOne E N N f) (holNot (holOnto E N N f))) :=
  fun _ k => k ns (fun _ k => k (fun m n => ni m n) (fun h => h nz _ (fun n e => nn n (sym E rf mp cg N nz (ns n) e) _)))
include nn in
theorem dx1 (A B C : Type) (_ : A) (_ : B) : holAll N (fun n => holNot (E N (ns n) nz)) := fun n e => nn n e holF
include ni in
theorem dx2 (A B C : Type) (_ : A) (_ : B) : holAll N (fun m => holAll N (fun n => holImp (E N (ns m) (ns n)) (E N m n))) :=
  fun m n => ni m n
include nd in
theorem dx3 (A B C : Type) (_ : A) (_ : B) : holAll (N → Prop) (fun P =>
    holImp (holAnd (P nz) (holAll N (fun n => holImp (P n) (P (ns n))))) (holAll N (fun n => P n))) :=
  fun P h n => h (P n) (fun z s => nd P z s n)
include rf in
theorem dx4 (A B C : Type) (_ : A) (_ : B) : holAll A (fun x => holAll B (fun y => E A ((fun _ : B => x) y) x)) := fun x _ => rf A x

include mp cg vm vp vi in
theorem dx5 (A B C : Type) (a : A) (b : B) :
    holAll (Pr A B) (fun p => holEx A (fun x => holEx B (fun y => E (Pr A B) p (Pa A B x y)))) := fun p => pair_cases E rf mp cg sb mk vl vm vp vi A B a b p
include mp cg px vm in
theorem dx6 (A B C : Type) (_ : A) (_ : B) (x : A) (y : B) (a : A) (b : B) :
    E Prop (E (Pr A B) (Pa A B x y) (Pa A B a b)) (holAnd (E A x a) (E B y b)) :=
  px (E (Pr A B) (Pa A B x y) (Pa A B a b)) (holAnd (E A x a) (E B y b)) (pair_inj E rf mp cg sb mk vl vm A B x a y b)
    (fun h => h _ (pair_cong E rf cg sb mk A B x a y b))
include mp cg cs vm vp vi in
theorem dx7 (A B C : Type) (a : A) (b : B) : holAll (Pr A B) (fun p => E (Pr A B) (Pa A B (Fs A B a p) (Sn A B b p)) p) :=
  fun p => pair_cases E rf mp cg sb mk vl vm vp vi A B a b p _ (fun x h => h _ (fun y e =>
    sub1 E rf mp cg (Pr A B) (fun q => E (Pr A B) (Pa A B (Fs A B a q) (Sn A B b q)) q) (Pa A B x y) p (sym E rf mp cg (Pr A B) p (Pa A B x y) e)
      (pair_cong E rf cg sb mk A B (Fs A B a (Pa A B x y)) x (Sn A B b (Pa A B x y)) y (fst_pair E rf mp cg ch cs sb mk vl vm A B a x y) (snd_pair E rf mp cg ch cs sb mk vl vm A B b x y))))

include mp cg fx cs vm vp vi in
theorem dx8 (A B C : Type) (a : A) (_ : B) : holAll (A → C) (fun f => holAll (B → C) (fun g => holEx1 E (Su A B → C) (fun h =>
    holAnd (E (A → C) (holO A C (Su A B) h (Il A B)) f) (E (B → C) (holO B C (Su A B) h (Ir A B)) g)))) :=
  fun f g _ k => k
    (fun _ k => k (sumRec E rf ch sb mk A B C (f a) f g) (fun _ k => k
      (fx A C (holO A C (Su A B) (sumRec E rf ch sb mk A B C (f a) f g) (Il A B)) f (rec_inl E rf mp cg ch cs sb mk vl vm A B C (f a) f g))
      (fx B C (holO B C (Su A B) (sumRec E rf ch sb mk A B C (f a) f g) (Ir A B)) g (rec_inr E rf mp cg ch cs sb mk vl vm A B C (f a) f g))))
    (fun h h' H => H _ (fun H H' => H _ (fun l r => H' _ (fun l' r' =>
      fx (Su A B) C h h' (fun s => sum_cases E rf mp cg sb mk vl vm vp vi A B a s _
        (fun e => e _ (fun x e => sub1 E rf mp cg (Su A B) (fun s => E C (h s) (h' s)) (Il A B x) s (sym E rf mp cg (Su A B) s (Il A B x) e)
          (cg A C (holO A C (Su A B) h (Il A B)) (holO A C (Su A B) h' (Il A B)) x x
            (tran E rf mp cg (A → C) (holO A C (Su A B) h (Il A B)) f (holO A C (Su A B) h' (Il A B)) l
              (sym E rf mp cg (A → C) (holO A C (Su A B) h' (Il A B)) f l')) (rf A x))))
        (fun e => e _ (fun y e => sub1 E rf mp cg (Su A B) (fun s => E C (h s) (h' s)) (Ir A B y) s (sym E rf mp cg (Su A B) s (Ir A B y) e)
          (cg B C (holO B C (Su A B) h (Ir A B)) (holO B C (Su A B) h' (Ir A B)) y y
            (tran E rf mp cg (B → C) (holO B C (Su A B) h (Ir A B)) g (holO B C (Su A B) h' (Ir A B)) r
              (sym E rf mp cg (B → C) (holO B C (Su A B) h' (Ir A B)) g r')) (rf B y)))))))))
include mp cg px vm in
theorem dx9 (A B C : Type) (_ : A) (_ : B) :
    holAnd (holAll A (fun x => E Prop (holIsl E rf sb mk A B (Il A B x)) holT))
      (holAll B (fun y => E Prop (holIsl E rf sb mk A B (Ir A B y)) holF)) :=
  fun _ k => k (fun x => truth E px (holIsl E rf sb mk A B (Il A B x)) (fun _ k => k x (rf (Su A B) (Il A B x))))
    (fun y => untrue E px (holIsl E rf sb mk A B (Ir A B y))
      (fun h => h _ (fun a e => inl_inr E rf mp cg sb mk vl vm A B a y (sym E rf mp cg (Su A B) (Ir A B y) (Il A B a) e))))
include mp cg cs vm in
theorem dx10 (A B C : Type) (a : A) (_ : B) : holAll A (fun x => E A (holOutl E rf ch sb mk A B a (Il A B x)) x) :=
  fun x => sym E rf mp cg A x (holOutl E rf ch sb mk A B a (Il A B x)) (inl_inj E rf mp cg sb mk vl vm A B x (holOutl E rf ch sb mk A B a (Il A B x))
    (cs A a (fun u => E (Su A B) (Il A B x) (Il A B u)) x (rf (Su A B) (Il A B x))))
include mp cg px vm in
theorem dx11 (A B C : Type) (_ : A) (_ : B) :
    holAnd (holAll B (fun y => E Prop (holIsr E rf sb mk A B (Ir A B y)) holT))
      (holAll A (fun x => E Prop (holIsr E rf sb mk A B (Il A B x)) holF)) :=
  fun _ k => k (fun y => truth E px (holIsr E rf sb mk A B (Ir A B y)) (fun _ k => k y (rf (Su A B) (Ir A B y))))
    (fun x => untrue E px (holIsr E rf sb mk A B (Il A B x)) (fun h => h _ (fun b e => inl_inr E rf mp cg sb mk vl vm A B x b e)))
include mp cg cs vm in
theorem dx12 (A B C : Type) (_ : A) (b : B) : holAll B (fun y => E B (holOutr E rf ch sb mk A B b (Ir A B y)) y) :=
  fun y => sym E rf mp cg B y (holOutr E rf ch sb mk A B b (Ir A B y)) (inr_inj E rf mp cg sb mk vl vm A B y (holOutr E rf ch sb mk A B b (Ir A B y))
    (cs B b (fun u => E (Su A B) (Ir A B y) (Ir A B u)) y (rf (Su A B) (Ir A B y))))
include mp cg px vm in
theorem dx13 (A B C : Type) (_ : A) (_ : B) (x y : A) : E Prop (E (Su A B) (Il A B x) (Il A B y)) (E A x y) :=
  px (E (Su A B) (Il A B x) (Il A B y)) (E A x y) (inl_inj E rf mp cg sb mk vl vm A B x y) (ap1 E rf cg A (Su A B) (Il A B) x y)
include mp cg px vm in
theorem dx14 (A B C : Type) (_ : A) (_ : B) (x y : B) : E Prop (E (Su A B) (Ir A B x) (Ir A B y)) (E B x y) :=
  px (E (Su A B) (Ir A B x) (Ir A B y)) (E B x y) (inr_inj E rf mp cg sb mk vl vm A B x y) (ap1 E rf cg B (Su A B) (Ir A B) x y)

include rf mp cg fx vp vi in
theorem dx15 (A B C : Type) (_ : A) (_ : B) : holAll (A → One) (fun f => holAll (A → One) (fun g => E (A → One) f g)) :=
  fun f g => fx A One f g (fun x => vi Prop (holP Prop (oneQ E)) (f x) (g x)
    (tran E rf mp cg Prop (holRep sb vl Prop (oneQ E) (f x)) holT (holRep sb vl Prop (oneQ E) (g x))
      (rep_ok sb vl vp Prop (oneQ E) holT (rf Prop holT) (f x))
      (sym E rf mp cg Prop (holRep sb vl Prop (oneQ E) (g x)) holT (rep_ok sb vl vp Prop (oneQ E) holT (rf Prop holT) (g x)))))

include mp cg cs vm in
theorem dx16 (A B C : Type) (_ : A) (_ : B) : holAll B (fun e => holAll (A → B) (fun f => holEx (Op A → B) (fun h =>
    holAnd (E B (h (No A)) e) (holAll A (fun x => E B (h (So A x)) (f x)))))) :=
  fun e f _ k => k (optRec E rf ch sb mk A B e f) (fun _ k => k (rec_none E rf mp cg ch cs sb mk vl vm A B e f) (rec_some E rf mp cg ch cs sb mk vl vm A B e f))
include mp cg vm vp vi in
theorem dx17 (A B C : Type) (_ : A) (_ : B) :
    holAll (Op A) (fun o => holOr (E (Op A) o (No A)) (holEx A (fun x => E (Op A) o (So A x)))) := fun o => opt_cases E rf mp cg sb mk vl vm vp vi A o
include mp cg cs vm in
theorem dx18 (A B C : Type) (_ : A) (_ : B) :
    holAnd (holAll (A → B) (fun f => holAll A (fun x => E (Op B) (holMap E rf ch sb mk A B f (So A x)) (So B (f x)))))
      (holAll (A → B) (fun f => E (Op B) (holMap E rf ch sb mk A B f (No A)) (No B))) :=
  fun _ k => k (fun f => rec_some E rf mp cg ch cs sb mk vl vm A (Op B) (No B) (fun a => So B (f a))) (fun f => rec_none E rf mp cg ch cs sb mk vl vm A (Op B) (No B) (fun a => So B (f a)))
include mp cg px vm in
theorem dx19 (A B C : Type) (_ : A) (_ : B) :
    holAnd (holAll A (fun x => E Prop (holIsSome E rf sb mk A (So A x)) holT)) (E Prop (holIsSome E rf sb mk A (No A)) holF) :=
  fun _ k => k (fun x => truth E px (holIsSome E rf sb mk A (So A x)) (fun _ k => k x (rf (Op A) (So A x))))
    (untrue E px (holIsSome E rf sb mk A (No A)) (fun h => h _ (fun x e => none_some E rf mp cg sb mk vl vm A x e)))
include mp cg px vm in
theorem dx20 (A B C : Type) (_ : A) (_ : B) :
    holAnd (holAll A (fun x => E Prop (holIsNone E rf sb mk A (So A x)) holF)) (E Prop (holIsNone E rf sb mk A (No A)) holT) :=
  fun _ k => k (fun x => untrue E px (holIsNone E rf sb mk A (So A x))
      (fun e => none_some E rf mp cg sb mk vl vm A x (sym E rf mp cg (Op A) (So A x) (No A) e)))
    (truth E px (holIsNone E rf sb mk A (No A)) (rf (Op A) (No A)))
include mp cg vm vp vi in
theorem dx21 (A B C : Type) (_ : A) (_ : B) : holAll (Op A → Prop) (fun P =>
    holImp (holAnd (P (No A)) (holAll A (fun x => P (So A x)))) (holAll (Op A) (fun o => P o))) :=
  fun P h o => h (P o) (fun n s => opt_cases E rf mp cg sb mk vl vm vp vi A o _
    (fun e => sub1 E rf mp cg (Op A) P (No A) o (sym E rf mp cg (Op A) o (No A) e) n)
    (fun h => h _ (fun x e => sub1 E rf mp cg (Op A) P (So A x) o (sym E rf mp cg (Op A) o (So A x) e) (s x))))

include rf in
theorem dx22 (A B C : Type) (_ : A) (_ : B) : E ((A → Prop) → Prop) (holEx1 E A) (fun P => holAnd (holEx A P)
    (holAll A (fun x => holAll A (fun y => holImp (holAnd (P x) (P y)) (E A x y))))) := rf ((A → Prop) → Prop) (holEx1 E A)
include rf in
theorem dx23 (A B C : Type) (_ : A) (_ : B) : E ((C → B) → (A → C) → A → B) (holO A B C) (fun f g x => f (g x)) :=
  rf ((C → B) → (A → C) → A → B) (holO A B C)
include rf in
theorem dx24 (A B C : Type) (_ : A) (_ : B) : E ((A → B) → Prop) (holOneOne E A B) (fun f =>
    holAll A (fun x => holAll A (fun y => holImp (E B (f x) (f y)) (E A x y)))) := rf ((A → B) → Prop) (holOneOne E A B)
include rf in
theorem dx25 (A B C : Type) (_ : A) (_ : B) : E ((A → B) → Prop) (holOnto E A B) (fun f =>
    holAll B (fun y => holEx A (fun x => E B y (f x)))) := rf ((A → B) → Prop) (holOnto E A B)

include mp cg fx vm vp vi in
theorem dx26 (A B C : Type) (_ : A) (_ : B) :
    E (It A → It A) (fun s => itAbs E rf sb mk A (itRep E sb vl A s)) (fun s => s) :=
  fx (It A) (It A) (fun s => itAbs E rf sb mk A (itRep E sb vl A s)) (fun s => s) (fun s =>
    sym E rf mp cg (It A) s (itAbs E rf sb mk A (itRep E sb vl A s))
      (abs_of E rf mp cg sb mk vl vm vi (A → Prop) (itQ E A) s (fun _ => holT) (rf (A → Prop) (fun _ => holT))
        (rep_ok sb vl vp (A → Prop) (itQ E A) (fun _ => holT) (rf (A → Prop) (fun _ => holT)) s)))
include mp cg fx px vm in
theorem dx27 (A B C : Type) (_ : A) (_ : B) :
    E ((A → Prop) → Prop) (fun r => E (A → Prop) (itRep E sb vl A (itAbs E rf sb mk A r)) r)
      (fun r => (fun q => E (A → Prop) q (fun _ => holT)) r) :=
  fx (A → Prop) Prop (fun r => E (A → Prop) (itRep E sb vl A (itAbs E rf sb mk A r)) r)
    (fun r => (fun q => E (A → Prop) q (fun _ => holT)) r) (fun r =>
      have e : E (A → Prop) (itRep E sb vl A (itAbs E rf sb mk A r)) (fun _ => holT) :=
        vm (A → Prop) (holP (A → Prop) (itQ E A)) (fun _ => holT) (fun _ => rf (A → Prop) (fun _ => holT))
      px (E (A → Prop) (itRep E sb vl A (itAbs E rf sb mk A r)) r) (E (A → Prop) r (fun _ => holT))
        (fun h => tran E rf mp cg (A → Prop) r (itRep E sb vl A (itAbs E rf sb mk A r)) (fun _ => holT)
          (sym E rf mp cg (A → Prop) (itRep E sb vl A (itAbs E rf sb mk A r)) r h) e)
        (fun h => tran E rf mp cg (A → Prop) (itRep E sb vl A (itAbs E rf sb mk A r)) (fun _ => holT) r e
          (sym E rf mp cg (A → Prop) r (fun _ => holT) h)))

end

/-! The arguments, for `Subtype` and the numbers of Lean. -/

example : (∀ (α : Type) (P : α → Prop) (x : α) (h : P x), (⟨x, h⟩ : Subtype P).val = x) ∧ (∀ (α : Type) (P : α → Prop) (s : Subtype P), P s.val) ∧
    (∀ (α : Type) (P : α → Prop) (s t : Subtype P), s.val = t.val → s = t) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ s => s.property, fun _ _ _ _ h => Subtype.ext h⟩

example : (∀ m n : Nat, m.succ = n.succ → m = n) ∧ (∀ n : Nat, n.succ = 0 → ∀ p : Prop, p) ∧
    (∀ P : Nat → Prop, P 0 → (∀ n, P n → P n.succ) → ∀ n, P n) :=
  ⟨fun _ _ => Nat.succ.inj, fun _ h => (Nat.succ_ne_zero _ h).elim, fun _ z s n => Nat.rec z s n⟩

end PanZk.ZkHol.HolBaseSrc

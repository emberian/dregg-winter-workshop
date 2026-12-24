-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# HOL's base constants and axioms, in Lean

The connectives of HOL4's `bool` as Lean propositions, written with `∀` and `→` alone, and the thirteen axioms of
`articles/hol4/bool_defs.ot.art` (`PanZk.HolMeta.BoolDefs`) and seven that `prove_base_assums.ot.art` adds, as theorems about them. The theorems take equality and its five
facts as arguments, the ones `PanZk.ZkHol.HolToLean.Kit` has, and two more: a choice function on types with a given element,
and its property. `BOOL_CASES_AX` is proved from these (Diaconescu's argument) and `SELECT_AX` is the property.

`PanZk.ZkHol.HolBaseEnv` translates the declarations of this file to `PanZk.ZkLean` and its kernel checks them again. They use no
constant but one another, no recursor and no tactic, so that the translation is direct.
-/

namespace PanZk.ZkHol.HolBaseSrc

set_option autoImplicit false
-- Every theorem takes the same eight arguments.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The connectives -/

def holT : Prop := ∀ p : Prop, p → p
def holF : Prop := ∀ p : Prop, p
def holNot (p : Prop) : Prop := p → holF
def holImp (p q : Prop) : Prop := p → q
def holAnd (p q : Prop) : Prop := ∀ r : Prop, (p → q → r) → r
def holOr (p q : Prop) : Prop := ∀ r : Prop, (p → r) → (q → r) → r
def holAll (α : Type) (P : α → Prop) : Prop := ∀ x : α, P x
def holEx (α : Type) (P : α → Prop) : Prop := ∀ r : Prop, (∀ x : α, P x → r) → r

/-! ## The arguments -/

section
variable (E : (α : Type) → α → α → Prop)
  (rf : ∀ (α : Type) (a : α), E α a a)
  (mp : ∀ P Q : Prop, E Prop P Q → P → Q)
  (cg : ∀ (α β : Type) (f g : α → β) (x y : α), E (α → β) f g → E α x y → E β (f x) (g y))
  (fx : ∀ (α β : Type) (f g : α → β), (∀ x : α, E β (f x) (g x)) → E (α → β) f g)
  (px : ∀ P Q : Prop, (P → Q) → (Q → P) → E Prop P Q)
  (ch : (α : Type) → α → (α → Prop) → α)
  (cs : ∀ (α : Type) (a : α) (P : α → Prop) (x : α), P x → P (ch α a P))
include E rf mp cg fx px ch cs

theorem sym (α : Type) (a b : α) (h : E α a b) : E α b a :=
  mp (E α a a) (E α b a) (cg α Prop (fun z => E α z a) (fun z => E α z a) a b (rf (α → Prop) (fun z => E α z a)) h) (rf α a)

/-- Two functions that agree at every two arguments. -/
theorem ext2 (α β γ : Type) (f g : α → β → γ) (h : ∀ (x : α) (y : β), E γ (f x y) (g x y)) : E (α → β → γ) f g :=
  fx α (β → γ) f g (fun x => fx β γ (f x) (g x) (h x))

theorem truth (p : Prop) (h : p) : E Prop p holT := px p holT (fun _ _ a => a) (fun _ => h)

/-- Excluded middle: choose from the two predicates `x = T ∨ p` and `x = F ∨ p`. -/
theorem em (p : Prop) : holOr p (holNot p) :=
  let U : Prop → Prop := fun x => holOr (E Prop x holT) p
  let V : Prop → Prop := fun x => holOr (E Prop x holF) p
  let u : Prop := ch Prop holT U
  let v : Prop := ch Prop holT V
  have hu : U u := cs Prop holT U holT (fun _ a _ => a (rf Prop holT))
  have hv : V v := cs Prop holT V holF (fun _ a _ => a (rf Prop holF))
  fun r yes no =>
    hu r (fun eu =>
      hv r (fun ev =>
        no (fun hp =>
          have eUV : E (Prop → Prop) U V :=
            fx Prop Prop U V (fun x => px (U x) (V x) (fun _ _ _ b => b hp) (fun _ _ _ b => b hp))
          have e : E Prop u v := cg (Prop → Prop) Prop (ch Prop holT) (ch Prop holT) U V (rf ((Prop → Prop) → Prop) (ch Prop holT)) eUV
          mp v holF ev (mp u v e (mp holT u (sym E rf mp cg fx px ch cs Prop u holT eu) (fun _ a => a)))))
        yes)
      yes

/-! ## The axioms, in the order of `HolBase.axioms`

Each is about two types and an element of the first, whether it uses them or not. -/

theorem ax0 (A B : Type) (_ : A) : holT := fun _ a => a

theorem ax1 (A B : Type) (_ : A) : E (Prop → Prop → Prop) holImp (fun p q => E Prop (holAnd p q) p) :=
  ext2 E rf mp cg fx px ch cs Prop Prop Prop holImp (fun p q => E Prop (holAnd p q) p) (fun p q =>
    px (holImp p q) (E Prop (holAnd p q) p)
      (fun h => px (holAnd p q) p (fun a => a p (fun x _ => x)) (fun x _ k => k x (h x)))
      (fun e x => mp p (holAnd p q) (sym E rf mp cg fx px ch cs Prop (holAnd p q) p e) x q (fun _ y => y)))

theorem ax2 (A B : Type) (_ : A) : E ((A → Prop) → Prop) (holAll A) (fun P => E (A → Prop) P (fun _ => holT)) :=
  fx (A → Prop) Prop (holAll A) (fun P => E (A → Prop) P (fun _ => holT)) (fun P =>
    px (holAll A P) (E (A → Prop) P (fun _ => holT))
      (fun h => fx A Prop P (fun _ => holT) (fun x => truth E rf mp cg fx px ch cs (P x) (h x)))
      (fun e x => mp holT (P x)
        (sym E rf mp cg fx px ch cs Prop (P x) holT (cg A Prop P (fun _ => holT) x x e (rf A x))) (fun _ a => a)))

theorem ax3 (A B : Type) (_ : A) : E (Prop → Prop → Prop) holAnd
    (fun p q => E ((Prop → Prop → Prop) → Prop) (fun f => f p q) (fun f => f holT holT)) :=
  ext2 E rf mp cg fx px ch cs Prop Prop Prop holAnd
    (fun p q => E ((Prop → Prop → Prop) → Prop) (fun f => f p q) (fun f => f holT holT)) (fun p q =>
      px (holAnd p q) (E ((Prop → Prop → Prop) → Prop) (fun f => f p q) (fun f => f holT holT))
        (fun h => fx (Prop → Prop → Prop) Prop (fun f => f p q) (fun f => f holT holT) (fun f =>
          cg Prop Prop (f p) (f holT) q holT
            (cg Prop (Prop → Prop) f f p holT (rf (Prop → Prop → Prop) f) (truth E rf mp cg fx px ch cs p (h p (fun a _ => a))))
            (truth E rf mp cg fx px ch cs q (h q (fun _ b => b)))))
        (fun e =>
          have at_ : ∀ f : Prop → Prop → Prop, f holT holT → f p q := fun f =>
            mp (f holT holT) (f p q) (sym E rf mp cg fx px ch cs Prop (f p q) (f holT holT)
              (cg (Prop → Prop → Prop) Prop (fun f => f p q) (fun f => f holT holT) f f e (rf (Prop → Prop → Prop) f)))
          fun _ k => k (at_ (fun a _ => a) (fun _ a => a)) (at_ (fun _ b => b) (fun _ a => a))))

theorem ax4 (A B : Type) (_ : A) : holAll (A → B) (fun f => holAll (A → B) (fun g =>
    E Prop (E (A → B) f g) (holAll A (fun x => E B (f x) (g x))))) :=
  fun f g => px (E (A → B) f g) (holAll A (fun x => E B (f x) (g x)))
    (fun e x => cg A B f g x x e (rf A x)) (fun h => fx A B f g h)

theorem ax5 (A B : Type) (_ : A) : E ((A → Prop) → Prop) (holEx A)
    (fun P => holAll Prop (fun q => holImp (holAll A (fun x => holImp (P x) q)) q)) :=
  rf ((A → Prop) → Prop) (holEx A)

theorem ax6 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (E Prop holF t) (holNot t)) :=
  fun t => px (E Prop holF t) (holNot t)
    (fun e h => mp t holF (sym E rf mp cg fx px ch cs Prop holF t e) h)
    (fun n => px holF t (fun f => f t) n)

theorem ax7 (A B : Type) (_ : A) : holAll (A → Prop) (fun P =>
    E Prop (holNot (holEx A (fun x => P x))) (holAll A (fun x => holNot (P x)))) :=
  fun P => px (holNot (holEx A (fun x => P x))) (holAll A (fun x => holNot (P x)))
    (fun n x h => n (fun _ k => k x h)) (fun h e => e holF h)

theorem ax8 (A B : Type) (_ : A) : holAll A (fun x => holAll A (fun y => E Prop (E A x y) (E A y x))) :=
  fun x y => px (E A x y) (E A y x) (sym E rf mp cg fx px ch cs A x y) (sym E rf mp cg fx px ch cs A y x)

theorem ax9 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (E Prop holT t) t) :=
  fun t => px (E Prop holT t) t (fun e => mp holT t e (fun _ a => a))
    (fun h => px holT t (fun _ => h) (fun _ _ a => a))

theorem ax10 (A B : Type) (a : A) : holAll (A → Prop) (fun P => holAll A (fun x => holImp (P x) (P (ch A a P)))) :=
  fun P x h => cs A a P x h

theorem ax11 (A B : Type) (_ : A) : holAll Prop (fun t => holOr (E Prop t holT) (E Prop t holF)) :=
  fun t => em E rf mp cg fx px ch cs t (holOr (E Prop t holT) (E Prop t holF))
    (fun h _ l _ => l (truth E rf mp cg fx px ch cs t h))
    (fun n _ _ r => r (px t holF n (fun f => f t)))

theorem ax12 (A B : Type) (_ : A) : E (Prop → Prop → Prop) holOr (fun p q =>
    holAll Prop (fun t => holImp (holImp p t) (holImp (holImp q t) t))) :=
  rf (Prop → Prop → Prop) holOr

/-! ## The axioms of `prove_base_assums`

What the next article of HOL4's root takes from `bool` beside the axioms above: currying, and six equations about `T`, `F`, `⇒` and `=`. -/

theorem ax13 (A B : Type) (_ : A) : holAll Prop (fun t1 => holAll Prop (fun t2 => holAll Prop (fun t3 =>
    E Prop (holImp t1 (holImp t2 t3)) (holImp (holAnd t1 t2) t3)))) :=
  fun t1 t2 t3 => px (holImp t1 (holImp t2 t3)) (holImp (holAnd t1 t2) t3)
    (fun h a => h (a t1 (fun x _ => x)) (a t2 (fun _ y => y))) (fun h x y => h (fun _ k => k x y))

theorem ax14 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (E Prop t holT) t) :=
  fun t => px (E Prop t holT) t (fun e => mp holT t (sym E rf mp cg fx px ch cs Prop t holT e) (fun _ a => a)) (truth E rf mp cg fx px ch cs t)

theorem ax15 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (E Prop t holF) (holNot t)) :=
  fun t => px (E Prop t holF) (holNot t) (fun e => mp t holF e) (fun n => px t holF n (fun f => f t))

theorem ax16 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (holImp holF t) holT) :=
  fun t => truth E rf mp cg fx px ch cs (holImp holF t) (fun f => f t)

theorem ax17 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (holImp t holF) (holNot t)) :=
  fun t => rf Prop (holNot t)

theorem ax18 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (holImp holT t) t) :=
  fun t => px (holImp holT t) t (fun h => h (fun _ a => a)) (fun h _ => h)

theorem ax19 (A B : Type) (_ : A) : holAll Prop (fun t => E Prop (holImp t holT) holT) :=
  fun t => truth E rf mp cg fx px ch cs (holImp t holT) (fun _ _ a => a)

end

/-! The arguments, for Lean's own equality and choice. -/


example : ∃ (ch : (α : Type) → α → (α → Prop) → α), ∀ (α : Type) (a : α) (P : α → Prop) (x : α), P x → P (ch α a P) :=
  ⟨fun _ a P => @Classical.epsilon _ ⟨a⟩ P, fun _ _ _ x h => Classical.epsilon_spec ⟨x, h⟩⟩

end PanZk.ZkHol.HolBaseSrc

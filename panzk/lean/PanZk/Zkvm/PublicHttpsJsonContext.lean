-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonSyntax

/-! # Canonical value slots in the parser stack -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


open PanZk.WitnessedCall (Bytes JObj JList JVal)

inductive FrameTag where
  | object | emptyArray | array
  deriving DecidableEq

abbrev Shape := List FrameTag

/-- The canonical prefix at a value slot. Object names and earlier
siblings are retained by the exact ordered serialization equations.
A relative base lets the same proof follow the captured value alone. -/
inductive Slot (base : Shape) : Shape → Bytes → Prop where
  | root : Slot base base []
  | member {ks p q put} (parent : Slot base ks p) (earlier : ObjectHole p q put)
      (key : Bytes) : Slot base (.object :: ks) (q ++ memberBytes key)
  | first {ks p} (parent : Slot base ks p) : Slot base (.emptyArray :: ks) (p ++ [91])
  | later {ks p q put} (parent : Slot base ks p) (earlier : ArrayHole p q put) :
      Slot base (.array :: ks) q

theorem Slot.extendsBase {base ks : Shape} {q : Bytes} (h : Slot base ks q) :
    base.length ≤ ks.length := by
  induction h <;> simp_all <;> omega

theorem Slot.atBase {base ks : Shape} {q : Bytes} (h : Slot base ks q)
    (le : ks.length ≤ base.length) : ks = base ∧ q = [] := by
  cases h with
  | root => exact ⟨rfl,rfl⟩
  | member parent _ _ | first parent | later parent _ =>
    have h := parent.extendsBase; simp at le; omega

def isArray : FrameTag → Prop
  | .object => False
  | .emptyArray | .array => True

theorem isArray_iff_ne_object {t : FrameTag} : isArray t ↔ t ≠ .object := by
  cases t <;> simp [isArray]

/-- For either array tag, recover the exact context preceding this
element. A relative root cannot supply a parent outside its scope. -/
theorem Slot.arrayHole {base next : Shape} {t : FrameTag} {q : Bytes}
    (slot : Slot base (t :: next) q) (array : isArray t) (inside : t :: next ≠ base) :
    ∃ p put, Slot base next p ∧ ArrayHole p q put := by
  cases slot with
  | root => contradiction
  | member => exact (isArray_iff_ne_object.mp array rfl).elim
  | first parent => exact ⟨_, id, parent, ArrayHole.begin _⟩
  | later parent earlier => exact ⟨_, _, parent, earlier⟩

/-- The shape effect and the checks that authorize it. The comma in
an array changes the top tag to indicate a nonzero element index. -/
def StackMove (top : Word) (ks next : Shape) : Action → Prop
  | .obj => next = .object :: ks
  | .arr => next = .emptyArray :: ks
  | .emptyObj | .endObj => ks = .object :: next
  | .emptyArr => ks = .emptyArray :: next
  | .endArr => ∃ t, ks = t :: next ∧ isArray t
  | .comma =>
      (top = 1#64 ∧ next = ks ∧ ∃ rest, ks = .object :: rest) ∨
      (top = 2#64 ∧ ∃ t rest, ks = t :: rest ∧ isArray t ∧ next = .array :: rest)
  | _ => next = ks

theorem StackMove.stationary {top : Word} {ks next : Shape} {a : Action}
    (h : StackMove top ks next a) (push : a.push = false)
    (pop : a.pop = false) (comma : a ≠ .comma) : next = ks := by
  cases a <;> first | contradiction | exact h

-- After an array comma the bumped frame cannot authorize an empty close.
example {top head : Word} {ks next tail : Shape}
    (comma : StackMove top ks next .comma) : ¬ StackMove head next tail .emptyArr := by
  intro close
  change next = .emptyArray :: tail at close
  rcases comma with ⟨_, rfl, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> cases close

#assert_std_axioms isArray_iff_ne_object Slot.arrayHole
#print axioms isArray_iff_ne_object
#print axioms Slot.arrayHole
#assert_std_axioms Slot.extendsBase Slot.atBase StackMove.stationary
#print axioms Slot.extendsBase
#print axioms Slot.atBase
#print axioms StackMove.stationary
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json

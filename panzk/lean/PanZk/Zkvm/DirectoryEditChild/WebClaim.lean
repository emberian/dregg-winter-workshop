-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Trees

/-! In the uninstalled web variant, only a registration, forced enqueue or drain
of mode 3 substitutes a web proof for directory signature authorization. A zero
debt is reserved for ordinary edits. The edit receiver binds this debt to its
fact. The account leg is responsible for calling the receiver named by policy. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node)

set_option autoImplicit false

/-- Append one block only in the web variant. The choice is made at compilation. -/
def webTail {α : Type} (web : Bool) (x : α) : List α := if web then [x] else []

theorem webTail_map {α β : Type} (web : Bool) (f : α → β) (x : α) :
    (webTail web x).map f = webTail web (f x) := by cases web <;> rfl

theorem webTail_lt {web : Bool} {x : DW} {n : Nat} (hx : x.Lt n) :
    ∀ y ∈ webTail web x, y.Lt n := by
  cases web <;> simp [webTail, hx]

/-- Cells 1288 through 1291 precede the shifted signature arenas. The current
book leaves those cells entirely to the arenas and performs no extra reads. -/
def webInputsM (web : Bool) (zero : Wire) : SemM (DW × DW) := do
  if web then
    let xs ← cellsM (← constW 1288#64) 4
    let w := fun i => xs.getD i zero
    return (dwFrom w 0, dwFrom w 4)
  else
    let z : DW := ⟨zero, zero, zero, zero⟩
    return (z, z)

def webRegistration (web : Bool) (op mode : Word) : Bool :=
  web && decide (op.toNat < 3) && decide (mode = 3#64)

/-- Only the internal signature checker sees the idle opcode. Statement, queue,
lease, and edit-fact checks use the original opcode. -/
def authOp (web : Bool) (op mode : Word) : Word :=
  if webRegistration web op mode then 4#64 else op

def webBlocks (H : Comp) (name stmt : D50) (identity : Dg) : List Dg :=
  [commitD50 H name, commitD50 H stmt, identity]

def Asked50 (Q : Asked) (x : D50) : Prop :=
  Q ⟨x.a, x.b, x.c, x.d⟩ ⟨x.e, x.f, x.g, 0#64⟩

structure WebDebt (H : Comp) (Q : Asked) (web : Bool) (op mode : Word)
    (name stmt : D50) (identity due : Dg) : Prop where
  webClaim : webRegistration web op mode = true →
    due ≠ Dg.zero ∧ due = chain H (webBlocks H name stmt identity) ∧
    ChainIn H Q Dg.zero (webBlocks H name stmt identity) ∧ Asked50 Q name ∧ Asked50 Q stmt
  ordinary : webRegistration web op mode = false → due = Dg.zero

def webDebtM (web : Bool) (op mode : Wire) (name stmt : Node) (identity : DW)
    (zero : Wire) : SemM (Wire × DW) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  if web then
    let three ← constW 3#64
    let active ← andW (← ltW op three) (← eqW mode three)
    let sigOp ← muxW active (← constW 4#64) op
    let nameC ← commitD50M name zero
    let stmtC ← commitD50M stmt zero
    let claim ← chainM z [nameC, stmtC, identity]
    requireWhenM active (← ~w (← eqD claim z))
    return (sigOp, ← muxD active claim z)
  else
    return (op, z)

section
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked}

theorem webInputsM_bwp (web : Bool) {zero : Wire} (hz : zero.id < n) :
    SemBWP mem sponge C V g true n es (webInputsM web zero)
      (fun x m _ => n ≤ m ∧ x.1.Lt m ∧ x.2.Lt m) := by
  cases web
  · exact .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨hz, hz, hz, hz⟩, ⟨hz, hz, hz, hz⟩⟩
  · simp only [webInputsM, ↓reduceIte]
    bstep p hp
    refine (cellsM_bwp 4 (by omega)).step ?_
    intro xs m _ _ ⟨_, _, hxs⟩
    have h (i : Nat) : (xs.getD i zero).id < m := by
      rw [List.getD_eq_getElem?_getD]
      cases e : xs[i]? with
      | none => simp only [Option.getD_none]; omega
      | some w => exact hxs w (List.mem_of_getElem? e)
    exact .pure fun _ _ _ => ⟨by omega, ⟨h 0, h 1, h 2, h 3⟩, ⟨h 4, h 5, h 6, h 7⟩⟩

theorem webDebtM_bwp (web : Bool) (hs : IsComp H Q sponge)
    {op mode zero : Wire} {name stmt : Node} {identity : DW}
    (ho : op.id < n) (hm : mode.id < n) (hn : name.Lt n) (ht : stmt.Lt n)
    (hi : identity.Lt n) (hz : zero.id < n) (ez : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (webDebtM web op mode name stmt identity zero)
      (fun x m _ => n ≤ m ∧ x.1.id < m ∧ x.2.Lt m ∧
        V x.1.id = authOp web (V op.id) (V mode.id) ∧
        WebDebt H Q web (V op.id) (V mode.id) (name.val V) (stmt.val V) (identity.v V) (x.2.v V)) := by
  have zV : (⟨zero,zero,zero,zero⟩ : DW).v V = Dg.zero := Dg.ext ez ez ez ez
  have zLt : (⟨zero,zero,zero,zero⟩ : DW).Lt n := ⟨hz, hz, hz, hz⟩
  cases web
  · refine .pure fun _ _ _ => ⟨Nat.le_refl _, ho, zLt, ?_, ?_, fun _ => zV⟩
    · simp [authOp, webRegistration]
    · simp [webRegistration]
  · simp only [webDebtM, ↓reduceIte]
    bstep three hthree
    bstep reg hreg
    bstep mode3 hm3
    bstep active ha
    bstep four hfour
    bstep sigOp hsig
    have flag : (V active.id).getLsbD 0 = webRegistration true (V op.id) (V mode.id) := by
      rw [ha, BitVec.getLsbD_and, hreg, hm3, hthree, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
      simp [webRegistration]
    refine (commitD50M_bwp hs (hn.mono (by omega)) (by omega) ez).step ?_
    intro nc _ _ _ ⟨_, bnc, enc, qn⟩
    refine (commitD50M_bwp hs (ht.mono (by omega)) (by omega) ez).step ?_
    intro sc _ _ _ ⟨_, bsc, esc, qs⟩
    refine (chainM_bwp hs _ (zLt.mono (by omega)) (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact bnc.mono (by omega)
      · exact bsc
      · exact hi.mono (by omega))).step ?_
    intro claim _ _ _ ⟨_, bc, ec⟩
    refine (eqD_bwp bc (zLt.mono (by omega))).step ?_
    intro eqz _ _ _ ⟨_, _, heq⟩
    bstep nz hnz
    refine (requireWhenM_bwp (by omega) (by omega)).step ?_
    intro _ _ _ _ ⟨_, required⟩
    refine (muxD_bwp (by omega) (bc.mono (by omega)) (zLt.mono (by omega))).step ?_
    intro due _ _ _ ⟨_, bd, ed⟩
    have c := ec rfl
    simp only [List.map_cons, List.map_nil, enc, esc, zV] at c
    rw [flag, zV] at ed
    rw [flag, hnz, BitVec.getLsbD_not, heq, zV] at required
    refine .pure fun _ _ _ => ⟨by omega, by dsimp only; omega, bd, ?_, ?_, ?_⟩
    · dsimp only [authOp]
      rw [hsig, hfour, flag]
    · intro on
      rw [if_pos on] at ed
      refine ⟨?_, ed.trans c.1, c.2, qn, qs⟩
      intro h
      have bad := required on
      rw [ed.symm, h] at bad
      simp at bad
    · intro off
      rw [off] at ed
      exact ed

end

#assert_std_axioms webInputsM_bwp webDebtM_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryEditChild

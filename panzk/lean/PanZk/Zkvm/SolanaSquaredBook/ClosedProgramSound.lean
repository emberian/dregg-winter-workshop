-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramRules

/-!
# A program's lane does what the machine does

* `compileTm_bwp`: the wires of a compiled term are the term's value (`Tm.eval`), under the book's reading of the symbols, on the tapes in the heap and at the
  registers that the wires of the `set`s before it are.
* `compileFm_bwp`: a compiled formula's mask, set, says that the formula holds (`Fm.check`).
* `compileCode_bwp`: a compiled program that ran to its end passed (`Code.go`), and left the registers its wires are.

They hold over any contracts of the calls that give a signature's lane what `SigRule` says (`ClosedProgramLane.sigM_bwp`, for the closed book's).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.ZkLean.AgileVerifier (Tm Fm Code bitsVal zerosC pushC loopGo)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- The registers that the wires of the `set`s are, the most recent first. -/
def regsOf (V : Nat → Word) (regs : List DW) : Nat → Nat := fun r =>
  match regs[r]? with
  | some x => (x.v V).nat
  | none => 0

theorem regsOf_nil (V : Nat → Word) : regsOf V [] = zerosC := by
  funext r
  rfl

theorem regsOf_cons (V : Nat → Word) (x : DW) (regs : List DW) : regsOf V (x :: regs) = pushC (x.v V).nat (regsOf V regs) := by
  funext r
  cases r <;> rfl

/-- A register's wires: those of its `set`, or zero past the last. -/
theorem reg_val {e : PEnv} {V : Nat → Word} {n : Nat} (he : e.Ok V n) {regs : List DW} (hr : ∀ x ∈ regs, x.Lt n) (r : Nat) :
    (regs.getD r e.z).Lt n ∧ ((regs.getD r e.z).v V).nat = regsOf V regs r := by
  rw [List.getD_eq_getElem?_getD]
  unfold regsOf
  cases h : regs[r]? with
  | none =>
    refine ⟨he.z.1, ?_⟩
    rw [Option.getD_none, he.z.2]
    exact nat_zero
  | some x => exact ⟨hr x (List.mem_of_getElem? h), rfl⟩

/-- The book's reading of a signature that there is. -/
theorem sg_val {k m r s : Nat} (h : ∃ s path, SigOk H Q (cellOf k) (r % 2 ^ 64) (cellOf m) s path) : (bookInterp H Q).sg k m r s = 1 := by
  unfold bookInterp
  exact ite_eq_left h

/-- What the calls of a lane give of a signature: the lane goes on with one, and what it read is a signature. -/
def SigRule (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop) (V : Nat → Word) (e : PEnv) : Prop :=
  ∀ (k : Nat) (key m r : DW) (n : Nat) (es : ESt) (g : W .mask) (gVal : Bool), e.Ok V n → key.Lt n → m.Lt n → r.Lt n →
    SemBWP mem sponge CallOk V g gVal n es (sigM e k key m r) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → (o.v V).nat = 1 ∧ ∃ s path, SigOk H Q (key.v V) (V r.a.id).toNat (m.v V) s path))

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}

/-- **A compiled term is the term.** -/
theorem compileTm_bwp (hs : IsComp H Q sponge) (e : PEnv) (hsig : SigRule H Q mem sponge CallOk V e) : ∀ (t : Tm) (regs : List DW) (k : Nat) {n : Nat} {es : ESt} {g : W .mask} {gVal : Bool},
    e.Ok V n → (∀ x ∈ regs, x.Lt n) →
    SemBWP mem sponge CallOk V g gVal n es (compileTm e regs t k) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → (o.v V).nat = t.eval (bookInterp H Q) (tpOf mem (V e.tb.id)) (regsOf V regs))) := by
  intro t
  induction t with
  | lit b =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    exact litM_bwp b
  | reg r =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, (reg_val he hr r).1, fun _ => (reg_val he hr r).2⟩
  | rd a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (rdM_bwp (he.mono (by omega)) (hx.mono l₂) hy).weaken ?_
    intro o n₃ _ _ ⟨l₃, ho, vo⟩
    refine ⟨by omega, ho, fun q => ?_⟩
    show _ = tpOf mem (V e.tb.id) (a.eval _ _ _) (b.eval _ _ _)
    rw [vo q, vx q, vy q]
  | hash a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (hashD_bwp hs (hx.mono l₂) hy).weaken ?_
    intro o n₃ _ _ ⟨l₃, ho, vo⟩
    refine ⟨by omega, ho, fun q => ?_⟩
    show _ = bookH H Q (a.eval _ _ _) (b.eval _ _ _)
    rw [← vx q, ← vy q, bookH_cell (vo q).2, (vo q).1]
  | add a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (add256M_bwp (he.mono (by omega)) (hx.mono l₂) hy).weaken ?_
    intro o n₃ _ _ ⟨l₃, ho, vo⟩
    refine ⟨by omega, ho, fun q => ?_⟩
    show _ = a.eval _ _ _ + b.eval _ _ _
    rw [vo q, vx q, vy q]
  | mul a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine trapM_bwp.step ?_
    intro _ n₃ _ _ ⟨l₃, no⟩
    exact .pure fun _ _ _ => ⟨by omega, (he.mono (by omega)).z.1, fun q => (no q).elim⟩
  | op c a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (aluM_bwp (he.mono (by omega)) (bitsVal c) (hx.mono l₂) hy).weaken ?_
    intro o n₃ _ _ ⟨l₃, ho, vo⟩
    refine ⟨by omega, ho, fun q => ?_⟩
    show _ = PanZk.ZkLean.AgileVerifier.alu64 (bitsVal c) (a.eval _ _ _) (b.eval _ _ _)
    rw [vo q, vx q, vy q]
  | sig a b c d iha ihb ihc ihd =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (ihc regs _ (he.mono (by omega)) fun r m => (hr r m).mono (by omega)).step ?_
    intro z n₃ _ _ ⟨l₃, hz, vz⟩
    refine (ihd regs _ (he.mono (by omega)) fun r m => (hr r m).mono (by omega)).step ?_
    intro _ n₄ _ _ ⟨l₄, _, _⟩
    refine (hsig _ x y z n₄ _ g gVal (he.mono (by omega)) (hx.mono (by omega)) (hy.mono (by omega)) (hz.mono l₄)).weaken ?_
    intro o n₅ _ _ ⟨l₅, ho, vo⟩
    refine ⟨by omega, ho, fun q => ?_⟩
    obtain ⟨v1, s, path, ok⟩ := vo q
    show _ = (bookInterp H Q).sg (a.eval _ _ _) (b.eval _ _ _) (c.eval _ _ _) (d.eval _ _ _)
    rw [v1, ← vx q, ← vy q, ← vz q]
    refine (sg_val ⟨s, path, ?_⟩).symm
    rw [cellOf_nat, cellOf_nat, ← nat_low]
    exact ok
  | ext j =>
    intro regs k n es g gVal he hr
    rw [compileTm]
    refine .pure fun _ _ _ => ⟨Nat.le_refl _, he.z.1, fun _ => ?_⟩
    rw [he.z.2]
    exact nat_zero

/-- **A compiled formula that is set holds.** -/
theorem compileFm_bwp (hs : IsComp H Q sponge) (e : PEnv) (hsig : SigRule H Q mem sponge CallOk V e) : ∀ (f : Fm) (regs : List DW) (k : Nat) {n : Nat} {es : ESt} {g : W .mask} {gVal : Bool},
    e.Ok V n → (∀ x ∈ regs, x.Lt n) →
    SemBWP mem sponge CallOk V g gVal n es (compileFm e regs f k) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → (V o.id).getLsbD 0 = true → f.check (bookInterp H Q) (tpOf mem (V e.tb.id)) (regsOf V regs) = true)) := by
  intro f
  induction f with
  | tt =>
    intro regs k n es g gVal he hr
    rw [compileFm]
    refine (SemBWP.of_semWP wp_trueW).weaken ?_
    intro o n₁ _ _ ⟨l₁, ho, _, _⟩
    exact ⟨Nat.le_of_lt l₁, ho, fun _ _ => rfl⟩
  | eq a b =>
    intro regs k n es g gVal he hr
    rw [compileFm]
    refine (compileTm_bwp hs e hsig a regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (compileTm_bwp hs e hsig b regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (eqD_bwp (hx.mono l₂) hy).weaken ?_
    intro o n₃ _ _ ⟨l₃, ho, vo⟩
    refine ⟨by omega, ho, fun q s => ?_⟩
    rw [vo] at s
    show (a.eval _ _ _ == b.eval _ _ _) = true
    rw [beq_iff_eq, ← vx q, ← vy q]
    exact congrArg Dg.nat (of_decide_eq_true s)
  | and a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileFm]
    refine (iha regs _ he hr).step ?_
    intro x n₁ _ _ ⟨l₁, hx, vx⟩
    refine (ihb regs _ (he.mono l₁) fun r m => (hr r m).mono l₁).step ?_
    intro y n₂ _ _ ⟨l₂, hy, vy⟩
    refine (SemBWP.of_semWP (wp_andW (by omega) hy)).weaken ?_
    intro o n₃ _ _ ⟨l₃, ho, _, vo⟩
    refine ⟨by omega, ho, fun q s => ?_⟩
    rw [vo, BitVec.getLsbD_and, Bool.and_eq_true] at s
    show (a.check _ _ _ && b.check _ _ _) = true
    rw [vx q s.1, vy q s.2, Bool.and_self]
  | or a b iha ihb =>
    intro regs k n es g gVal he hr
    rw [compileFm]
    refine (hintM_bwp he _).step ?_
    intro ⟨c, c'⟩ n₁ _ _ ⟨l₁, hc, _⟩
    dsimp only at hc ⊢
    refine (SemBWP.of_semWP (wp_bit0W hc)).step ?_
    intro l n₂ _ _ ⟨l₂, hl, _, _⟩
    refine bwp_withGuard_bind hl fun g₁ n₃ _ l₃ _ => ?_
    refine (iha regs _ (he.mono (by omega)) fun r m => (hr r m).mono (by omega)).weaken ?_
    intro x n₄ _ _ ⟨l₄, hx, vx⟩
    refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
    intro r n₅ _ _ ⟨l₅, hr', _, vr⟩
    refine bwp_withGuard_bind hr' fun g₂ n₆ _ l₆ _ => ?_
    refine (ihb regs _ (he.mono (by omega)) fun r m => (hr r m).mono (by omega)).weaken ?_
    intro y n₇ _ _ ⟨l₇, hy, vy⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hy)).weaken ?_
    intro o n₈ _ _ ⟨l₈, ho, _, vo⟩
    refine ⟨by omega, ho, fun q s => ?_⟩
    show (a.check _ _ _ || b.check _ _ _) = true
    rw [Bool.or_eq_true]
    cases on : (V l.id).getLsbD 0 with
    | true =>
      rw [vo, on, ite_eq_left rfl] at s
      exact .inl (vx (by rw [q, on, Bool.and_self]) s)
    | false =>
      rw [vo, on, ite_eq_right Bool.false_ne_true] at s
      refine .inr (vy ?_ s)
      rw [q, vr, BitVec.getLsbD_not, on] <;> rfl

/-- A loop of a body that does what `go` does is `loopGo` of it. -/
theorem loopM_bwp {e : PEnv} {g : W .mask} {gVal : Bool} {body : List DW → Nat → SemM (List DW)} {go : (Nat → Nat) → Bool × (Nat → Nat)} (h : Nat)
    (hb : ∀ (regs : List DW) (k n : Nat) (es : ESt), e.Ok V n → (∀ x ∈ regs, x.Lt n) →
      SemBWP mem sponge CallOk V g gVal n es (body regs k) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.Lt n') ∧
        (gVal = true → (go (regsOf V regs)).1 = true ∧ (go (regsOf V regs)).2 = regsOf V o))) :
    ∀ (m : Nat) (regs : List DW) (k n : Nat) (es : ESt), e.Ok V n → (∀ x ∈ regs, x.Lt n) →
      SemBWP mem sponge CallOk V g gVal n es (loopM body h m regs k) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.Lt n') ∧
        (gVal = true → (loopGo go m (regsOf V regs)).1 = true ∧ (loopGo go m (regsOf V regs)).2 = regsOf V o)) := by
  intro m
  induction m with
  | zero =>
    intro regs k n es he hr
    rw [loopM]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hr, fun _ => ⟨rfl, rfl⟩⟩
  | succ m ih =>
    intro regs k n es he hr
    rw [loopM]
    refine (hb regs k n es he hr).step ?_
    intro r n₁ _ _ ⟨l₁, h₁, v₁⟩
    refine (ih r _ n₁ _ (he.mono l₁) h₁).weaken ?_
    intro o n₂ _ _ ⟨l₂, h₂, v₂⟩
    refine ⟨by omega, h₂, fun q => ?_⟩
    obtain ⟨p₁, s₁⟩ := v₁ q
    obtain ⟨p₂, s₂⟩ := v₂ q
    rw [← s₁] at p₂ s₂
    have p := Bool.and_eq_true_iff.2 ⟨p₁, p₂⟩
    exact ⟨p, s₂⟩

/-- **A compiled program that ran passed**, and its wires are the registers it leaves. -/
theorem compileCode_bwp (hs : IsComp H Q sponge) (e : PEnv) (hsig : SigRule H Q mem sponge CallOk V e) : ∀ (c : Code) (regs : List DW) (k : Nat) {n : Nat} {es : ESt} {g : W .mask} {gVal : Bool},
    e.Ok V n → (∀ x ∈ regs, x.Lt n) →
    SemBWP mem sponge CallOk V g gVal n es (compileCode e c regs k) (fun o n' _ => n ≤ n' ∧ (∀ x ∈ o, x.Lt n') ∧
      (gVal = true → (c.go (bookInterp H Q) (tpOf mem (V e.tb.id)) (regsOf V regs)).1 = true ∧
        (c.go (bookInterp H Q) (tpOf mem (V e.tb.id)) (regsOf V regs)).2 = regsOf V o)) := by
  intro c
  induction c with
  | set t =>
    intro regs k n es g gVal he hr
    rw [compileCode]
    refine (compileTm_bwp hs e hsig t regs k he hr).step ?_
    intro o n₁ _ _ ⟨l₁, ho, vo⟩
    refine .pure fun _ _ _ => ⟨l₁, List.forall_mem_cons.2 ⟨ho, fun x m => (hr x m).mono l₁⟩, fun q => ⟨rfl, ?_⟩⟩
    show pushC (t.eval _ _ _) _ = _
    rw [regsOf_cons, vo q]
  | assert f =>
    intro regs k n es g gVal he hr
    rw [compileCode]
    refine (compileFm_bwp hs e hsig f regs k he hr).step ?_
    intro b n₁ _ _ ⟨l₁, hb, vb⟩
    refine (SemBWP.of_semWP (wp_requireW hb)).step ?_
    intro _ n₂ _ _ ⟨l₂, _, set⟩
    exact .pure fun _ _ _ => ⟨by omega, fun x m => (hr x m).mono (by omega), fun q => ⟨vb q (set q), rfl⟩⟩
  | seq c d ihc ihd =>
    intro regs k n es g gVal he hr
    rw [compileCode]
    refine (ihc regs k he hr).step ?_
    intro r n₁ _ _ ⟨l₁, h₁, v₁⟩
    refine (ihd r _ (he.mono l₁) h₁).weaken ?_
    intro o n₂ _ _ ⟨l₂, h₂, v₂⟩
    refine ⟨by omega, h₂, fun q => ?_⟩
    obtain ⟨p₁, s₁⟩ := v₁ q
    obtain ⟨p₂, s₂⟩ := v₂ q
    rw [← s₁] at p₂ s₂
    have p := Bool.and_eq_true_iff.2 ⟨p₁, p₂⟩
    exact ⟨p, s₂⟩
  | loop m c ih =>
    intro regs k n es g gVal he hr
    rw [compileCode]
    exact loopM_bwp (codeHints c) (fun regs k _ _ he hr => ih regs k he hr) (bitsVal m) regs k n es he hr

end

#assert_std_axioms regsOf_nil regsOf_cons reg_val sg_val compileTm_bwp compileFm_bwp loopM_bwp compileCode_bwp

end PanZk.Zkvm.SolanaSquared.Book

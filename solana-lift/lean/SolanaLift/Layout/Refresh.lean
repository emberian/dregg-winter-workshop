-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Sane

/-!
# The caller's regions after an invocation

Today's runtime sets the length and the right to write of some regions (`updateCallerRegion`), and at the end of the syscall gives each region its account's data (`pushAccounts`). `renewed`: what the loop over the caller's copies makes of a memory.
`push_eq`: with the push after it that is `refreshed`, if each region whose right to write changed was among them. `cells_apart`: where the caller keeps the lengths of two accounts are two places.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- `b₁` is `b` with some of the accounts' regions as the accounts are in `V`. -/
structure Renewed (instr : InstrInfo) (regions : Array RegionDesc) (V : TxnCtx) (b b₁ : Memory) : Prop where
  rest : b₁ = { b with input := b₁.input }
  size : b₁.input.size = b.input.size
  parts : ∀ (i : Nat) (r : InputRegion), b.input[i]? = some r → ∃ r₁, b₁.input[i]? = some r₁ ∧
    (r₁ = r ∨ ∃ d j, regions[i]? = some d ∧ d.account = some j ∧ r₁ = { r with writable := (V.canDataBeChanged instr j).isOk, data := (acctOf V instr j).data })

namespace Renewed
variable {instr : InstrInfo} {regions : Array RegionDesc} {V : TxnCtx} {b b₁ b₂ : Memory}

theorem refl (b : Memory) : Renewed instr regions V b b := ⟨rfl, rfl, fun _ r h => ⟨r, h, .inl rfl⟩⟩

theorem trans (h : Renewed instr regions V b b₁) (g : Renewed instr regions V b₁ b₂) : Renewed instr regions V b b₂ := by
  refine ⟨by rw [g.rest, h.rest], g.size.trans h.size, fun i r hr => ?_⟩
  obtain ⟨r1, h1, w1⟩ := h.parts i r hr
  obtain ⟨r2, h2, w2⟩ := g.parts i r1 h1
  refine ⟨r2, h2, ?_⟩
  rcases w2 with rfl | ⟨d, j, e1, e2, rfl⟩
  · exact w1
  · refine .inr ⟨d, j, e1, e2, ?_⟩
    rcases w1 with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl

/-- One region as its account is. -/
theorem one {k j : Nat} {d : RegionDesc} (hd : regions[k]? = some d) (ha : d.account = some j) :
    Renewed instr regions V b { b with input := b.input.modify k fun r => { r with writable := (V.canDataBeChanged instr j).isOk, data := (acctOf V instr j).data } } := by
  refine ⟨rfl, by simp, fun i r hr => ?_⟩
  simp only [Array.getElem?_modify, hr]
  by_cases c : k = i
  · subst c; exact ⟨_, by simp, .inr ⟨d, j, hd, ha, rfl⟩⟩
  · exact ⟨r, by simp [c], .inl rfl⟩

end Renewed

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {t : SysState}

/-- One region gets what its account has. -/
theorem region_run (ix : t.ctx.instr = instr) (dep : t.ctx.isDeprecated = false) (v3 : t.ctx.features.active .account_data_direct_mapping = true) {V : TxnCtx} {b : Memory} {c j m : Nat} {ca : CallerAccount} {v : Account} (hj : j < instr.accounts.size)
    (ci : ca.indexInCaller = j) (note : (t.ctx.accMetas[j]?).bind (·.regionIdx) = some m) (hv : V.accounts[idxOf instr j]? = some v) :
    exec (Sys.updateCallerRegion ca) (at_ t c V b) = (.ok (), at_ t c V { b with input := b.input.modify (m + 1) fun r => { r with writable := (V.canDataBeChanged instr j).isOk, data := (acctOf V instr j).data } }) := by
  unfold Sys.updateCallerRegion
  rw [Cpi.Sim.run_bind, show exec Sys.getCtx (at_ t c V b) = (.ok { t.ctx with txn := V }, at_ t c V b) from rfl]
  have r0 : ¬ reservedFor false ca.origDataLen = 0 := by show ¬ ca.origDataLen + 10240 = 0; omega
  simp only [ix, ci, dep, note, r0, instrAcct_eq hj, hv, Option.map_some, v3, ite_true, ite_false, get_acct hv]
  rfl

/-- **The loop over the copies**: the regions of those that are named so are as their accounts. -/
theorem renewed (ix : t.ctx.instr = instr) (dep : t.ctx.isDeprecated = false) (v3 : t.ctx.features.active .account_data_direct_mapping = true) {V : TxnCtx} {c : Nat} (K : Known T₀ instr regions metas) :
    ∀ (xs : List (CallerAccount × Bool)) (b : Memory),
      (∀ x ∈ xs, ∃ j m h d v, j < instr.accounts.size ∧ x.1.indexInCaller = j ∧ Placed T₀ instr regions j m h d ∧ (t.ctx.accMetas[j]?).bind (·.regionIdx) = some m ∧ V.accounts[idxOf instr j]? = some v ∧ m + 1 < b.input.size) →
      ∃ b₁, exec (forIn xs PUnit.unit fun x _ => (if x.2 = true then Sys.updateCallerRegion x.1 else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ t c V b) = (.ok PUnit.unit, at_ t c V b₁) ∧
        Renewed instr regions V b b₁ ∧ ∀ x ∈ xs, x.2 = true → ∀ m h d (r : InputRegion), Placed T₀ instr regions x.1.indexInCaller m h d → b₁.input[m + 1]? = some r → r.writable = (V.canDataBeChanged instr x.1.indexInCaller).isOk
  | [], b, _ => ⟨b, rfl, .refl b, fun _ h => by cases h⟩
  | x :: xs, b, all => by
    obtain ⟨j, m, h, d, v, hj, ci, p, note, hv, hs⟩ := all x (List.mem_cons_self ..)
    -- The first of them.
    obtain ⟨b1, e1, R1, w1⟩ : ∃ b1, exec (if x.2 = true then Sys.updateCallerRegion x.1 else pure ()) (at_ t c V b) = (.ok (), at_ t c V b1) ∧ Renewed instr regions V b b1 ∧ (x.2 = true → ∀ r : InputRegion, b1.input[m + 1]? = some r → r.writable = (V.canDataBeChanged instr j).isOk) := by
      by_cases f : x.2 = true
      · rw [ite_eq_left f]
        refine ⟨_, region_run ix dep v3 hj ci note hv, .one p.data p.dataOf.2.1, fun _ r hr => ?_⟩
        simp only [Array.getElem?_modify, ite_true, Array.getElem?_eq_getElem hs, Option.map_some, Option.some.injEq] at hr
        rw [← hr]
      · rw [ite_eq_right f]; exact ⟨b, rfl, .refl b, fun h => absurd h f⟩
    obtain ⟨b2, e2, R2, w2⟩ := renewed ix dep v3 (c := c) (V := V) K xs b1 fun y hy => by
      obtain ⟨j, m, h, d, v, g1, g2, g3, g4, g5, g6⟩ := all y (List.mem_cons_of_mem _ hy)
      exact ⟨j, m, h, d, v, g1, g2, g3, g4, g5, by rw [R1.size]; exact g6⟩
    refine ⟨b2, ?_, R1.trans R2, fun y hy f m' h' d' r p' hr => ?_⟩
    · rw [List.forIn_cons, bind_assoc, exec_step e1]
      simp only [pure_bind]
      exact e2
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [ci] at p' ⊢
        obtain rfl : m' = m := by have := K.table.one _ _ _ _ j p'.data p.data p'.dataOf.2.1 p.dataOf.2.1; omega
        have hs1 : m' + 1 < b1.input.size := by rw [R1.size]; exact hs
        obtain ⟨r2, g1, g2⟩ := R2.parts _ _ (Array.getElem?_eq_getElem hs1)
        rw [hr] at g1; cases g1
        rcases g2 with rfl | ⟨d2, j2, q1, q2, rfl⟩
        · exact w1 f _ (Array.getElem?_eq_getElem hs1)
        · rw [p.data] at q1; cases q1
          rw [p.dataOf.2.1] at q2; cases q2; rfl
      · exact w2 y hy f m' h' d' r p' hr

/-- **Then each region gets its account's data.** -/
theorem push_eq (K : Known T₀ instr regions metas) {V : TxnCtx} {b b₁ : Memory} (R : Renewed instr regions V b b₁) (there : ∀ j, j < instr.accounts.size → Fresh instr j → ∃ v, V.accounts[idxOf instr j]? = some v)
    (right : ∀ j m h d (r : InputRegion), j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → b₁.input[m + 1]? = some r → r.writable = (V.canDataBeChanged instr j).isOk) :
    pushAccounts regions instr V b₁ = refreshed regions instr V b := by
  unfold pushAccounts refreshed
  rw [R.rest]
  simp only [Memory.mk.injEq, true_and, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_mapIdx]
  cases hr : b.input[i]? with
  | none =>
    have hn : b₁.input[i]? = none := Array.getElem?_eq_none (by rw [R.size]; exact Array.getElem?_eq_none_iff.1 hr)
    rw [hn]; rfl
  | some r =>
    obtain ⟨r1, h1, w⟩ := R.parts i r hr
    rw [h1]
    simp only [Option.map_some, Option.some.injEq]
    cases hd : regions[i]? with
    | none =>
      dsimp only
      rcases w with w | ⟨d, _, e, _⟩
      · exact w
      · rw [hd] at e; cases e
    | some d =>
      dsimp only
      cases ha : d.account with
      | none =>
        dsimp only
        rcases w with w | ⟨d', _, e, e', _⟩
        · exact w
        · rw [hd] at e; cases e; rw [ha] at e'; cases e'
      | some j =>
        dsimp only
        rcases K.table.of_ i d hd with y | ⟨j', m, h, hj, fj, e, p, -⟩
        · rw [y.2.1] at ha; cases ha
        · obtain rfl : j' = j := by have := p.dataOf.2.1; rw [ha] at this; exact (Option.some.inj this).symm
          subst e
          obtain ⟨v, hv⟩ := there j' hj fj
          have wr := right j' m h d r1 hj fj p h1
          rw [instrAcct_eq hj, hv]
          simp only [Option.map_some, p.dataOf.1, ite_true, wr, Bool.and_self, get_acct hv]
          rcases w with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl

end

/-- **Two words that are written, one behind the other**, are in two places. -/
theorem cells_apart {b : Memory} {c : MemCfg} (gaps : c.stackGaps = false) {va va' : Nat} (h : va + 8 ≤ va') (h' : va' < inputRegionStart.toNat) {l l' : Loc} (e : b.translate c (UInt64.ofNat va) 8 true = some l) (e' : b.translate c (UInt64.ofNat va') 8 true = some l') :
    l.region ≠ l'.region ∨ l.off + 8 ≤ l'.off := by
  have h' : va' < 17179869184 := h'
  have place : ∀ {v : Nat} {l : Loc}, v < 17179869184 → b.translate c (UInt64.ofNat v) 8 true = some l → (v / 2 ^ 32 = 2 ∧ l = ⟨.stack, v % 2 ^ 32⟩) ∨ (v / 2 ^ 32 = 3 ∧ l = ⟨.heap, v % 2 ^ 32⟩) := fun {v l} hv e => by
    have r4 : (UInt64.ofNat v >>> 32).toNat = v / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
      simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
      omega
    have o4 : (UInt64.ofNat v &&& 0xffffffff).toNat = v % 2 ^ 32 := by
      rw [UInt64.toNat_and, UInt64.toNat_ofNat', show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    unfold Memory.translate at e
    dsimp only at e
    rw [r4, o4, gaps] at e
    simp only [ite_true, Nat.zero_sub, Nat.reduceLeDiff, ite_false, Bool.false_eq_true] at e
    have lt : v / 2 ^ 32 < 4 := by omega
    generalize v / 2 ^ 32 = R at e lt
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) | (exfalso; omega)
  rcases place (by omega) e with ⟨r1, rfl⟩ | ⟨r1, rfl⟩ <;> rcases place h' e' with ⟨r2, rfl⟩ | ⟨r2, rfl⟩
  · right; dsimp only; omega
  · left; intro h; cases h
  · left; intro h; cases h
  · right; dsimp only; omega

#assert_std_axioms renewed push_eq cells_apart
end SolanaLift.Layout

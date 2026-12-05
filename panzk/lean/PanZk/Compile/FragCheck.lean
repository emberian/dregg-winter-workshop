import PanZk.Compile.Recognize

/-! # Deciding the hypotheses of the compiler's theorems

`FStmt.wfB` decides `FStmt.WF` (`FStmt.wfB_iff`). A statement read by `FStmt.ofCrep bound` has
every loop bound equal to `bound`, so it satisfies `FStmt.BoundsWord` when `bound` is a word
(`FStmt.boundsWord_ofCrep`) and `FStmt.Fits k` for every `k ≤ bound` (`FStmt.fits_ofCrep`). -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Compiler.PanCatenaWeld (W64)

set_option autoImplicit false

def FExp.wfB (L : Layout) : FExp → Bool
  | .const _ => true
  | .var i => decide (i < L.nvars)
  | .load a => a.wfB L
  | .op _ a b | .mul a b | .cmp _ a b => a.wfB L && b.wfB L
  | .shift _ a n => decide (n < 64) && a.wfB L

def FStmt.wfB (L : Layout) : FStmt → Bool
  | .skip => true
  | .assign i e => decide (i < L.nvars) && e.wfB L
  | .store a v => a.wfB L && v.wfB L
  | .seq a b => a.wfB L && b.wfB L
  | .ite c t e => c.wfB L && t.wfB L && e.wfB L
  | .while _ c b => c.wfB L && b.wfB L

theorem FExp.wfB_iff (L : Layout) : ∀ e : FExp, e.wfB L = true ↔ e.WF L
  | .const _ => by simp [FExp.wfB, FExp.WF]
  | .var i => by simp [FExp.wfB, FExp.WF]
  | .load a => by simp [FExp.wfB, FExp.WF, FExp.wfB_iff L a]
  | .op _ a b | .mul a b | .cmp _ a b => by
    simp [FExp.wfB, FExp.WF, FExp.wfB_iff L a, FExp.wfB_iff L b]
  | .shift _ a n => by simp [FExp.wfB, FExp.WF, FExp.wfB_iff L a]

theorem FStmt.wfB_iff (L : Layout) : ∀ p : FStmt, p.wfB L = true ↔ p.WF L
  | .skip => by simp [FStmt.wfB, FStmt.WF]
  | .assign i e => by simp [FStmt.wfB, FStmt.WF, FExp.wfB_iff]
  | .store a v => by simp [FStmt.wfB, FStmt.WF, FExp.wfB_iff]
  | .seq a b => by simp [FStmt.wfB, FStmt.WF, FStmt.wfB_iff L a, FStmt.wfB_iff L b]
  | .ite c t e => by
    simp [FStmt.wfB, FStmt.WF, FExp.wfB_iff, FStmt.wfB_iff L t, FStmt.wfB_iff L e, and_assoc]
  | .while _ c b => by simp [FStmt.wfB, FStmt.WF, FExp.wfB_iff, FStmt.wfB_iff L b]

/-- Every loop of a recognised statement has the bound it was read with. -/
def FStmt.AllBounds (n : Nat) : FStmt → Prop
  | .skip | .assign _ _ | .store _ _ => True
  | .seq a b => a.AllBounds n ∧ b.AllBounds n
  | .ite _ t e => t.AllBounds n ∧ e.AllBounds n
  | .while m _ b => m = n ∧ b.AllBounds n

theorem FStmt.allBounds_ofCrep (bound : Nat) :
    ∀ (p : Crep.Prog) (f : FStmt), FStmt.ofCrep bound p = some f → f.AllBounds bound
  | .Skip, f, h => by simp only [FStmt.ofCrep, Option.some.injEq] at h; subst h; trivial
  | .Assign i e, f, h => by
    simp only [FStmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', _, rfl⟩ := h
    trivial
  | .Store a v, f, h => by
    simp only [FStmt.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; trivial
  | .Seq a b, f, h => by
    simp only [FStmt.ofCrep] at h
    cases ha : FStmt.ofCrep bound a <;> cases hb : FStmt.ofCrep bound b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨FStmt.allBounds_ofCrep bound a _ ha, FStmt.allBounds_ofCrep bound b _ hb⟩
  | .If c t e, f, h => by
    simp only [FStmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : FStmt.ofCrep bound t <;>
      cases he : FStmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨FStmt.allBounds_ofCrep bound t _ ht, FStmt.allBounds_ofCrep bound e _ he⟩
  | .While c b, f, h => by
    simp only [FStmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb : FStmt.ofCrep bound b <;> rw [hc, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨rfl, FStmt.allBounds_ofCrep bound b _ hb⟩
  | .Dec _ _ _, _, h | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Break, _, h | .Continue, _, h | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h
  | .Raise _, _, h | .Return _, _, h | .ShMem _ _ _, _, h | .Tick, _, h => by
    simp [FStmt.ofCrep] at h

theorem FStmt.AllBounds.boundsWord {n : Nat} (hn : n < W64) :
    ∀ {p : FStmt}, p.AllBounds n → p.BoundsWord
  | .skip, _ | .assign _ _, _ | .store _ _, _ => trivial
  | .seq _ _, ⟨ha, hb⟩ => ⟨ha.boundsWord hn, hb.boundsWord hn⟩
  | .ite _ _ _, ⟨ht, he⟩ => ⟨ht.boundsWord hn, he.boundsWord hn⟩
  | .while _ _ _, ⟨rfl, hb⟩ => ⟨hn, hb.boundsWord hn⟩

theorem FStmt.AllBounds.fits {n k : Nat} (hk : k ≤ n) :
    ∀ {p : FStmt}, p.AllBounds n → p.Fits k
  | .skip, _ | .assign _ _, _ | .store _ _, _ => trivial
  | .seq _ _, ⟨ha, hb⟩ => ⟨ha.fits hk, hb.fits hk⟩
  | .ite _ _ _, ⟨ht, he⟩ => ⟨ht.fits hk, he.fits hk⟩
  | .while _ _ _, ⟨rfl, hb⟩ => ⟨hk, hb.fits hk⟩

theorem FStmt.boundsWord_ofCrep {bound : Nat} (hb : bound < W64) {p : Crep.Prog} {f : FStmt}
    (h : FStmt.ofCrep bound p = some f) : f.BoundsWord :=
  (FStmt.allBounds_ofCrep bound p f h).boundsWord hb

theorem FStmt.fits_ofCrep {bound k : Nat} (hk : k ≤ bound) {p : Crep.Prog} {f : FStmt}
    (h : FStmt.ofCrep bound p = some f) : f.Fits k :=
  (FStmt.allBounds_ofCrep bound p f h).fits hk

end PanZk.Compile

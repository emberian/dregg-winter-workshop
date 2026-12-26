-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymOk

/-!
# A traced path with its charges added up

`Tree.pack` adds consecutive charges of a linear tree into one, so that a path can be written down
and read. `Tree.ok_of_pack`: what holds along the packed path holds along the path.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- `.charge a` before `t`, where there is something to charge. -/
def Tree.after (a : Nat) (t : Tree) : Tree := if a = 0 then t else .charge a t

def Tree.pack : Nat → Tree → Tree
  | a, .charge n k => k.pack (a + n)
  | a, .sload key k => Tree.after a (.sload key (k.pack 0))
  | a, .sstore key v k => Tree.after a (.sstore key v (k.pack 0))
  | a, .log ts d k => Tree.after a (.log ts d (k.pack 0))
  | a, .branch c x y => Tree.after a (.branch c (x.pack 0) (y.pack 0))
  | a, .guard c d k => Tree.after a (.guard c d (k.pack 0))
  | a, .eff op args o k => Tree.after a (.eff op args o (k.pack 0))
  | a, .call op args ms i n l k => Tree.after a (.call op args ms i n l (k.pack 0))
  | a, t => Tree.after a t

theorem Tree.ok_after {Q : State → Nat → Bytes → Prop} {a : Nat} {t : Tree} {m : Nat} {env : Env} {r : Option Bytes}
    {st : State} {g : Nat} (h : (Tree.after a t).ok Q m env r st g) : a ≤ g ∧ t.ok Q m env r st (g - a) := by
  unfold Tree.after at h
  split at h
  · rename_i h0; subst h0; exact ⟨Nat.zero_le _, h⟩
  · exact h

theorem Tree.ordered_after {a m : Nat} {t : Tree} : (Tree.after a t).ordered m = t.ordered m := by
  unfold Tree.after; split <;> rfl

theorem Tree.ordered_pack (t : Tree) : ∀ (a m : Nat), (t.pack a).ordered m = t.ordered m := by
  induction t with
  | charge n k ih => intro a m; exact ih _ _
  | sload key k ih => intro a m; simp only [Tree.pack, Tree.ordered_after, Tree.ordered, ih]
  | sstore key v k ih => intro a m; simp only [Tree.pack, Tree.ordered_after, Tree.ordered, ih]
  | log ts d k ih => intro a m; simp only [Tree.pack, Tree.ordered_after, Tree.ordered, ih]
  | branch c x y ihx ihy => intro a m; simp only [Tree.pack, Tree.ordered_after, Tree.ordered, ihx, ihy]
  | guard c d k ih => intro a m; simp only [Tree.pack, Tree.ordered_after, Tree.ordered, ih]
  | eff op args o k ih =>
    intro a m
    simp only [Tree.pack, Tree.ordered_after]
    rcases o with _ | ⟨i, _ | ⟨j, o⟩⟩ <;> simp only [Tree.ordered, ih]
  | call op args ms i n l k ih =>
    intro a m
    simp only [Tree.pack, Tree.ordered_after]
    cases ms <;> simp only [Tree.ordered, ih]
  | _ => intro a m; exact Tree.ordered_after

private theorem ih0 {Q : State → Nat → Bytes → Prop} {k : Tree} (ih : ∀ (a m : Nat) (env : Env) (r : Option Bytes)
    (st : State) (g : Nat), (k.pack a).ok Q m env r st g → a ≤ g ∧ k.ok Q m env r st (g - a)) {m : Nat} {env : Env}
    {r : Option Bytes} {st : State} {g : Nat} (h : (k.pack 0).ok Q m env r st g) : k.ok Q m env r st g := by
  have := (ih _ _ _ _ _ _ h).2; rwa [Nat.sub_zero] at this

theorem Tree.ok_of_pack {Q : State → Nat → Bytes → Prop} (t : Tree) : ∀ (a m : Nat) (env : Env) (r : Option Bytes)
    (st : State) (g : Nat), (t.pack a).ok Q m env r st g → a ≤ g ∧ t.ok Q m env r st (g - a) := by
  induction t with
  | charge n k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ h
    exact ⟨by omega, by show n ≤ g - a; omega, by rw [Nat.sub_sub]; exact h2⟩
  | sload key k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2, h3⟩ := Tree.ok_after h
    exact ⟨h1, h2, ih0 ih h3⟩
  | sstore key v k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2, h3, h4⟩ := Tree.ok_after h
    exact ⟨h1, h2, h3, ih0 ih h4⟩
  | log ts d k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2, h3⟩ := Tree.ok_after h
    exact ⟨h1, h2, ih0 ih h3⟩
  | branch c x y ihx ihy =>
    intro a m env r st g h
    obtain ⟨h1, h2, h3⟩ := Tree.ok_after h
    exact ⟨h1, fun hc => ih0 ihy (h2 hc), fun hc => ih0 ihx (h3 hc)⟩
  | guard c d k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2⟩ := Tree.ok_after h
    refine ⟨h1, ?_⟩
    simp only [Tree.ok] at h2 ⊢
    split at h2
    · exact ih0 ih h2
    · exact ⟨h2.1, ih0 ih h2.2⟩
  | eff op args o k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2⟩ := Tree.ok_after h
    refine ⟨h1, ?_⟩
    simp only [Tree.ok] at h2 ⊢
    split at h2
    · exact ⟨h2.1, fun v hv => ih0 ih (h2.2 v hv)⟩
    · obtain ⟨h3, bs, h4, h5⟩ := h2; exact ⟨h3, bs, h4, ih0 ih h5⟩
    · exact ⟨h2.1, ih0 ih h2.2⟩
    · exact h2.elim
  | call op args ms i n l k ih =>
    intro a m env r st g h
    obtain ⟨h1, h2⟩ := Tree.ok_after h
    refine ⟨h1, ?_⟩
    simp only [Tree.ok] at h2 ⊢
    split at h2
    · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, need, used, st', q1, q2, q3, q4, q5⟩ := h2
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, need, used, st', q1, q2, q3, q4, ih0 ih q5⟩
    · exact h2.elim
  | _ => intro a m env r st g h; exact Tree.ok_after h

deriving instance DecidableEq for Tree

/-- `runs_of_trace` with the path packed. -/
theorem runs_of_path {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {ev : Steps} {fuel : Nat} {p : Tree}
    (hp : ((trace cfg getOp jumpOk ev fuel .entry).toOption.map (Tree.pack 0)) = some p) (ho : p.ordered 0 = true)
    {ctx : CallContext} (hc : Reads ctx.code getOp jumpOk) (hcfg : cfg.Holds ctx) (hu : Usual ctx.block.rules)
    {st st' : State} (rd : Nat → Bytes) {need used : Nat} {out : Bytes}
    (hok : ∀ g, need ≤ g → p.ok (fun st1 g1 o => st1 = st' ∧ o = out ∧ g ≤ g1 + used) 0 (startEnv ctx st rd) none st g) :
    Runs ctx st need used out st' := by
  cases ht : trace cfg getOp jumpOk ev fuel .entry with
  | error e => rw [ht] at hp; cases hp
  | ok t =>
    rw [ht] at hp
    simp only [Except.toOption, Option.map, Option.some.injEq] at hp
    subst hp
    exact runs_of_trace ht (by rw [← Tree.ordered_pack t 0 0]; exact ho) hc hcfg hu rd fun g hg =>
      (Tree.ok_of_pack t 0 _ _ _ _ _ (hok g hg)).2

#assert_std_axioms Tree.ordered_pack Tree.ok_of_pack runs_of_path

end Dreggference.Evm.Sym

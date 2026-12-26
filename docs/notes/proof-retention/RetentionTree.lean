import PolicyHistory
import Dsig.Tactics.StdAxioms

/-!
Fold a receiver-anchored configuration stream with a cursor for every
update, including several updates at one slot. An oracle supplies the
unique next authenticated point. Callers must establish its provenance,
including a tip current through the requested horizon. The policy
arithmetic is imported unchanged from the consensus compiler.
-/
namespace RetentionTree
open PolicyHistory
set_option autoImplicit false

/-- The seal binds the program, instance, slot, ordinal, state bytes
    (hence window) and chained update cursor. -/
structure Point where
  pin : Nat
  slot : Nat
  index : Nat
  window : Nat
  deriving Repr, DecidableEq

abbrev Next := Point → Option Point

def interval (a : Point) (last : Nat) : Span := ⟨a.slot,last,a.window⟩

inductive Tree where
  | empty (atPin : Point)
  | edge (fromPin : Point)
  | join (left right : Tree)
  deriving Repr

structure Summary where
  first : Point
  last : Point
  count : Nat
  lower : Nat
  deriving Repr, DecidableEq

/-- The horizon and oracle are common to the whole reduction. Internal
    nodes compare complete points and have no user-supplied minimum. -/
def fold (next : Next) (now : Nat) : Tree → Option Summary
  | .empty a => some ⟨a,a,0,now+11⟩
  | .edge a => do
    let b ← next a
    if b.index = a.index + 1 ∧ a.slot ≤ b.slot then
      return ⟨a,b,1,cutoff now [interval a b.slot]⟩
    else none
  | .join l r => do
    let x ← fold next now l
    let y ← fold next now r
    if x.last = y.first then
      return ⟨x.first,y.last,x.count + y.count,min x.lower y.lower⟩
    else none

/-- The tip is the last actual update point rather than an artificial
    update at the horizon. Close the tail exactly once at the root. -/
def decideTree (next : Next) (now : Nat) (start tip : Point) (t : Tree) :
    Option Nat := do
  let s ← fold next now t
  if s.first = start ∧ s.last = tip ∧ start.slot ≤ now - 39030 ∧ tip.slot ≤ now then
    return min s.lower (cutoff now [interval tip now])
  else none

inductive Trace (next : Next) : Point → Point → History → Prop where
  | nil (a : Point) : Trace next a a []
  | step {a b c : Point} {h : History} (edge : next a = some b)
      (ord : b.index = a.index + 1) (slots : a.slot ≤ b.slot)
      (rest : Trace next b c h) :
      Trace next a c (interval a b.slot :: h)

variable {next : Next} {a b c : Point} {h g : History} {now : Nat}

theorem Trace.append (x : Trace next a b h) (y : Trace next b c g) :
    Trace next a c (h ++ g) := by
  induction x with
  | nil => exact y
  | step edge ord slots _ ih => exact .step edge ord slots (ih y)

theorem Trace.count (x : Trace next a b h) :
    b.index = a.index + h.length := by
  induction x with
  | nil => simp
  | step edge ord slots _ ih => simp only [List.length_cons]; omega

/-- Exact binding to the authenticated stream excludes even a shorter
    path with the same sampled configuration. -/
theorem Trace.unique (x : Trace next a b h) (y : Trace next a b g) : h = g := by
  induction x generalizing g with
  | nil =>
    have n := y.count
    exact (List.length_eq_zero_iff.mp (show g.length = 0 by omega)).symm
  | @step a b c h edge ord slots rest ih =>
    cases y with
    | nil => have := rest.count; omega
    | step edge' _ _ rest' =>
      rw [edge] at edge'
      cases Option.some.inj edge'
      rw [ih rest']

theorem Trace.cover (x : Trace next a b h)
    (lo : a.slot ≤ now - 39030) :
    Covered now (h ++ [interval b now]) := by
  intro u hu hn
  have au : a.slot ≤ u := by omega
  clear lo hu
  induction x with
  | nil =>
    exact ⟨interval _ now, by simp, au, hn⟩
  | @step a b c h edge ord slots rest ih =>
    by_cases before : u ≤ b.slot
    · exact ⟨interval a b.slot, by simp, au, before⟩
    · obtain ⟨s,hs,p⟩ := ih (by omega)
      exact ⟨s,List.mem_cons_of_mem _ hs,p⟩

theorem fold_exact {s : Summary} (t : Tree) (ok : fold next now t = some s) :
    ∃ h, Trace next s.first s.last h ∧ s.count = h.length ∧
         s.lower = cutoff now h := by
  induction t generalizing s with
  | empty a =>
    simp [fold] at ok
    subst s
    exact ⟨[],.nil _,rfl,rfl⟩
  | edge a =>
    cases e : next a with
    | none => simp [fold,e] at ok
    | some b =>
      by_cases p : b.index = a.index + 1 ∧ a.slot ≤ b.slot
      · simp [fold,e,p] at ok
        subst s
        exact ⟨[interval a b.slot],.step e p.1 p.2 (.nil _),rfl,rfl⟩
      · simp [fold,e,p] at ok
  | join l r il ir =>
    cases el : fold next now l with
    | none => simp [fold,el] at ok
    | some x =>
      cases er : fold next now r with
      | none => simp [fold,el,er] at ok
      | some y =>
        by_cases p : x.last = y.first
        · simp [fold,el,er,p] at ok
          subst s
          obtain ⟨u,hu,cu,lu⟩ := il el
          obtain ⟨v,hv,cv,lv⟩ := ir er
          rw [← p] at hv
          exact ⟨u++v,hu.append hv,by simp [cu,cv], by simp [cutoff_join,lu,lv]⟩
        · simp [fold,el,er,p] at ok

theorem no_skips {s : Summary} (t : Tree) (ok : fold next now t = some s) :
    s.last.index = s.first.index + s.count := by
  obtain ⟨_,tr,c,_⟩ := fold_exact t ok
  rw [c]; exact tr.count

/-- A complete authenticated trace can be reduced by this checker.
The empty suffix preserves the point. -/
theorem Trace.witness (tr : Trace next a b h) (q : Nat) :
    ∃ t, fold next q t = some ⟨a,b,h.length,cutoff q h⟩ := by
  induction tr with
  | nil => exact ⟨.empty _, rfl⟩
  | @step a b c h edge ord slots rest ih =>
    obtain ⟨t,ok⟩ := ih
    refine ⟨.join (.edge a) t, ?_⟩
    have hs := cutoff_join q [interval a b.slot] h
    simp only [List.cons_append, List.nil_append] at hs
    simp [fold, edge, ord, slots, ok, hs, Nat.add_comm]

/-- Any accepted tree gives exactly the receiver's authenticated flat
    history decision for every receipt and the existing journal floor. -/
theorem retention {k : Nat} (t : Tree) (ref : Trace next a b h)
    (ok : decideTree next now a b t = some k) :
    k = cutoff now (h ++ [interval b now]) ∧
    (∀ issued, Owed now issued (h ++ [interval b now]) ↔
      k ≤ issued ∧ issued ≤ now + 10) ∧
    (∀ issued, issued ≤ now + 10 →
      (min now (k + 53430) - issued ≤ 53430 ↔
        now - issued ≤ 53430 ∨ Owed now issued (h ++ [interval b now]))) := by
  cases e : fold next now t with
  | none => simp [decideTree,e] at ok
  | some s =>
    by_cases p : s.first = a ∧ s.last = b ∧ a.slot ≤ now - 39030 ∧ b.slot ≤ now
    · simp [decideTree,e,p] at ok
      obtain ⟨g,tr,_,kl⟩ := fold_exact t e
      rw [p.1,p.2.1] at tr
      cases ref.unique tr
      have covered := ref.cover p.2.2.1
      have eq : k = cutoff now (h ++ [interval b now]) := by rw [← ok,kl,cutoff_join]
      refine ⟨eq,?_,?_⟩
      · intro issued
        rw [eq]; exact cutoff_exact now issued _ covered
      · intro issued valid
        rw [eq]; exact watermark_exact _ now issued covered valid
    · simp [decideTree,e,p] at ok

/-- Rotating a tree preserves both success and failure, with every
    component of the successful summary unchanged. -/
theorem rotate (x y z : Tree) :
    fold next now (.join (.join x y) z) = fold next now (.join x (.join y z)) := by
  cases hx : fold next now x with
  | none => simp [fold,hx]
  | some a =>
    cases hy : fold next now y with
    | none => simp [fold,hx,hy]
    | some b =>
      cases hz : fold next now z with
      | none =>
        by_cases u : a.last = b.first <;> simp [fold,hx,hy,hz,u]
      | some c =>
        by_cases u : a.last = b.first <;> by_cases v : b.last = c.first <;>
          simp [fold,hx,hy,hz,u,v,Nat.add_assoc,Nat.min_assoc]

/-- An accepted cutoff exists exactly for the complete authenticated
    trace from the requested start to the requested last update. -/
theorem decide_iff (k : Nat) :
    (∃ t, decideTree next now a b t = some k) ↔
    a.slot ≤ now - 39030 ∧ b.slot ≤ now ∧
    ∃ h, Trace next a b h ∧ k = cutoff now (h ++ [interval b now]) := by
  constructor
  · rintro ⟨t,ok⟩
    cases e : fold next now t with
    | none => simp [decideTree,e] at ok
    | some s =>
      by_cases p : s.first = a ∧ s.last = b ∧ a.slot ≤ now - 39030 ∧ b.slot ≤ now
      · obtain ⟨g,tr,_,_⟩ := fold_exact t e
        rw [p.1,p.2.1] at tr
        exact ⟨p.2.2.1,p.2.2.2,g,tr,(retention t tr ok).1⟩
      · simp [decideTree,e,p] at ok
  · rintro ⟨lo,hi,h,tr,rfl⟩
    obtain ⟨t,ht⟩ := tr.witness now
    exact ⟨t, by simp [decideTree,ht,lo,hi,cutoff_join]⟩

#assert_std_axioms Trace.append Trace.count Trace.unique Trace.cover Trace.witness
  fold_exact no_skips retention rotate decide_iff

end RetentionTree

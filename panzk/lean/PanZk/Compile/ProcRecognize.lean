import PanZk.Compile.Proc
import PanZk.Compile.Recognize

/-! # Recognising procedure bodies in crepLang

`Proc.Stmt.ofCrep` reads a crepLang program as a procedure body when it uses only the
constructors of `Proc.Stmt`, giving every loop the bound `bound`. It is inverse to `toCrep`, so a
theorem about `(Proc.Stmt.ofCrep bound prog).toCrep` is a theorem about `prog`. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake

set_option autoImplicit false

def Stmt.ofCrep (bound : Nat) : Crep.Prog → Option Stmt
  | .Skip => some .skip
  | .Assign i e => (FExp.ofCrep e).map (.assign i)
  | .Store a v =>
    match FExp.ofCrep a, FExp.ofCrep v with
    | some a', some v' => some (.store a' v')
    | _, _ => none
  | .Seq a b =>
    match Stmt.ofCrep bound a, Stmt.ofCrep bound b with
    | some a', some b' => some (.seq a' b')
    | _, _ => none
  | .If c t e =>
    match FExp.ofCrep c, Stmt.ofCrep bound t, Stmt.ofCrep bound e with
    | some c', some t', some e' => some (.ite c' t' e')
    | _, _, _ => none
  | .While c b =>
    match FExp.ofCrep c, Stmt.ofCrep bound b with
    | some c', some b' => some (.while bound c' b')
    | _, _ => none
  | .Dec v e b =>
    match FExp.ofCrep e, Stmt.ofCrep bound b with
    | some e', some b' => some (.dec v e' b')
    | _, _ => none
  | .Return e => (FExp.ofCrep e).map .ret
  | .Break => some .brk
  | .Continue => some .cont
  | .Tick => some .tick
  | _ => none

theorem Stmt.toCrep_ofCrep (bound : Nat) :
    ∀ (p : Crep.Prog) (f : Stmt), Stmt.ofCrep bound p = some f → f.toCrep = p
  | .Skip, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Break, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Continue, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Tick, f, h => by simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Assign i e, f, h => by
    simp only [Stmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Return e, f, h => by
    simp only [Stmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Store a v, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep v _ hv]
  | .Seq a b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : Stmt.ofCrep bound a <;> cases hb : Stmt.ofCrep bound b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, Stmt.toCrep_ofCrep bound a _ ha, Stmt.toCrep_ofCrep bound b _ hb]
  | .If c t e, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : Stmt.ofCrep bound t <;>
      cases he : Stmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep c _ hc, Stmt.toCrep_ofCrep bound t _ ht,
      Stmt.toCrep_ofCrep bound e _ he]
  | .While c b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb : Stmt.ofCrep bound b <;> rw [hc, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep c _ hc, Stmt.toCrep_ofCrep bound b _ hb]
  | .Dec v e b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases he : FExp.ofCrep e <;> cases hb : Stmt.ofCrep bound b <;> rw [he, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e _ he, Stmt.toCrep_ofCrep bound b _ hb]
  | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .ShMem _ _ _, _, h => by
    simp [Stmt.ofCrep] at h

/-- A recognised body with a word bound has word loop bounds. -/
def Stmt.BoundsWord : Stmt → Prop
  | .skip | .assign _ _ | .store _ _ | .ret _ | .brk | .cont | .tick => True
  | .seq a b => a.BoundsWord ∧ b.BoundsWord
  | .ite _ t e => t.BoundsWord ∧ e.BoundsWord
  | .while n _ b => n < 2 ^ 64 ∧ b.BoundsWord
  | .dec _ _ b => b.BoundsWord

theorem Stmt.boundsWord_ofCrep (bound : Nat) (hb : bound < 2 ^ 64) :
    ∀ (p : Crep.Prog) (f : Stmt), Stmt.ofCrep bound p = some f → f.BoundsWord
  | .Skip, f, h | .Break, f, h | .Continue, f, h | .Tick, f, h => by
    simp only [Stmt.ofCrep, Option.some.injEq] at h; subst h; trivial
  | .Assign i e, f, h | .Return e, f, h => by
    simp only [Stmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', _, rfl⟩ := h
    trivial
  | .Store a v, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; trivial
  | .Seq a b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases ha : Stmt.ofCrep bound a <;> cases hb' : Stmt.ofCrep bound b <;> rw [ha, hb'] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨Stmt.boundsWord_ofCrep bound hb a _ ha, Stmt.boundsWord_ofCrep bound hb b _ hb'⟩
  | .If c t e, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : Stmt.ofCrep bound t <;>
      cases he : Stmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨Stmt.boundsWord_ofCrep bound hb t _ ht, Stmt.boundsWord_ofCrep bound hb e _ he⟩
  | .While c b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb' : Stmt.ofCrep bound b <;> rw [hc, hb'] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    exact ⟨hb, Stmt.boundsWord_ofCrep bound hb b _ hb'⟩
  | .Dec v e b, f, h => by
    simp only [Stmt.ofCrep] at h
    cases he : FExp.ofCrep e <;> cases hb' : Stmt.ofCrep bound b <;> rw [he, hb'] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    have hbody := Stmt.boundsWord_ofCrep bound hb b _ hb'
    exact hbody
  | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h | .Raise _, _, h | .ShMem _ _ _, _, h => by
    simp [Stmt.ofCrep] at h

/-! ## Per-loop bounds for procedure bodies -/

/-- Read a crepLang program as a procedure body, assigning each `While` loop in pre-order
traversal its own bound `bounds i`. -/
def Stmt.ofCrepAt (bounds : Nat → Nat) (idx : Nat) : Crep.Prog → Option (Stmt × Nat)
  | .Skip => some (.skip, idx)
  | .Assign i e => (FExp.ofCrep e).map fun e' => (.assign i e', idx)
  | .Store a v =>
    match FExp.ofCrep a, FExp.ofCrep v with
    | some a', some v' => some (.store a' v', idx)
    | _, _ => none
  | .Seq a b =>
    match Stmt.ofCrepAt bounds idx a with
    | some (a', idx1) =>
      match Stmt.ofCrepAt bounds idx1 b with
      | some (b', idx2) => some (.seq a' b', idx2)
      | none => none
    | none => none
  | .If c t e =>
    match FExp.ofCrep c, Stmt.ofCrepAt bounds idx t with
    | some c', some (t', idx1) =>
      match Stmt.ofCrepAt bounds idx1 e with
      | some (e', idx2) => some (.ite c' t' e', idx2)
      | none => none
    | _, _ => none
  | .While c b =>
    match FExp.ofCrep c, Stmt.ofCrepAt bounds (idx + 1) b with
    | some c', some (b', idx1) => some (.while (bounds idx) c' b', idx1)
    | _, _ => none
  | .Dec v e b =>
    match FExp.ofCrep e, Stmt.ofCrepAt bounds idx b with
    | some e', some (b', idx1) => some (.dec v e' b', idx1)
    | _, _ => none
  | .Return e => (FExp.ofCrep e).map fun e' => (.ret e', idx)
  | .Break => some (.brk, idx)
  | .Continue => some (.cont, idx)
  | .Tick => some (.tick, idx)
  | _ => none

def Stmt.ofCrepWith (bounds : List Nat) (defaultBound : Nat) (p : Crep.Prog) : Option Stmt :=
  (Stmt.ofCrepAt (fun i => bounds.getD i defaultBound) 0 p).map Prod.fst

theorem Stmt.toCrep_ofCrepAt (bounds : Nat → Nat) :
    ∀ (p : Crep.Prog) (idx : Nat) (f : Stmt) (idx' : Nat),
      Stmt.ofCrepAt bounds idx p = some (f, idx') → f.toCrep = p
  | .Skip, _, f, _, h | .Break, _, f, _, h | .Continue, _, f, _, h | .Tick, _, f, _, h => by
    simp only [Stmt.ofCrepAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | .Assign _ e, _, f, _, h | .Return e, _, f, _, h => by
    simp only [Stmt.ofCrepAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he, rfl, _⟩ := h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Store a v, _, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [Stmt.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep v _ hv]
  | .Seq a b, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases ha : Stmt.ofCrepAt bounds idx a with
    | none => simp [ha] at h
    | some pa =>
      obtain ⟨a', idx1⟩ := pa; simp only [ha] at h
      cases hb : Stmt.ofCrepAt bounds idx1 b with
      | none => simp [hb] at h
      | some pb =>
        obtain ⟨b', idx2⟩ := pb; simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp [Stmt.toCrep, Stmt.toCrep_ofCrepAt bounds a idx a' idx1 ha,
          Stmt.toCrep_ofCrepAt bounds b idx1 b' idx2 hb]
  | .If c t e, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases ht : Stmt.ofCrepAt bounds idx t with
      | none => simp [hc, ht] at h
      | some pt =>
        obtain ⟨t', idx1⟩ := pt; simp only [hc, ht] at h
        cases he : Stmt.ofCrepAt bounds idx1 e with
        | none => simp [he] at h
        | some pe =>
          obtain ⟨e', idx2⟩ := pe; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp [Stmt.toCrep, FExp.toCrep_ofCrep c c' hc,
            Stmt.toCrep_ofCrepAt bounds t idx t' idx1 ht,
            Stmt.toCrep_ofCrepAt bounds e idx1 e' idx2 he]
  | .While c b, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases hb : Stmt.ofCrepAt bounds (idx + 1) b with
      | none => simp [hc, hb] at h
      | some pb =>
        obtain ⟨b', idx1⟩ := pb; simp only [hc, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp [Stmt.toCrep, FExp.toCrep_ofCrep c c' hc,
          Stmt.toCrep_ofCrepAt bounds b (idx + 1) b' idx1 hb]
  | .Dec v e b, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases he : FExp.ofCrep e with
    | none => simp [he] at h
    | some e' =>
      cases hb : Stmt.ofCrepAt bounds idx b with
      | none => simp [he, hb] at h
      | some pb =>
        obtain ⟨b', idx1⟩ := pb; simp only [he, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp [Stmt.toCrep, FExp.toCrep_ofCrep e e' he,
          Stmt.toCrep_ofCrepAt bounds b idx b' idx1 hb]
  | .Store32 _ _, _, _, _, h | .StoreByte _ _, _, _, _, h | .StoreGlob _ _, _, _, _, h
  | .Call _ _ _, _, _, _, h | .ExtCall _ _ _ _ _, _, _, _, h | .Raise _, _, _, _, h
  | .ShMem _ _ _, _, _, _, h => by
    simp [Stmt.ofCrepAt] at h

theorem Stmt.toCrep_ofCrepWith (bounds : List Nat) (defaultBound : Nat) (p : Crep.Prog) (f : Stmt)
    (h : Stmt.ofCrepWith bounds defaultBound p = some f) : f.toCrep = p := by
  simp only [Stmt.ofCrepWith, Option.map_eq_some_iff] at h
  obtain ⟨⟨f', idx'⟩, hf, rfl⟩ := h
  exact Stmt.toCrep_ofCrepAt _ p 0 f' idx' hf

theorem Stmt.boundsWord_ofCrepAt (bounds : Nat → Nat) (hb : ∀ i, bounds i < 2 ^ 64) :
    ∀ (p : Crep.Prog) (idx : Nat) (f : Stmt) (idx' : Nat),
      Stmt.ofCrepAt bounds idx p = some (f, idx') → f.BoundsWord
  | .Skip, _, f, _, h | .Break, _, f, _, h | .Continue, _, f, _, h | .Tick, _, f, _, h => by
    simp only [Stmt.ofCrepAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; trivial
  | .Assign _ _, _, f, _, h | .Return _, _, f, _, h => by
    simp only [Stmt.ofCrepAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h; trivial
  | .Store a v, _, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, _⟩ := h; trivial
  | .Seq a b, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases ha : Stmt.ofCrepAt bounds idx a with
    | none => simp [ha] at h
    | some pa =>
      obtain ⟨a', idx1⟩ := pa; simp only [ha] at h
      cases hbr : Stmt.ofCrepAt bounds idx1 b with
      | none => simp [hbr] at h
      | some pb =>
        obtain ⟨b', idx2⟩ := pb; simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨Stmt.boundsWord_ofCrepAt bounds hb a idx a' idx1 ha,
          Stmt.boundsWord_ofCrepAt bounds hb b idx1 b' idx2 hbr⟩
  | .If c t e, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases ht : Stmt.ofCrepAt bounds idx t with
      | none => simp [hc, ht] at h
      | some pt =>
        obtain ⟨t', idx1⟩ := pt; simp only [hc, ht] at h
        cases he : Stmt.ofCrepAt bounds idx1 e with
        | none => simp [he] at h
        | some pe =>
          obtain ⟨e', idx2⟩ := pe; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact ⟨Stmt.boundsWord_ofCrepAt bounds hb t idx t' idx1 ht,
            Stmt.boundsWord_ofCrepAt bounds hb e idx1 e' idx2 he⟩
  | .While c b, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases hbr : Stmt.ofCrepAt bounds (idx + 1) b with
      | none => simp [hc, hbr] at h
      | some pb =>
        obtain ⟨b', idx1⟩ := pb; simp only [hc, hbr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨hb idx, Stmt.boundsWord_ofCrepAt bounds hb b (idx + 1) b' idx1 hbr⟩
  | .Dec _ e b, idx, f, _, h => by
    simp only [Stmt.ofCrepAt] at h
    cases he : FExp.ofCrep e with
    | none => simp [he] at h
    | some e' =>
      cases hbr : Stmt.ofCrepAt bounds idx b with
      | none => simp [he, hbr] at h
      | some pb =>
        obtain ⟨b', idx1⟩ := pb; simp only [he, hbr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact Stmt.boundsWord_ofCrepAt bounds hb b idx b' idx1 hbr
  | .Store32 _ _, _, _, _, h | .StoreByte _ _, _, _, _, h | .StoreGlob _ _, _, _, _, h
  | .Call _ _ _, _, _, _, h | .ExtCall _ _ _ _ _, _, _, _, h | .Raise _, _, _, _, h
  | .ShMem _ _ _, _, _, _, h => by
    simp [Stmt.ofCrepAt] at h

end PanZk.Compile.Proc

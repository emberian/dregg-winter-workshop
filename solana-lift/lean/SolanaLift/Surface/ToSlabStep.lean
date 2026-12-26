-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabExpr
import Dsig.Tooth

/-!
# Statements of the circuit are the program's

`Execs G A f`: the piece of code `A` does what `f` says a statement does. Where the mask is all ones, a witness of its
rows is a run of `f` that goes on or accepts, with the variables and the memory that `A` leaves; and every such run has
a witness. What `f` refuses, and a loop that is not at its end after its rounds, has none.

Each piece has this property when its parts have it, so the property holds of every statement (`stepOf_execs`).
-/

namespace SolanaLift.Surface.ToSlab
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.WRegion Dsig.Compiler.WRegion.Slab
open SolanaLift.Asm (Flat)

set_option autoImplicit false

variable {B : List SlabLin}

/-- The statement goes on, or accepts. -/
def Good (r : End) : Prop := (∃ e M, r = .next e M) ∨ ∃ M, r = .done (.ok M)

theorem not_good_fail : ¬ Good (.done .fail) := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
theorem not_good_more : ¬ Good (.done .more) := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h

/-- What a piece of code leaves is where the statement ends. -/
def Post (G : GuestMem) (o : Option (Sym B × SlabLin)) (r : End) (w : Wit) : Prop :=
  match o with
  | none => False
  | some (σ, t) => if Slab.top (t.eval w) = true then ∃ M, r = .done (.ok M) ∧ MemIs G σ.list w M else ∃ e M, r = .next e M ∧ Sees G σ w e M

def OutB (n : Nat) : Option (Sym B × SlabLin) → Prop
  | none => True
  | some (σ, t) => σ.Bounded n ∧ t.Bounded n

theorem OutB.mono {n n' : Nat} (hn : n ≤ n') : ∀ {o : Option (Sym B × SlabLin)}, OutB n o → OutB n' o
  | none, _ => trivial
  | some _, h => ⟨h.1.mono hn, lin_bounded_mono h.2 hn⟩

def Execs (G : GuestMem) (A : Step B) (f : Env → GuestMem → End) : Prop :=
  ∀ {m : SlabLin} {σ : Sym B} {s : St} {o : Out B}, A m σ s = .ok o → s.Inv [] → m.Bounded s.next → σ.Bounded s.next →
    OutB o.2.next o.1 ∧ ∀ (e : Env) (M : GuestMem) (K : Wit → Prop), Stable s.next K → (∀ w, K w → Sees G σ w e M) →
      Runs K m s o.2 (Good (f e M)) (Post G o.1 (f e M))

theorem Execs.congr {G : GuestMem} {A : Step B} {f g : Env → GuestMem → End} (h : Execs G A f) (e : ∀ x M, f x M = g x M) : Execs G A g := by
  rw [show g = f from funext fun x => funext fun M => (e x M).symm]; exact h

variable {G : GuestMem} {K : Wit → Prop} {m : SlabLin} {s : St}

/-- A satisfying witness on an active branch rules out both rejection and fuel exhaustion.
Extract the actual return or continuation from the witness's postcondition. -/
theorem Execs.good {A : Step B} {f : Env → GuestMem → End} (h : Execs G A f)
    {σ : Sym B} {o : Out B} (compiled : A m σ s = .ok o) (hi : s.Inv [])
    (hm : m.Bounded s.next) (hσ : σ.Bounded s.next) {e : Env} {M : GuestMem}
    (stable : Stable s.next K) (sees : ∀ w, K w → Sees G σ w e M)
    {w : Wit} (sat : o.2.Sat [] w) (active : m.eval w = ones) (hk : K w) :
    Good (f e M) := by
  have post := ((h compiled hi hm hσ).2 e M K stable sees).sound w sat active hk
  unfold Post at post
  split at post
  · exact post.elim
  · split at post
    · obtain ⟨M', end_, _⟩ := post
      exact .inr ⟨M', end_⟩
    · obtain ⟨e', M', end_, _⟩ := post
      exact .inl ⟨e', M', end_⟩

/-- An `Execs` gives the state's invariant and its growth: they do not depend on what runs. -/
theorem Execs.ext {A : Step B} {f : Env → GuestMem → End} (h : Execs G A f) {σ : Sym B} {o : Out B} (e : A m σ s = .ok o) (hi : s.Inv [])
    (hm : m.Bounded s.next) (hσ : σ.Bounded s.next) : Runs (fun _ => False) m s o.2 False fun _ => True :=
  ((h e hi hm hσ).2 (fun _ => 0) G (fun _ => False) (fun _ _ _ k => k) fun _ k => k.elim).weaken False.elim fun _ k => k.elim

theorem top_const (c : BitVec 64) (w : Wit) : Slab.top ((SlabLin.const c).eval w) = Slab.top c := by rw [eval_const]

theorem skipX_execs : Execs (B := B) G skipX .next := by
  intro m σ s o h hi hm hσ
  cases h
  refine ⟨⟨hσ, bounded_const _ _⟩, fun e M K hK hk => Ext.refl hi fun w _ _ k => ?_⟩
  show Post G (some (σ, _)) _ w
  rw [Post, ite_eq_right (by rw [top_const]; decide)]
  exact ⟨e, M, rfl, hk w k⟩

theorem acceptX_execs : Execs (B := B) G acceptX fun _ M => .done (.ok M) := by
  intro m σ s o h hi hm hσ
  cases h
  refine ⟨⟨hσ, bounded_const _ _⟩, fun e M K hK hk => Ext.refl hi fun w _ _ k => ?_⟩
  show Post G (some (σ, _)) _ w
  rw [Post, ite_eq_left (by rw [top_const]; decide)]
  exact ⟨M, rfl, (hk w k).2⟩

theorem refuse_runs (hi : s.Inv []) (hm : m.Bounded s.next) {P : Prop} {Q : Wit → Prop} (h : ¬ P) :
    Runs K m s (disjoint m (SlabLin.const ones) s) P Q := by
  refine (disjoint_ext hi hm (bounded_const _ _)).weaken (fun w _ p => ?_) fun w _ z o _ => ?_
  · rcases p.1 with z | o
    · rw [z, BitVec.zero_and]
    · exact absurd (p.2 o).2 h
  · rw [eval_const, o] at z
    exact absurd z (by decide)

theorem refuseX_execs {f : Env → GuestMem → End} (hf : ∀ e M, ¬ Good (f e M)) : Execs (B := B) G refuseX f := by
  intro m σ s o h hi hm hσ
  cases h
  exact ⟨trivial, fun e M K _ _ => refuse_runs hi hm (hf e M)⟩

/-- The refusal row used for rejection and exhausted loops has no active witness. -/
#tooth active_refusal_unsatisfiable : s.Inv [] → m.Bounded s.next → ∀ w : Wit,
    m.eval w = ones → ¬ (disjoint m (SlabLin.const ones) s).Sat [] w := by
  intro hi hm w active sat
  exact (refuse_runs (K := fun _ => True) (Q := fun _ => False) hi hm not_good_more).sound w sat active trivial

theorem setX_execs (F : Flat G) (R : Runtime) (N : Nat) (x : Var) (a : E) : Execs (B := B) G (setX x a) ((S.set x a).eval R N) := by
  intro m σ s o h hi hm hσ
  obtain ⟨v, hv, h⟩ := bind_ok.mp h
  split at h
  · rename_i hx
    cases h
    have hb := fun e M K hK hk => exprF_holds F (K := K) e M a hv hi hm hσ hK hk
    have b0 := hb (fun _ => 0) G (fun _ => False) (fun _ _ _ k => k) fun _ k => k.elim
    have get : ∀ y u, (σ.env.set x (some v.1)).getD y none = some u → (y = x ∧ u = v.1) ∨ (y ≠ x ∧ σ.env.getD y none = some u) := fun y u h => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set] at h
      by_cases c : x = y
      · subst c
        rw [ite_eq_left rfl, ite_eq_left hx] at h
        cases h
        exact .inl ⟨rfl, rfl⟩
      · rw [ite_eq_right c, ← List.getD_eq_getElem?_getD] at h
        exact .inr ⟨Ne.symm c, h⟩
    refine ⟨⟨⟨fun y u h => ?_, hσ.mem.mono b0.ext.le⟩, bounded_const _ _⟩, fun e M K hK hk => (hb e M K hK hk).ext.weaken ?_ fun w k q => ?_⟩
    · rcases get y u h with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact b0.bounded
      · exact lin_bounded_mono (hσ.env y u h) b0.ext.le
    · intro g
      cases c : a.eval e M with
      | none => rw [S.eval, c] at g; exact absurd g not_good_fail
      | some v => rfl
    · show Post G (some (_, _)) _ w
      rw [Post, ite_eq_right (by rw [top_const]; decide), S.eval, q]
      refine ⟨_, _, rfl, fun y u h => ?_, (hk w k).2⟩
      rcases get y u h with ⟨rfl, rfl⟩ | ⟨c, h⟩
      · exact Env.set_self _ _ _
      · rw [Env.set_ne _ _ c]; exact (hk w k).1 y u h
  · cases h

theorem storeX_execs (F : Flat G) (R : Runtime) (N : Nat) (wd : MemWidth) (b : Var) (o : Nat) (a : E) : Execs (B := B) G (storeX wd b o a) ((S.st wd b o a).eval R N) := by
  intro m σ s out h hi hm hσ
  obtain ⟨v, hv, h⟩ := bind_ok.mp h
  obtain ⟨i, hp, rfl⟩ := map_ok.mp h
  have hb := fun e M K hK hk => exprF_holds F (K := K) e M a hv hi hm hσ hK hk
  have b0 := hb (fun _ => 0) G (fun _ => False) (fun _ _ _ k => k) fun _ k => k.elim
  obtain ⟨p1, p2⟩ := place_ok hp
  obtain ⟨h1, h2⟩ := storeF_spec b0.ext.inv (hσ.mem.mono b0.ext.le) wd p1 b0.bounded
  refine ⟨⟨⟨fun y u h => lin_bounded_mono (hσ.env y u h) (Nat.le_trans b0.ext.le h1.le), h2⟩, bounded_const _ _⟩, fun e M K hK hk =>
    ((hb e M K hK hk).ext.post h1 (Q' := Post G _ ((S.st wd b o a).eval R N e M)) fun w k q q2 => ?_).weaken ?_ fun _ _ h => h⟩
  · show Post G (some (_, _)) _ w
    obtain ⟨a1, a2⟩ := p2 G w e M (hk w k)
    obtain ⟨M', e1, e2⟩ := store_is F (hk w k).2 wd (rdW (v.1.eval w)) a1 (by rw [a2, Sym.list, list_length]; exact p1)
      (list_length.trans list_length.symm) (by rw [a2]; exact q2)
    rw [Post, ite_eq_right (by rw [top_const]; decide), S.eval, q]
    show ∃ e' M1, (match M.store wd (addr e b o) (rdW (v.1.eval w)) with | some m => End.next e m | none => End.done .fail) = _ ∧ _
    rw [e1]
    exact ⟨e, M', rfl, (hk w k).1, e2⟩
  · intro g
    cases c : a.eval e M with
    | none => rw [S.eval, c] at g; exact absurd g not_good_fail
    | some v => rfl

/-! ## Conditions -/

/-- `f` where the condition holds, `g` where it does not. -/
def iteE (c : C) (f g : Env → GuestMem → End) : Env → GuestMem → End := fun e M => match c.eval e M with
  | some true => f e M
  | some false => g e M
  | none => .done .fail

def seqE (f g : Env → GuestMem → End) : Env → GuestMem → End := fun e M => match f e M with
  | .next e M => g e M
  | r => r

/-- A condition, and what follows in the context of its outcome. -/
theorem cond_runs {c : C} {f g : Env → GuestMem → End} {t : SlabLin × St} {s2 : St} {e : Env} {M : GuestMem} {Q : End → Wit → Prop} (hm : m.Bounded s.next)
    (hK : Stable s.next K) (h1 : Holds Slab.top K m s t (c.eval e M))
    (h2 : ∀ p : Bool, Runs (fun w => K w ∧ Slab.top (t.1.eval w) = p) m t.2 s2 (Good (if p then f e M else g e M)) (Q (if p then f e M else g e M))) :
    Runs K m s s2 (Good (iteE c f g e M)) (Q (iteE c f g e M)) := by
  have key : ∀ p, c.eval e M = some p → iteE c f g e M = if p then f e M else g e M := fun p h => by unfold iteE; rw [h]; cases p <;> rfl
  refine Runs.chain true hm hK h1.ext h2 (fun p => ?_) (fun w k q => ⟨_, ⟨k, rfl⟩, fun p => ?_⟩) fun w p k q k2 q2 => ?_
  · cases h : c.eval e M with
    | none => rw [iteE, h] at p; exact absurd p not_good_fail
    | some _ => rfl
  · rw [key _ q] at p; exact p
  · rw [key p (by rw [q, k2.2])]; exact q2

theorem requireX_execs (F : Flat G) (R : Runtime) (N : Nat) (c : C) (code : Nat) : Execs (B := B) G (requireX c) ((S.req c code).eval R N) := by
  refine Execs.congr (f := iteE c .next fun _ _ => .done .fail) ?_ fun e M => ?_
  · intro m σ s o h hi hm hσ
    obtain ⟨t, ht, h⟩ := bind_ok.mp h
    have hc := fun e M K hK hk => condF_holds F (K := K) e M c ht hi hm hσ hK hk
    have b0 := hc (fun _ => 0) G (fun _ => False) (fun _ _ _ k => k) fun _ k => k.elim
    have l1 := b0.ext.le
    split at h
    · rename_i k hk
      split at h
      · rename_i d
        have sk := skipX_execs (G := G) h b0.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1)
        refine ⟨sk.1, fun e M K hK hs => cond_runs (Q := Post G o.1) hm hK (hc e M K hK hs) fun p => ?_⟩
        have r := sk.2 e M (fun w => K w ∧ Slab.top (t.1.eval w) = p) ((hK.mono l1).and b0.bounded fun z => Slab.top z = p) fun w k => hs w k.1
        cases p
        · exact r.vac fun w k => by have := k.2; rw [const?_eval hk, d] at this; cases this
        · exact r
      · rename_i d
        have sk := refuseX_execs (G := G) (f := fun _ _ => .done .fail) (fun _ _ => not_good_fail) h b0.ext.inv (lin_bounded_mono hm l1) (hσ.mono l1)
        refine ⟨sk.1, fun e M K hK hs => cond_runs (Q := Post G o.1) hm hK (hc e M K hK hs) fun p => ?_⟩
        have r := sk.2 e M (fun w => K w ∧ Slab.top (t.1.eval w) = p) ((hK.mono l1).and b0.bounded fun z => Slab.top z = p) fun w k => hs w k.1
        cases p
        · exact r
        · exact r.vac fun w k => by have := k.2; rw [const?_eval hk] at this; exact d this
    · cases h
      obtain ⟨h1, h2⟩ := shiftF_yields noTables b0.ext.inv (.srl 63) (bounded_not b0.bounded)
      have ld := (disjoint_ext h1.inv h2 (lin_bounded_mono hm (Nat.le_trans l1 h1.le))).le
      refine ⟨⟨hσ.mono (Nat.le_trans l1 (Nat.le_trans h1.le ld)), bounded_const _ _⟩, fun e M K hK hs =>
        cond_runs (Q := Post G (some (σ, _))) hm hK (hc e M K hK hs) fun p => ?_⟩
      have K1 := (hK.mono l1).and b0.bounded fun z => Slab.top z = p
      refine Runs.chain (ι := Unit) (P1 := True) () (lin_bounded_mono hm l1) K1 (h1.weaken (fun _ _ _ => trivial) fun w _ q _ _ => q)
        (fun _ => disjoint_runs (K := fun w => (K w ∧ Slab.top (t.1.eval w) = p) ∧ (shiftF (.srl 63) t.1.not t.2).1.eval w = bit (!p))
          (P := p = true) (Q := fun _ => p = true) h1.inv (lin_bounded_mono hm (Nat.le_trans l1 h1.le)) h2 (fun w k e => ?_) fun w k z => ?_)
        (fun _ => trivial) (fun w k q => ⟨(), ⟨k, ?_⟩, fun g => ?_⟩) fun w _ k _ _ e => ?_
      · rw [k.2, e]; rfl
      · rw [k.2] at z; cases p
        · exact absurd z (by decide)
        · rfl
      · dsimp only at q
        rw [q, srl63_top, eval_not, top_not, k.2]
      · cases p
        · exact absurd g not_good_fail
        · rfl
      · subst e
        rw [Post, ite_eq_right (by rw [top_const]; decide)]
        exact ⟨e, M, rfl, hs w k.1⟩
  · unfold iteE
    rw [S.eval]
    split <;> simp_all

/-! ## Joining two states -/

theorem mem_insertPlace (k i : Nat) : ∀ l : List Nat, k ∈ insertPlace i l ↔ k = i ∨ k ∈ l
  | [] => by simp [insertPlace]
  | j :: l => by
    unfold insertPlace
    split
    · exact List.mem_cons
    split
    · rename_i h; subst h; simp
    · rw [List.mem_cons, mem_insertPlace k i l, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => .inr (.inl h)) (Or.imp id .inr), fun h => h.elim (fun h => .inr (.inl h)) (Or.imp id .inr)⟩

theorem mem_places (k : Nat) : ∀ (Q : Over) (l : List Nat), k ∈ Q.foldl (fun is c => insertPlace c.1 is) l ↔ k ∈ l ∨ k ∈ Q.map (·.1)
  | [], l => by simp
  | c :: Q, l => by
    rw [List.foldl_cons, mem_places k Q, mem_insertPlace, List.map_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h),
      fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr⟩

theorem find_none {k : Nat} : ∀ {O : Over}, k ∉ O.map (·.1) → O.find k = none
  | [], _ => rfl
  | (j, c) :: l, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    show (if j = k then _ else Over.find l k) = none
    rw [ite_eq_right (Ne.symm h.1)]; exact find_none h.2

theorem muxAt_ext {g : SlabLin} {P Q : Over} : ∀ (is : List Nat) {s : St}, s.Inv [] → g.Bounded s.next → OverB B s.next P → OverB B s.next Q →
    Ext [] s (muxAt B g P Q is s).2 (fun _ => True) (fun w => ∀ b, g.eval w = maskOf b → ∀ i c, (muxAt B g P Q is s).1.find i = some c →
        c.eval w = ((if b then P else Q).at B i).eval w) ∧
      (∀ i c, (muxAt B g P Q is s).1.find i = some c → c.Bounded (muxAt B g P Q is s).2.next) ∧ ∀ i, (muxAt B g P Q is s).1.find i = none → i ∉ is
  | [], s, hi, _, _, _ => ⟨Ext.refl hi fun _ _ _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | i :: is, s, hi, hg, hP, hQ => by
    have h1 := mux_gives noTables hi hg (Val.of_bounded (hP i)) (Val.of_bounded (hQ i)) fun w => decide (g.eval w = ones)
    unfold muxAt
    dsimp only [valF]
    generalize mux g (Val.of (P.at B i)) (Val.of (Q.at B i)) s = r at h1 ⊢
    obtain ⟨h2, h3, h4⟩ := muxAt_ext is h1.ext.inv (lin_bounded_mono hg h1.ext.le) (hP.mono h1.ext.le) (hQ.mono h1.ext.le)
    refine ⟨h1.ext.andThen h2 fun w q q2 b hb j c h => ?_, fun j c h => ?_, fun j h => ?_⟩
    · have k : (if i = j then some r.1.form else _) = some c := h
      split at k
      · rename_i e
        subst e
        rw [← Option.some.inj k]
        have e : decide (g.eval w = ones) = b := by rw [hb]; cases b <;> decide
        have := (q ⟨show g.eval w = maskOf (decide (g.eval w = ones)) by rw [e]; exact hb, Val.of_ok _ _, Val.of_ok _ _⟩).2
        simp only [e] at this
        cases b <;> exact this
      · exact q2 b hb j c k
    · have k : (if i = j then some r.1.form else _) = some c := h
      split at k
      · rw [← Option.some.inj k]; exact lin_bounded_mono h1.bounded.1 h2.le
      · exact h3 j c k
    · have k : (if i = j then some r.1.form else _) = none := h
      split at k
      · cases k
      · rename_i e
        rw [List.mem_cons, not_or]
        exact ⟨Ne.symm e, h4 j k⟩

theorem muxMem_ext (hi : s.Inv []) {g : SlabLin} (hg : g.Bounded s.next) {P Q : Over} (hP : OverB B s.next P) (hQ : OverB B s.next Q) :
    Ext [] s (muxMem B g P Q s).2 (fun _ => True) (fun w => ∀ b, g.eval w = maskOf b →
        (((muxMem B g P Q s).1.list B).map fun c => c.eval w) = if b then (P.list B).map fun c => c.eval w else (Q.list B).map fun c => c.eval w) ∧
      OverB B (muxMem B g P Q s).2.next (muxMem B g P Q s).1 := by
  unfold muxMem
  obtain ⟨h1, h2, h3⟩ := muxAt_ext (g := g) (Q.foldl (fun is c => insertPlace c.1 is) (P.map (·.1))) hi hg hP hQ
  generalize hr : muxAt B g P Q (Q.foldl (fun is c => insertPlace c.1 is) (P.map (·.1))) s = r at h1 h2 h3 ⊢
  -- where nothing was written, all three are the region's first word
  have base : ∀ i, r.1.find i = none → r.1.at B i = P.at B i ∧ r.1.at B i = Q.at B i := fun i h => by
    have n := h3 i h
    rw [mem_places, not_or] at n
    unfold Over.at
    rw [h, find_none n.1, find_none n.2]
    exact ⟨rfl, rfl⟩
  refine ⟨h1.weaken (fun _ _ h => h) fun w _ q b hb => ?_, fun i => ?_⟩
  · have key : ∀ i, (r.1.at B i).eval w = ((if b then P else Q).at B i).eval w := fun i => by
      cases c : r.1.find i with
      | none =>
        cases b
        · exact congrArg (fun x : SlabLin => x.eval w) (base i c).2
        · exact congrArg (fun x : SlabLin => x.eval w) (base i c).1
      | some v => rw [← q b hb i v c, Over.at, c]
    cases b <;> simp only [Over.list, List.map_map, Bool.false_eq_true, ↓reduceIte] <;> exact List.map_congr_left fun i _ => key i
  · cases c : r.1.find i with
    | none => rw [(base i c).1]; exact lin_bounded_mono (hP i) h1.le
    | some v => rw [Over.at, c]; exact h2 i v c

def EnvB (n : Nat) (e : List (Option SlabLin)) : Prop := ∀ x v, e.getD x none = some v → v.Bounded n

theorem EnvB.mono {n n' : Nat} {e : List (Option SlabLin)} (h : EnvB n e) (hn : n ≤ n') : EnvB n' e := fun x v hv => lin_bounded_mono (h x v hv) hn

theorem EnvB.tail {n : Nat} {x : Option SlabLin} {e : List (Option SlabLin)} (h : EnvB n (x :: e)) : EnvB n e := fun i v hv => h (i + 1) v hv

theorem muxOne_ext (need : Bool) (hi : s.Inv []) {g : SlabLin} (hg : g.Bounded s.next) {x y : Option SlabLin} (hx : ∀ v, x = some v → v.Bounded s.next)
    (hy : ∀ v, y = some v → v.Bounded s.next) :
    Ext [] s (muxOne need g x y s).2 (fun _ => True) (fun w => ∀ b, g.eval w = maskOf b → ∀ v, (muxOne need g x y s).1 = some v →
        ∃ u, (if b then x else y) = some u ∧ v.eval w = u.eval w) ∧
      ∀ v, (muxOne need g x y s).1 = some v → v.Bounded (muxOne need g x y s).2.next := by
  have non : Ext [] s s (fun _ => True) (fun w => ∀ b, g.eval w = maskOf b → ∀ v, (none : Option SlabLin) = some v → ∃ u, (if b then x else y) = some u ∧ v.eval w = u.eval w) ∧
      ∀ v, (none : Option SlabLin) = some v → v.Bounded s.next := ⟨Ext.refl hi fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
  unfold muxOne
  split
  · rename_i x y
    split
    · rename_i e
      subst e
      exact ⟨Ext.refl hi fun w _ b _ v h => ⟨x, by cases b <;> rfl, by rw [Option.some.inj h]⟩, fun v h => hx v h⟩
    split
    · have h1 := mux_gives noTables hi hg (Val.of_bounded (hx x rfl)) (Val.of_bounded (hy y rfl)) fun w => decide (g.eval w = ones)
      refine ⟨h1.ext.weaken (fun _ _ h => h) fun w _ q b hb v h => ?_, fun v h => by rw [← Option.some.inj h]; exact h1.bounded.1⟩
      rw [← Option.some.inj h]
      have e : decide (g.eval w = ones) = b := by rw [hb]; cases b <;> decide
      have := (q ⟨show g.eval w = maskOf (decide (g.eval w = ones)) by rw [e]; exact hb, Val.of_ok _ _, Val.of_ok _ _⟩).2
      simp only [e] at this
      cases b
      · exact ⟨y, rfl, this⟩
      · exact ⟨x, rfl, this⟩
    · exact non
  · exact non

theorem muxEnv_ext (L : Var → Bool) {g : SlabLin} : ∀ (xs ys : List (Option SlabLin)) (i : Var) {s : St}, s.Inv [] → g.Bounded s.next → EnvB s.next xs → EnvB s.next ys →
    Ext [] s (muxEnv L g i xs ys s).2 (fun _ => True) (fun w => ∀ b, g.eval w = maskOf b → ∀ x v, (muxEnv L g i xs ys s).1.getD x none = some v →
        ∃ u, (if b then xs else ys).getD x none = some u ∧ v.eval w = u.eval w) ∧
      EnvB (muxEnv L g i xs ys s).2.next (muxEnv L g i xs ys s).1
  | x :: xs, y :: ys, i, s, hi, hg, hx, hy => by
    obtain ⟨h1, h2⟩ := muxOne_ext (x := x) (y := y) (L i) hi hg (hx 0) (hy 0)
    unfold muxEnv
    dsimp only
    generalize muxOne (L i) g x y s = r at h1 h2 ⊢
    obtain ⟨h3, h4⟩ := muxEnv_ext L xs ys (i + 1) h1.inv (lin_bounded_mono hg h1.le) (hx.tail.mono h1.le) (hy.tail.mono h1.le)
    refine ⟨h1.andThen h3 fun w a c b hb j v h => ?_, fun j v h => ?_⟩
    · cases j with
      | zero =>
        obtain ⟨u, e1, e2⟩ := a b hb v h
        exact ⟨u, by cases b <;> exact e1, e2⟩
      | succ j =>
        obtain ⟨u, e1, e2⟩ := c b hb j v h
        exact ⟨u, by cases b <;> exact e1, e2⟩
    · cases j with
      | zero => exact lin_bounded_mono (h2 v h) h3.le
      | succ j => exact h4 j v h
  | [], ys, i, s, hi, _, _, _ => by
    have : muxEnv L g i [] ys s = ([], s) := by unfold muxEnv; rfl
    rw [this]
    exact ⟨Ext.refl hi fun _ _ _ _ x v h => by simp at h, fun x v h => by simp at h⟩
  | x :: xs, [], i, s, hi, _, _, _ => by
    have : muxEnv L g i (x :: xs) [] s = ([], s) := by unfold muxEnv; rfl
    rw [this]
    exact ⟨Ext.refl hi fun _ _ _ _ x v h => by simp at h, fun x v h => by simp at h⟩

theorem joinEnv_ext (L : Var → Bool) (hi : s.Inv []) {g t1 t2 : SlabLin} (hg : g.Bounded s.next) {e1 e2 : List (Option SlabLin)} (h1 : EnvB s.next e1) (h2 : EnvB s.next e2) :
    Ext [] s (joinEnv L g t1 t2 e1 e2 s).2 (fun _ => True) (fun w => ∀ b, g.eval w = maskOf b → (if b then Slab.top (t1.eval w) else Slab.top (t2.eval w)) = false →
        ∀ x v, (joinEnv L g t1 t2 e1 e2 s).1.getD x none = some v → ∃ u, (if b then e1 else e2).getD x none = some u ∧ v.eval w = u.eval w) ∧
      EnvB (joinEnv L g t1 t2 e1 e2 s).2.next (joinEnv L g t1 t2 e1 e2 s).1 := by
  unfold joinEnv
  split
  · rename_i c
    refine ⟨Ext.refl hi fun w _ b _ hb x v h => ?_, h2⟩
    cases b
    · exact ⟨v, h, rfl⟩
    · rw [ite_eq_left rfl, const?_eval c] at hb; exact absurd hb (by decide)
  split
  · rename_i c
    refine ⟨Ext.refl hi fun w _ b _ hb x v h => ?_, h1⟩
    cases b
    · rw [ite_eq_right Bool.false_ne_true, const?_eval c] at hb; exact absurd hb (by decide)
    · exact ⟨v, h, rfl⟩
  · obtain ⟨h3, h4⟩ := muxEnv_ext L e1 e2 0 hi hg h1 h2
    exact ⟨h3.weaken (fun _ _ h => h) fun w _ q b hb _ => q b hb, h4⟩

#assert_std_axioms Execs.good active_refusal_unsatisfiable
end SolanaLift.Surface.ToSlab

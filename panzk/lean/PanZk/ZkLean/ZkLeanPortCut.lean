-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelEntries
import PanZk.ZkLean.KernelLow

/-!
# Cutting a context of proved propositions out of a kernel derivation

Import rows type *variables*. To eliminate them we simultaneously substitute the
parent terms, renaming local declarations as we cross binders. This works for
dependent applications and conversions too. Only the exported statements and
the environment declarations need to be closed, not the private proof terms.
-/

namespace PanZk.ZkLean.PortCut

open KernelModel KernelData

set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Shut (e : Expr) := Sc (fun _ => False) 0 e

variable {env : Env} {Γ Δ : LCtx} {a b A : Expr}

private theorem type_shut (h : AllShut env.consts) (c ci) (f : env.find? c = some ci) :
    Shut ci.type := sc_shut (h _ (find_env f).1).1

private theorem body_shut (h : AllShut env.consts) {c ps v} (f : env.defnVal? c = some (ps, v)) :
    Shut v := by
  obtain ⟨_,hm⟩ := defn_env f
  exact sc_shut ((h _ hm).2 _ (by simp [bodies]))

private theorem rule_shut (h : AllShut env.consts) {r ps ri k rule} (f : env.recInfo? r = some (ps,ri))
    (g : List.find? (fun rr => rr.ctor == k) ri.rules = some rule) : Shut rule.rhs := by
  obtain ⟨_,hm⟩ := rec_env f
  exact sc_shut ((h _ hm).2 _ (List.mem_map.2 ⟨rule, List.mem_of_find?_eq_some g, rfl⟩))

/-- The syntactic part of kernel soundness, without a model assumption. -/
theorem wellScoped (closed : AllShut env.consts) (h : EqIn LowSort ⟨env, []⟩ Γ a b A) (ok : CtxOk Γ) :
    Sc (ids Γ) 0 a ∧ Sc (ids Γ) 0 b ∧ Sc (ids Γ) 0 A := by
  induction h with
  | symm _ ih => exact ⟨(ih ok).2.1, (ih ok).1, (ih ok).2.2⟩
  | trans _ _ i j => exact ⟨(i ok).1, (j ok).2.1, (i ok).2.2⟩
  | convType _ _ i j => exact ⟨(i ok).1, (i ok).2.1, (j ok).2.1⟩
  | @fvar Γ x d f =>
    obtain ⟨hd,rfl⟩ := find_mem f
    refine ⟨⟨_,hd,rfl⟩, ⟨_,hd,rfl⟩, ?_⟩
    have sc := ok.sc d hd
    cases d with
    | cdecl => exact sc
    | ldecl => exact sc.1
  | sort | lit => exact ⟨trivial,trivial,trivial⟩
  | const f => exact ⟨trivial,trivial,(sc_instLevels _ _).2 (sc_false (type_shut closed _ _ f))⟩
  | app _ _ i j =>
    obtain ⟨l,r,t⟩ := i ok
    obtain ⟨u,v,_⟩ := j ok
    exact ⟨⟨l,u⟩, ⟨r,v⟩, Sc.inst u t.2⟩
  | lam hx _ _ i j =>
    obtain ⟨l,r,_⟩ := i ok
    obtain ⟨u,v,w⟩ := j ⟨ok,hx,l⟩
    exact ⟨⟨l,(cons_ids_cdecl u).abs⟩, ⟨r,(cons_ids_cdecl v).abs⟩, l,(cons_ids_cdecl w).abs⟩
  | forallE hx _ _ i j =>
    obtain ⟨l,r,_⟩ := i ok
    obtain ⟨u,v,_⟩ := j ⟨ok,hx,l⟩
    exact ⟨⟨l,(cons_ids_cdecl u).abs⟩, ⟨r,(cons_ids_cdecl v).abs⟩, trivial⟩
  | letE hx _ _ _ i j k =>
    have l := (i ok).1
    have v := (j ok).1
    obtain ⟨u,_,w⟩ := k ⟨ok,hx,l,v⟩
    exact ⟨⟨l,v,(cons_ids_ldecl u).abs⟩, ⟨l,v,(cons_ids_ldecl u).abs⟩, Sc.inst v (cons_ids_ldecl w).abs⟩
  | proj _ hf i =>
    obtain ⟨l,r,t⟩ := i ok
    exact ⟨l,r,sc_projType (type_shut closed) hf l (sc_mkApps.1 t).2⟩
  | beta _ _ i j =>
    obtain ⟨l,_,t⟩ := i ok
    have u := (j ok).1
    exact ⟨⟨l,u⟩, Sc.inst u l.2, Sc.inst u t.2⟩
  | delta f _ _ i => exact ⟨trivial,(sc_instLevels _ _).2 (sc_false (body_shut closed f)),(i ok).2.2⟩
  | zetaLet _ i =>
    obtain ⟨l,_,t⟩ := i ok
    exact ⟨l,Sc.inst l.2.1 l.2.2,t⟩
  | zetaFVar hf =>
    obtain ⟨hd,hx⟩ := find_mem hf
    have sc := ok.sc _ hd
    exact ⟨⟨_,hd,hx⟩,sc.2,sc.1⟩
  | iota hr hk _ _ _ _ i =>
    obtain ⟨l,_,t⟩ := i ok
    refine ⟨l, sc_mkApps.2 ⟨(sc_instLevels _ _).2 (sc_false (rule_shut closed hr hk)), ?_⟩, t⟩
    have hs := (sc_mkApps.1 l).2
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha hs
    rcases ha with (ha | ha) | ha
    · exact hs a (Or.inl (Or.inl (List.mem_of_mem_take ha)))
    · exact (sc_mkApps.1 (hs _ (Or.inl (Or.inr rfl)))).2 a (List.mem_of_mem_drop ha)
    · exact hs a (Or.inr ha)
  | projStruct _ hf _ i =>
    obtain ⟨l,_,t⟩ := i ok
    exact ⟨l,(sc_mkApps.1 l).2 _ (List.mem_of_getElem? hf),t⟩
  | natLitSucc _ _ i => exact ⟨trivial,⟨trivial,trivial⟩,(i ok).2.2⟩
  | natLitZero _ _ i | sortEq _ _ _ i | constLevels _ _ _ i => exact ⟨trivial,trivial,(i ok).2.2⟩
  | etaLam _ i =>
    obtain ⟨l,_,t⟩ := i ok
    refine ⟨⟨t.1,?_,Nat.zero_lt_one⟩,l,t⟩
    rw [l.lift_eq]
    exact l.mono (fun _ h => h) (Nat.zero_le 1)
  | proofIrrel _ _ _ _ i j => exact ⟨(i ok).1,(j ok).1,(i ok).2.2⟩

def plug (σ : Nat → Expr) : Expr → Expr
  | .fvar x => σ x
  | .app f a => .app (plug σ f) (plug σ a)
  | .lam A b => .lam (plug σ A) (plug σ b)
  | .forallE A b => .forallE (plug σ A) (plug σ b)
  | .letE A v b => .letE (plug σ A) (plug σ v) (plug σ b)
  | .proj s i e => .proj s i (plug σ e)
  | e => e

variable {σ τ : Nat → Expr} {x y : Nat}

theorem plug_same {I : Nat → Prop} (eq : ∀ i, I i → σ i = τ i) :
    ∀ {e : Expr} {n : Nat}, Sc I n e → plug σ e = plug τ e
  | .fvar i, _, h => eq i h
  | .app _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h => by
    simp only [plug, plug_same eq h.1, plug_same eq h.2]
  | .letE _ _ _, _, h => by simp only [plug, plug_same eq h.1, plug_same eq h.2.1, plug_same eq h.2.2]
  | .proj _ _ e, _, h => by simp only [plug, plug_same (e := e) eq h]
  | .bvar _, _, _ | .lit _, _, _ | .const _ _, _, _ | .sort _, _, _ => rfl

theorem plug_closed (σ : Nat → Expr) {e : Expr} {n : Nat} (h : Sc (fun _ => False) n e) :
    plug σ e = e := by
  rw [plug_same (τ := Expr.fvar) (fun _ h => h.elim) h]
  clear h
  induction e <;> simp_all [plug]

theorem sc_range {I : Nat → Prop} : ∀ {e : Expr} {n : Nat}, Sc I n e → e.bvarRange ≤ n
  | .bvar _, _, h => h
  | .app _ _, _, h => Nat.max_le.mpr ⟨sc_range h.1,sc_range h.2⟩
  | .lam _ _, _, h | .forallE _ _, _, h =>
    Nat.max_le.mpr ⟨sc_range h.1,Nat.sub_le_iff_le_add.mpr (sc_range h.2)⟩
  | .letE _ _ _, _, h => Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨sc_range h.1,sc_range h.2.1⟩,Nat.sub_le_iff_le_add.mpr (sc_range h.2.2)⟩
  | .proj _ _ e, _, h => sc_range (e := e) h
  | .fvar _, _, _ | .lit _, _, _ | .const _ _, _, _ | .sort _, _, _ => Nat.zero_le _

def bind (σ : Nat → Expr) (x y i : Nat) := if i = x then Expr.fvar y else σ i

theorem abs_same {I : Nat → Prop} (hy : ∀ z, I z → z ≠ y) :
    ∀ {e : Expr} {n : Nat}, Sc I n e → Expr.abstractAt y n e = e
  | .fvar i, _, h => if_neg (hy i h)
  | .app _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h => by
    simp only [Expr.abstractAt, abs_same hy h.1, abs_same hy h.2]
  | .letE _ _ _, _, h => by simp only [Expr.abstractAt, abs_same hy h.1, abs_same hy h.2.1, abs_same hy h.2.2]
  | .proj _ _ e, _, h => by simp only [Expr.abstractAt, abs_same (e := e) hy h]
  | .bvar _, _, _ | .lit _, _, _ | .const _ _, _, _ | .sort _, _, _ => rfl

section Map
variable (sc : ∀ x, Sc (ids Δ) 0 (σ x))
include sc

theorem plug_abs (hy : Δ.fresh y = true) (x : Nat) (e : Expr) (n : Nat) :
    plug σ (Expr.abstractAt x n e) = Expr.abstractAt y n (plug (bind σ x y) e) := by
  induction e generalizing n with
  | fvar i =>
    by_cases hi : i = x
    · simp [plug, bind, Expr.abstractAt, hi]
    · simp only [plug, bind, Expr.abstractAt, hi, ↓reduceIte]
      exact (abs_same (fun _ => fresh_ne hy) ((sc i).mono (fun _ h => h) (Nat.zero_le n))).symm
  | _ => simp_all only [Expr.abstractAt, plug]

theorem plug_range (e : Expr) : (plug σ e).bvarRange = e.bvarRange := by
  induction e with
  | fvar i => exact Nat.eq_zero_of_le_zero (sc_range (sc i))
  | _ => simp_all only [plug, Expr.bvarRange]

theorem plug_lift (e : Expr) (n d : Nat) : plug σ (Expr.liftLoose n d e) = Expr.liftLoose n d (plug σ e) := by
  induction e generalizing n with
  | bvar i => simp only [Expr.liftLoose, plug]; split <;> rfl
  | fvar i => exact (Expr.liftLoose_of_range_le _ _ _ (Nat.le_trans (sc_range (sc i)) (Nat.zero_le _))).symm
  | _ => simp_all only [Expr.liftLoose, plug]

theorem plug_inst (e v : Expr) (n : Nat) : plug σ (Expr.instAt n v e) = Expr.instAt n (plug σ v) (plug σ e) := by
  induction e generalizing n with
  | bvar i => simp only [Expr.instAt, plug]; split <;> first | rfl | split <;> simp only [plug, plug_lift sc]
  | fvar i => exact (Expr.instAt_of_range_le _ _ _ (Nat.le_trans (sc_range (sc i)) (Nat.zero_le _))).symm
  | _ => simp_all only [Expr.instAt, plug]

theorem plug_pis {ps : List Expr} {t t' : Expr} (h : instPis ps t = some t') :
    instPis (ps.map (plug σ)) (plug σ t) = some (plug σ t') := by
  induction ps generalizing t with
  | nil => cases h; rfl
  | cons p ps ih =>
    cases t <;> simp only [instPis, reduceCtorEq] at h
    simp only [List.map_cons, plug, instPis, Expr.inst1, ← plug_inst sc]
    exact ih h

theorem plug_walk {s i j : Nat} {p : Bool} {fs : List Bool} {e t F : Expr}
    (h : projWalk s e p fs i j t = some F) :
    projWalk s (plug σ e) p fs i j (plug σ t) = some (plug σ F) := by
  induction i generalizing t j with
  | zero =>
    cases t <;> simp only [projWalk, reduceCtorEq] at h
    split at h
    · contradiction
    · cases h; simp_all only [plug, projWalk, Bool.false_eq_true, ↓reduceIte]
  | succ i ih =>
    cases t <;> simp only [projWalk, reduceCtorEq] at h
    split at h
    · contradiction
    · rename_i hn
      simp only [plug, projWalk, plug_range sc, hn, ↓reduceIte]
      have u := ih h
      rw [Expr.inst1, plug_inst sc] at u
      exact u

theorem plug_proj {s i : Nat} {ps : List Expr} {us : List Level} {e F : Expr}
    (closed : AllShut env.consts) (h : projType env s us ps e i = some F) :
    projType env s us (ps.map (plug σ)) (plug σ e) i = some (plug σ F) := by
  unfold projType at h ⊢
  split at h <;> try contradiction
  rename_i pair hp
  split at h <;> try contradiction
  rename_i ci hk
  split at h <;> try contradiction
  rename_i len
  split at h <;> try contradiction
  rename_i t ht
  have u := plug_pis sc ht
  rw [plug_closed _ ((sc_instLevels _ _).2 (type_shut closed _ _ hk))] at u
  simp only [hp, hk, List.length_map, len, ↓reduceIte, u]
  exact plug_walk sc h

end Map

theorem plug_apps (σ : Nat → Expr) (f : Expr) (as : List Expr) :
    plug σ (Expr.mkApps f as) = Expr.mkApps (plug σ f) (as.map (plug σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)


/-- Transport a declaration to the new variable name and substitute in its type and value. -/
def move (σ : Nat → Expr) (y : Nat) : LDecl → LDecl
  | .cdecl _ A => .cdecl y (plug σ A)
  | .ldecl _ A v => .ldecl y (plug σ A) (plug σ v)

theorem move_id (σ : Nat → Expr) (y : Nat) (d : LDecl) : (move σ y d).id = y := by cases d <;> rfl

/-- An imported proof can be used in every local context. A local variable maps
to the corresponding local declaration, so zeta reduction still works. -/
structure Realizes (env : Env) (Γ Δ : LCtx) (σ : Nat → Expr) : Prop where
  sc : ∀ x, Sc (ids Δ) 0 (σ x)
  get : ∀ d ∈ Γ, (∃ y, σ d.id = .fvar y ∧ Δ.find? y = some (move σ y d)) ∨
    (∃ x A, d = .cdecl x A ∧ ∀ Θ, LowTyped ⟨env, []⟩ Θ (σ x) (plug σ A))

theorem Realizes.extend (h : Realizes env Γ Δ σ) (ok : CtxOk Γ) (d : LDecl)
    (hx : Γ.fresh d.id = true) (hy : Δ.fresh y = true) (hd : KernelModel.LDecl.Sc (ids Γ) d) :
    Realizes env (d :: Γ) (move σ y d :: Δ) (bind σ d.id y) := by
  have old : ∀ i, ids Γ i → bind σ d.id y i = σ i := fun _ hi => if_neg (fresh_ne hx hi)
  constructor
  · intro i
    unfold bind
    split
    · exact ⟨_,List.mem_cons_self,move_id _ _ _⟩
    · exact (h.sc i).mono (fun _ hi => ids_cons.mpr (.inr hi)) (Nat.le_refl _)
  · intro e he
    have same : move (bind σ d.id y) y d = move σ y d := by
      cases d with
      | cdecl => simp only [move, plug_same old hd]
      | ldecl => simp only [move, plug_same old hd.1, plug_same old hd.2]
    rcases List.mem_cons.mp he with rfl | he
    · refine .inl ⟨y, by simp [bind], ?_⟩
      rw [same, LCtx.find?, List.find?_cons_of_pos]
      rw [move_id, beq_self_eq_true]
    · have sc := ok.sc _ he
      rcases h.get e he with ⟨z,hz,find⟩ | ⟨x,A,rfl,t⟩
      · have ne : z ≠ y := fresh_ne hy ⟨_,(find_mem find).1,move_id _ _ _⟩
        refine .inl ⟨z,(old _ ⟨_,he,rfl⟩).trans hz, ?_⟩
        have mv : move (bind σ d.id y) z e = move σ z e := by
          cases e with
          | cdecl => simp only [move, plug_same old sc]
          | ldecl => simp only [move, plug_same old sc.1, plug_same old sc.2]
        rw [mv, LCtx.find?, List.find?_cons_of_neg]
        · exact find
        · rw [move_id, beq_iff_eq]; exact Ne.symm ne
      · refine .inr ⟨x,A,rfl,?_⟩
        rw [old x ⟨_,he,rfl⟩, plug_same old (show Sc (ids Γ) 0 A from sc)]
        exact t

theorem new_name (Δ : LCtx) : ∃ y, Δ.fresh y = true := by
  suffices ∃ y, ∀ d ∈ Δ, d.id < y by
    obtain ⟨y,h⟩ := this
    exact ⟨y,List.all_eq_true.mpr fun d hd => bne_iff_ne.mpr (Nat.ne_of_lt (h d hd))⟩
  induction Δ with
  | nil => exact ⟨0,by simp⟩
  | cons d Δ ih =>
    obtain ⟨y,h⟩ := ih
    refine ⟨max (d.id+1) y, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := h _ he; omega

set_option maxHeartbeats 1200000 in
theorem substitute (closed : AllShut env.consts) (h : EqIn LowSort ⟨env, []⟩ Γ a b A)
    (ok : CtxOk Γ) (r : Realizes env Γ Δ σ) :
    EqIn LowSort ⟨env, []⟩ Δ (plug σ a) (plug σ b) (plug σ A) := by
  induction h generalizing Δ σ with
  | symm _ i => exact .symm (i ok r)
  | trans _ _ i j => exact .trans (i ok r) (j ok r)
  | convType _ _ i j => exact .convType (i ok r) (j ok r)
  | @fvar Γ x d f =>
    obtain ⟨hd,rfl⟩ := find_mem f
    rcases r.get d hd with ⟨z,hz,find⟩ | ⟨x,A,rfl,t⟩
    · rw [plug, hz]
      cases d <;> exact .fvar find
    · exact t _
  | sort s p => exact .sort s p
  | const f l u =>
    rw [plug_closed _ ((sc_instLevels _ _).2 (type_shut closed _ _ f))]
    exact .const f l u
  | app _ _ i j =>
    rw [Expr.inst1, plug_inst r.sc]
    exact .app (i ok r) (j ok r)
  | @lam Γ x A A' u b b' B hx hA _ i j =>
    obtain ⟨y,hy⟩ := new_name Δ
    have sa := (wellScoped closed hA ok).1
    have body := j ⟨ok,hx,sa⟩ (r.extend ok (.cdecl x A) hx hy sa)
    simp only [plug,plug_abs r.sc hy]
    exact .lam hy (i ok r) body
  | @forallE Γ x A A' u b b' v hx hA _ i j =>
    obtain ⟨y,hy⟩ := new_name Δ
    have sa := (wellScoped closed hA ok).1
    have body := j ⟨ok,hx,sa⟩ (r.extend ok (.cdecl x A) hx hy sa)
    simp only [plug,plug_abs r.sc hy]
    exact .forallE hy (i ok r) body
  | @letE Γ x A u v b B hx hA hv _ i j k =>
    obtain ⟨y,hy⟩ := new_name Δ
    have sa := (wellScoped closed hA ok).1
    have sv := (wellScoped closed hv ok).1
    have body := k ⟨ok,hx,sa,sv⟩ (r.extend ok (.ldecl x A v) hx hy ⟨sa,sv⟩)
    simp only [plug,Expr.inst1,plug_inst r.sc,plug_abs r.sc hy]
    exact .letE hy (i ok r) (j ok r) body
  | lit f => exact .lit f
  | proj _ hf i =>
    have u := i ok r
    rw [plug_apps] at u
    exact .proj u (plug_proj r.sc closed hf)
  | beta _ _ i j =>
    simp only [Expr.inst1,plug_inst r.sc]
    exact .beta (i ok r) (j ok r)
  | delta f l _ i =>
    rw [plug_closed _ ((sc_instLevels _ _).2 (body_shut closed f))]
    exact .delta f l (i ok r)
  | zetaLet _ i =>
    rw [Expr.inst1,plug_inst r.sc]
    exact .zetaLet (i ok r)
  | zetaFVar hf =>
    rcases r.get _ (find_mem hf).1 with ⟨z,hz,find⟩ | ⟨_,_,eq,_⟩
    · simp only [LDecl.id] at hz
      rw [plug,hz]
      exact .zetaFVar find
    · contradiction
  | @iota Γ rn us ps ri pre k cus args extra rule A f g len n m _ i =>
    have u := i ok r
    have shut := plug_closed σ ((sc_instLevels ps us).2 (rule_shut closed f g))
    simp only [plug_apps, List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop, shut] at u ⊢
    exact .iota (pre := pre.map (plug σ)) (cargs := args.map (plug σ)) (extra := extra.map (plug σ))
      f g len (by simpa using n) (by simpa using m) u
  | @projStruct Γ s i k us args info f A hs hf _ j =>
    have u := j ok r
    simp only [plug, plug_apps] at u ⊢
    exact .projStruct (cargs := args.map (plug σ)) hs (by rw [List.getElem?_map,hf]; rfl) u
  | natLitSucc hn _ i => exact .natLitSucc hn (i ok r)
  | natLitZero hn _ i => exact .natLitZero hn (i ok r)
  | sortEq u p _ i => exact .sortEq u p (i ok r)
  | constLevels u p _ i => exact .constLevels u p (i ok r)
  | etaLam _ i =>
    simp only [plug,plug_lift r.sc]
    exact .etaLam (i ok r)
  | proofIrrel _ _ _ i j k => exact .proofIrrel (i ok r) (j ok r) (k ok r)

/-- Closed proofs are reusable even underneath a child's local binders. -/
theorem weaken (closed : AllShut env.consts) (h : LowTyped ⟨env, []⟩ [] a A) (Δ : LCtx) :
    LowTyped ⟨env, []⟩ Δ a A := by
  have lift : Realizes env [] Δ (fun _ => .sort .zero) := ⟨fun _ => trivial, by simp⟩
  have u := substitute closed h trivial lift
  obtain ⟨s,_,t⟩ := wellScoped closed h trivial
  have empty : ∀ i, ids [] i → False := by simp [ids]
  rw [plug_closed _ (s.mono empty (Nat.le_refl _)), plug_closed _ (t.mono empty (Nat.le_refl _))] at u
  exact u

/-- The import context consists of declarations whose types already have closed proofs. -/
def Proved (env : Env) (A : Expr) := ∃ pf, LowTyped ⟨env, []⟩ [] pf A

theorem cut (closed : AllShut env.consts) (ok : CtxOk Γ)
    (parents : ∀ d ∈ Γ, ∃ x T, d = .cdecl x T ∧ Proved env T)
    (h : LowTyped ⟨env, []⟩ Γ a A) (goal : Shut A) : Proved env A := by
  classical
  have choose : ∀ x, ∃ p, Sc (ids []) 0 p ∧
      ∀ d ∈ Γ, d.id = x → LowTyped ⟨env, []⟩ [] p d.ty := by
    intro x
    by_cases ex : ∃ d ∈ Γ, d.id = x
    · obtain ⟨d,hd,rfl⟩ := ex
      obtain ⟨i,T,rfl,p,t⟩ := parents d hd
      refine ⟨p,(wellScoped closed t trivial).1, fun e he eq => ?_⟩
      have uniq : ∀ {L : LCtx}, CtxOk L → ∀ d ∈ L, L.find? d.id = some d := by
        intro L hL
        induction L with
        | nil => simp
        | cons a L ih =>
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · simp [LCtx.find?]
          · unfold LCtx.find?
            rw [List.find?_cons_of_neg]
            · exact ih hL.1 _ hb
            · rw [beq_iff_eq]; exact Ne.symm (fresh_ne hL.2.1 ⟨_,hb,rfl⟩)
      have ee := uniq ok _ he
      rw [eq, uniq ok _ hd] at ee
      cases Option.some.inj ee
      exact t
    · exact ⟨.sort .zero,trivial,fun d hd eq => (ex ⟨_,hd,eq⟩).elim⟩
  obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice choose
  have r : Realizes env Γ [] σ := by
    refine ⟨fun x => (hσ x).1, fun d hd => ?_⟩
    obtain ⟨x,T,rfl,_⟩ := parents d hd
    have ht : LowTyped ⟨env, []⟩ [] (σ x) T := (hσ x).2 _ hd rfl
    have st := (wellScoped closed ht trivial).2.2
    have shut : Shut T := st.mono (by simp [ids]) (Nat.le_refl _)
    exact .inr ⟨x,T,rfl,fun Θ => by rw [plug_closed _ shut]; exact weaken closed ht Θ⟩
  have u := substitute closed h ok r
  rw [plug_closed _ goal] at u
  exact ⟨_,u⟩

end PanZk.ZkLean.PortCut

#assert_std_axioms
  PanZk.ZkLean.PortCut.substitute
  PanZk.ZkLean.PortCut.weaken
  PanZk.ZkLean.PortCut.cut

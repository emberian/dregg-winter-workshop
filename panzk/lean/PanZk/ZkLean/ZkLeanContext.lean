import PanZk.ZkLean.ZkLeanRun

/-!
# `PanZk.ZkLean.ZkLeanContext`: local contexts, read down the cut table

A context is named by the cut handle of its `CTX` record, and that record names its parent the same
way. `ctxOf` reads the declarations off by recursion on the rank, which the parent's premise check
makes strictly smaller. `CtxOk` is what a `CTX` record must satisfy for the reading to be a context in
the calculus' sense: the parent is a `CTX` record of the table, and every variable is below the
record's bound, so a declaration above the bound is fresh. The three rows of `R_8` that build
contexts and the two that look a variable up are proved against it.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

section Read
variable (E : Nat → Expr) (mem : Heap) (b : BitVec 64)

/-- The fact record at cut handle `i`. -/
abbrev cutRec (i : BitVec 64) : Hash256 := readHash4 mem (cutPtr mem b i)

/-- The declaration a `CTX` record adds: `x : E a`, or `x : E a := E b` when its kind is `2`. -/
def ctxDeclOf (r : Hash256) : LDecl :=
  if factN3 r = 2#64 then .ldecl (factLo r).toNat (E (factA r).toNat) (E (factB r).toNat)
  else .cdecl (factLo r).toNat (E (factA r).toNat)

/-- The context of a `CTX` record. -/
def ctxOf (r : Hash256) : LCtx :=
  if factCls r = 2#64 ∧ factN3 r ≠ 0#64 then
    ctxDeclOf E r :: (if (factRank (cutRec mem b (factG r))).toNat < (factRank r).toNat then ctxOf (cutRec mem b (factG r)) else [])
  else []
termination_by (factRank r).toNat
decreasing_by assumption

/-- The context at handle `g`: that of the record in slot `g`, and the empty one outside the table. -/
def ctxAt (g : Nat) : LCtx := if g < nCut mem b then ctxOf E mem b (cutRec mem b (BitVec.ofNat 64 g)) else []

/-- A `CTX` record that extends a context extends one of the table, of smaller rank, and all its
variables are below its bound. -/
structure CtxOk (r : Hash256) : Prop where
  kind : factN3 r = 0#64 ∨ factN3 r = 1#64 ∨ factN3 r = 2#64
  parent : factN3 r ≠ 0#64 → (factG r).toNat < nCut mem b ∧
    (factRank (cutRec mem b (factG r))).toNat < (factRank r).toNat ∧
    (ctxAt E mem b (factG r).toNat).fresh (factLo r).toNat = true
  localId : factN3 r ≠ 0#64 → (factLo r).toNat < importFVarBase.toNat
  bound : ∀ d ∈ ctxOf E mem b r, d.id < (factHi r).toNat

variable {E mem b}

theorem ctxDeclOf_id (r : Hash256) : (ctxDeclOf E r).id = (factLo r).toNat := by
  unfold ctxDeclOf; split <;> rfl

theorem ctxOf_nil {r : Hash256} (h : factN3 r = 0#64) : ctxOf E mem b r = [] := by
  rw [ctxOf, ite_eq_right]; intro h'; exact h'.2 h

theorem ctxOf_cons {r : Hash256} (hcls : factCls r = 2#64) (hn : factN3 r ≠ 0#64) (hok : CtxOk E mem b r) :
    ctxOf E mem b r = ctxDeclOf E r :: ctxAt E mem b (factG r).toNat := by
  obtain ⟨h1, h2, _⟩ := hok.parent hn
  rw [ctxOf, ite_eq_left ⟨hcls, hn⟩, ite_eq_left h2, ctxAt, ite_eq_left h1, bv64_ofNat_toNat]

end Read

/-- A variable above every variable of a context is fresh in it. -/
theorem fresh_of_bound {Γ : LCtx} {x : Nat} (h : ∀ d ∈ Γ, d.id < x) : Γ.fresh x = true := by
  unfold LCtx.fresh
  rw [List.all_eq_true]
  intro d hd
  have := h d hd
  simp only [bne_iff_ne, ne_eq]; omega

section Rows
variable {E : Nat → Expr} {mem : Heap} {b : BitVec 64}

/-- What a cited `CTX` premise brings: it is the record in slot `factC`, and it is `CtxOk`. -/
structure CtxPrem (E : Nat → Expr) (mem : Heap) (b : BitVec 64) (r : Hash256) : Prop where
  cls : factCls r = 2#64
  inTab : (factC r).toNat < nCut mem b
  slot : cutRec mem b (factC r) = r
  ok : CtxOk E mem b r

/-- The context at a cited premise's handle is the premise's context. -/
theorem CtxPrem.at {r : Hash256} (h : CtxPrem E mem b r) : ctxAt E mem b (factC r).toNat = ctxOf E mem b r := by
  rw [ctxAt, ite_eq_left h.inTab, bv64_ofNat_toNat, h.slot]

/-- Row `4`: the empty context. -/
theorem ctxNil_ok {r : Hash256} (n3 : factN3 r = 0#64) : CtxOk E mem b r :=
  ⟨Or.inl n3, fun h => absurd n3 h, fun h => absurd n3 h, fun d hd => by rw [ctxOf_nil n3] at hd; exact absurd hd (by simp)⟩

/-- Row `5`: a declaration above the parent's bound. -/
theorem ctxDecl_ok {r p : Hash256} (cls : factCls r = 2#64) (n3 : factN3 r = 1#64 ∨ factN3 r = 2#64)
    (hp : CtxPrem E mem b p) (rank : (factRank p).toNat < (factRank r).toNat) (g : factG r = factC p)
    (above : (factHi p).toNat ≤ (factLo r).toNat) (localId : (factLo r).toNat < importFVarBase.toNat)
    (bound : factHi r = factLo r + 1#64) : CtxOk E mem b r := by
  have hat : ctxAt E mem b (factG r).toNat = ctxOf E mem b p := by rw [g, hp.at]
  have hlt : ∀ d ∈ ctxAt E mem b (factG r).toNat, d.id < (factLo r).toNat := by
    intro d hd; rw [hat] at hd; exact Nat.lt_of_lt_of_le (hp.ok.bound d hd) above
  have hn : factN3 r ≠ 0#64 := by rcases n3 with h | h <;> rw [h] <;> decide
  have hpar : (factG r).toNat < nCut mem b ∧ (factRank (cutRec mem b (factG r))).toNat < (factRank r).toNat ∧
      (ctxAt E mem b (factG r).toNat).fresh (factLo r).toNat = true :=
    ⟨by rw [g]; exact hp.inTab, by rw [g, hp.slot]; exact rank, fresh_of_bound hlt⟩
  have hhi : (factHi r).toNat = (factLo r).toNat + 1 := by
    rw [bound]; exact toNat_succW (by have := lo32_bound r.2.2.2; exact Nat.lt_of_lt_of_le this (by decide))
  refine ⟨Or.inr n3, fun _ => hpar, fun _ => localId, ?_⟩
  intro d hd
  rw [ctxOf, ite_eq_left ⟨cls, hn⟩, ite_eq_left hpar.2.1] at hd
  rcases List.mem_cons.mp hd with rfl | hd
  · rw [ctxDeclOf_id, hhi]; exact Nat.lt_succ_self _
  · have : d ∈ ctxAt E mem b (factG r).toNat := by rw [ctxAt, ite_eq_left hpar.1, bv64_ofNat_toNat]; exact hd
    have := hlt d this; omega

/-- What a `MEM` record says: variable `factLo` is declared in the context `factG`, with type `E a`, and
as a definition with value `E b` when its kind is `2`. -/
def MemSem (Δ : LCtx) (E : Nat → Expr) (mem : Heap) (b : BitVec 64) (r : Hash256) : Prop :=
  ∃ d : LDecl, (ctxAt E mem b (factG r).toNat ++ Δ : LCtx).find? (factLo r).toNat = some d ∧ d.ty = E (factA r).toNat ∧
    (factHi r = 2#64 → d = .ldecl (factLo r).toNat (E (factA r).toNat) (E (factB r).toNat))

/-- Row `6`: the newest declaration of the cited context. -/
theorem memHere_ok {Δ : LCtx} {r p : Hash256} (hp : CtxPrem E mem b p) (g : factG r = factC p) (pn3 : factN3 p ≠ 0#64)
    (x : factLo r = factLo p) (kind : factHi r = factN3 p) (a : factA r = factA p) (b' : factB r = factB p) :
    MemSem Δ E mem b r := by
  refine ⟨ctxDeclOf E p, ?_, ?_, ?_⟩
  · rw [g, hp.at, ctxOf_cons hp.cls pn3 hp.ok, List.cons_append, x]
    unfold LCtx.find?
    rw [List.find?_cons_of_pos]
    rw [ctxDeclOf_id, beq_self_eq_true]
  · rw [a]; unfold ctxDeclOf; split <;> rfl
  · intro h2
    rw [kind] at h2
    rw [x, a, b']; unfold ctxDeclOf; rw [ite_eq_left h2]

/-- Row `7`: a declaration of the parent, under one of another name. -/
theorem memThere_ok {Δ : LCtx} {r p q : Hash256} (hp : CtxPrem E mem b p) (g : factG r = factC p) (pn3 : factN3 p ≠ 0#64)
    (x : factLo r ≠ factLo p) (hq : MemSem Δ E mem b q) (qg : factG q = factG p)
    (ab : r.2.2.1 = q.2.2.1) (xk : r.2.2.2 = q.2.2.2) : MemSem Δ E mem b r := by
  obtain ⟨d, hf, ht, hv⟩ := hq
  have hx : factLo r = factLo q := by show lo32 _ = lo32 _; rw [xk]
  have hh : factHi r = factHi q := by show hi32 _ = hi32 _; rw [xk]
  have ha : factA r = factA q := by show lo32 _ = lo32 _; rw [ab]
  have hb : factB r = factB q := by show hi32 _ = hi32 _; rw [ab]
  refine ⟨d, ?_, by rw [ha]; exact ht, fun h => by rw [hx, ha, hb]; exact hv (hh.symm.trans h)⟩
  rw [g, hp.at, ctxOf_cons hp.cls pn3 hp.ok, List.cons_append, ← qg]
  unfold LCtx.find? at hf ⊢
  rw [List.find?_cons_of_neg, hx]
  · exact hf
  · rw [ctxDeclOf_id, beq_iff_eq]
    exact fun h => x (BitVec.eq_of_toNat_eq h.symm)

end Rows

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.ctxDecl_ok
  PanZk.ZkLean.SemVmBookSound.memHere_ok
  PanZk.ZkLean.SemVmBookSound.memThere_ok

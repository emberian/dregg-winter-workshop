/-
# PanZk.ZkLean.Flat — the flat ZkLean certificate and its soundness

The circuit's witness is three write-once tables of natural-number tuples:

* **levels** `L` (4 fields: `tag ch1 ch2 val`): `zero`, `succ`, `max`, `imax` over earlier
  entries, each carrying its value `val` (levels are closed, so a level is its value);
* **expressions** `E` (10 fields: `tag d1 ch1 ch2 ch3 d2 l1 l2 rng fvb`): one kernel `Expr` node
  per entry, children at smaller handles, with an upper bound `rng` on its loose bound variable
  range and `fvb` on its free variables, each checked against the children's (`RangeWF`);
* **facts** `F` (17 fields: `cls g p1 … p7 a b c d n1 n2 n3 n4`): one judgement per row, its
  premises `p1 … p7` (and context `g`) at smaller row indices.

A fact row has a class (`cls`):

| cls | meaning |
|-----|---------|
| 0 `CONV` | `DefEq T Γ a b c` with `Γ = ctx g`: `a ≡ b` at type `c` |
| 1 `TY`   | `HasType T Γ a b` |
| 2 `CTX`  | a local-context node (`nil`, `cdecl x a`, `ldecl x a b` over parent `p1`) |
| 3 `MEM`  | `(ctx g).find? n1 = (ctx p1).head?` |
| 4 `OP`   | `instAt` / `liftLoose` / `abstractAt` of `a` is `b` (one row when `a`'s bounds show it unchanged) |
| 5 `IW`   | a prefix of an iota redex, built one argument at a time |
| 6 `IS`   | a public iota schema (recursor, constructor, rule right-hand side, arities) |
| 7 `AXC`  | a public `δ` fact: `a` is a constant whose definition unfolds to `b` (no type) |
| 8 `AXT`  | a public constant-typing fact `∀ Γ, HasType T Γ a b` |
| 9 `GOAL` | `HasType T [] a b` |

Each private row satisfies the atoms of one *kind* (`factKinds`), a `SlabDsl` row program over the
row's fields and its reads of the rows/entries it names. `rowSem_of_kind` proves every kind
establishes `RowSem` of its row from `RowSem` of earlier rows; `flat_sound` closes the induction.
-/
import PanZk.ZkLean.ConvCert
import PanZk.ZkLean.SlabDsl

namespace PanZk.ZkLean.Flat

open PanZk.ZkLean
open PanZk.ZkLean.Slab

set_option autoImplicit false

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]
theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-! ## Denotations -/

/-- The level at handle `h` (children must be earlier; anything else reads as `zero`). -/
def denL (L : Nat → Nat → Nat) (h : Nat) : Level :=
  if L h 0 = 1 then
    .succ (if L h 1 < h then denL L (L h 1) else .zero)
  else if L h 0 = 2 then
    .max (if L h 1 < h then denL L (L h 1) else .zero) (if L h 2 < h then denL L (L h 2) else .zero)
  else if L h 0 = 3 then
    .imax (if L h 1 < h then denL L (L h 1) else .zero) (if L h 2 < h then denL L (L h 2) else .zero)
  else .zero
termination_by h
decreasing_by all_goals assumption

def lvls (L : Nat → Nat → Nat) (n l1 l2 : Nat) : List Level :=
  if n = 0 then [] else if n = 1 then [denL L l1] else [denL L l1, denL L l2]

/-- The expression at handle `h`. -/
def denE (L E : Nat → Nat → Nat) (h : Nat) : Expr :=
  if E h 0 = 0 then .bvar (E h 1)
  else if E h 0 = 1 then .fvar (E h 1)
  else if E h 0 = 2 then .sort (denL L (E h 6))
  else if E h 0 = 3 then .const (E h 1) (lvls L (E h 5) (E h 6) (E h 7))
  else if E h 0 = 4 then
    .app (if E h 2 < h then denE L E (E h 2) else .bvar 0) (if E h 3 < h then denE L E (E h 3) else .bvar 0)
  else if E h 0 = 5 then
    .lam (if E h 2 < h then denE L E (E h 2) else .bvar 0) (if E h 3 < h then denE L E (E h 3) else .bvar 0)
  else if E h 0 = 6 then
    .forallE (if E h 2 < h then denE L E (E h 2) else .bvar 0)
      (if E h 3 < h then denE L E (E h 3) else .bvar 0)
  else if E h 0 = 7 then
    .letE (if E h 2 < h then denE L E (E h 2) else .bvar 0) (if E h 3 < h then denE L E (E h 3) else .bvar 0)
      (if E h 4 < h then denE L E (E h 4) else .bvar 0)
  else if E h 0 = 8 then .lit (.natVal (E h 1))
  else if E h 0 = 9 then .proj (E h 1) (E h 5) (if E h 2 < h then denE L E (E h 2) else .bvar 0)
  else .bvar 0
termination_by h
decreasing_by all_goals assumption

/-- The local context of fact row `r` (`n3 = 1`: `cdecl n1 a`, `n3 = 2`: `ldecl n1 a b`, over the
context of row `p1`). -/
def denC (L E F : Nat → Nat → Nat) (r : Nat) : LCtx :=
  if F r 15 = 1 then
    .cdecl (F r 13) (denE L E (F r 9)) :: (if F r 2 < r then denC L E F (F r 2) else [])
  else if F r 15 = 2 then
    .ldecl (F r 13) (denE L E (F r 9)) (denE L E (F r 10)) :: (if F r 2 < r then denC L E F (F r 2) else [])
  else []
termination_by r
decreasing_by all_goals assumption

/-- `0`: instantiate cutoff `cut` with `v`; `1`: lift by `k` above `cut`; `2`: abstract `fvar k` to `bvar cut`. -/
def opApply (tag k : Nat) (v : Expr) (cut : Nat) (e : Expr) : Expr :=
  if tag = 0 then Expr.instAt cut v e
  else if tag = 1 then Expr.liftLoose cut k e
  else Expr.abstractAt k cut e

structure Tabs where
  L : Nat → Nat → Nat
  E : Nat → Nat → Nat
  F : Nat → Nat → Nat

section Sem
variable (T : TCtx) (tb : Tabs)

abbrev Tabs.dE (h : Nat) : Expr := denE tb.L tb.E h
abbrev Tabs.dC (r : Nat) : LCtx := denC tb.L tb.E tb.F r

/-- A public iota schema row: `a = const r us`, `c = const k cus`, `b` the rule's right-hand
side, `n1` the number of arguments before the major premise, `n2` the constructor's arguments,
`n3` how many leading arguments the right-hand side keeps, `n4` the parameters it drops from the
constructor's arguments. -/
def SchemaSem (σ : Nat) : Prop :=
  ∃ (rn kn : Nat) (us cus : List Level) (lps : List Nat) (ri : RecInfo) (rule : RecRule),
    tb.dE (tb.F σ 9) = .const rn us ∧ tb.dE (tb.F σ 11) = .const kn cus ∧
    T.env.recInfo? rn = some (lps, ri) ∧ List.find? (fun rr => rr.ctor == kn) ri.rules = some rule ∧
    us.length = lps.length ∧
    tb.F σ 13 = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
    tb.F σ 14 = ri.nparams + rule.nfields ∧
    tb.F σ 15 = ri.nparams + ri.nmotives + ri.nminors ∧
    tb.F σ 16 = ri.nparams ∧
    tb.dE (tb.F σ 10) = rule.rhs.instLevels lps us

/-- An iota walk row after `n1` arguments: `a = r pre`, `c = k cargs`, `b = rhs kept`. -/
def WalkSem (r : Nat) : Prop :=
  let σ := tb.F r 2
  tb.F σ 0 = 6 ∧
  ∃ (pre cargs : List Expr), pre.length = min (tb.F r 13) (tb.F σ 13) ∧
    cargs.length = tb.F r 13 - tb.F σ 13 ∧
    tb.dE (tb.F r 9) = Expr.mkApps (tb.dE (tb.F σ 9)) pre ∧
    tb.dE (tb.F r 11) = Expr.mkApps (tb.dE (tb.F σ 11)) cargs ∧
    tb.dE (tb.F r 10) = Expr.mkApps (tb.dE (tb.F σ 10)) (pre.take (tb.F σ 15) ++ cargs.drop (tb.F σ 16))

def CtxSem (r : Nat) : Prop :=
  tb.F r 15 ≤ 2 ∧ (∀ d ∈ tb.dC r, d.id < tb.F r 14) ∧
  (tb.F r 15 ≠ 0 → tb.F r 2 < r ∧ (tb.dC (tb.F r 2)).fresh (tb.F r 13) = true)

/-- A public `δ` row: `a = const c us` and `b` is the value of the definition `c` at `us`. -/
def DeltaSem (r : Nat) : Prop :=
  ∃ (c : Nat) (us : List Level) (lps : List Nat) (v : Expr),
    tb.dE (tb.F r 9) = .const c us ∧ T.env.defnVal? c = some (lps, v) ∧ us.length = lps.length ∧
    tb.dE (tb.F r 10) = v.instLevels lps us

/-- What fact row `r` asserts. -/
def RowSem (r : Nat) : Prop :=
  if tb.F r 0 = 0 then DefEq T (tb.dC (tb.F r 1)) (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10)) (tb.dE (tb.F r 11))
  else if tb.F r 0 = 1 then HasType T (tb.dC (tb.F r 1)) (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10))
  else if tb.F r 0 = 2 then CtxSem tb r
  else if tb.F r 0 = 3 then (tb.dC (tb.F r 1)).find? (tb.F r 13) = (tb.dC (tb.F r 2)).head?
  else if tb.F r 0 = 4 then
    opApply (tb.F r 13) (tb.F r 14) (tb.dE (tb.F r 11)) (tb.F r 15) (tb.dE (tb.F r 9)) = tb.dE (tb.F r 10)
  else if tb.F r 0 = 5 then WalkSem tb r
  else if tb.F r 0 = 6 then SchemaSem T tb r
  else if tb.F r 0 = 7 then DeltaSem T tb r
  else if tb.F r 0 = 8 then ∀ Γ, HasType T Γ (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10))
  else if tb.F r 0 = 9 then HasType T [] (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10))
  else True

theorem rowSem_conv {r : Nat} (h : tb.F r 0 = 0) :
    RowSem T tb r ↔
      DefEq T (tb.dC (tb.F r 1)) (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10)) (tb.dE (tb.F r 11)) := by
  simp [RowSem, h]
theorem rowSem_ty {r : Nat} (h : tb.F r 0 = 1) :
    RowSem T tb r ↔ HasType T (tb.dC (tb.F r 1)) (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10)) := by
  simp [RowSem, h]
theorem rowSem_ctx {r : Nat} (h : tb.F r 0 = 2) : RowSem T tb r ↔ CtxSem tb r := by
  simp [RowSem, h]
theorem rowSem_mem {r : Nat} (h : tb.F r 0 = 3) :
    RowSem T tb r ↔ (tb.dC (tb.F r 1)).find? (tb.F r 13) = (tb.dC (tb.F r 2)).head? := by
  simp [RowSem, h]
theorem rowSem_op {r : Nat} (h : tb.F r 0 = 4) :
    RowSem T tb r ↔
      opApply (tb.F r 13) (tb.F r 14) (tb.dE (tb.F r 11)) (tb.F r 15) (tb.dE (tb.F r 9)) = tb.dE (tb.F r 10) := by
  simp [RowSem, h]
theorem rowSem_walk {r : Nat} (h : tb.F r 0 = 5) : RowSem T tb r ↔ WalkSem tb r := by
  simp [RowSem, h]
theorem rowSem_schema {r : Nat} (h : tb.F r 0 = 6) : RowSem T tb r ↔ SchemaSem T tb r := by
  simp [RowSem, h]
theorem rowSem_axc {r : Nat} (h : tb.F r 0 = 7) : RowSem T tb r ↔ DeltaSem T tb r := by
  simp [RowSem, h]
theorem rowSem_axt {r : Nat} (h : tb.F r 0 = 8) :
    RowSem T tb r ↔ ∀ Γ, HasType T Γ (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10)) := by
  simp [RowSem, h]
theorem rowSem_goal {r : Nat} (h : tb.F r 0 = 9) :
    RowSem T tb r ↔ HasType T [] (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10)) := by
  simp [RowSem, h]

end Sem

/-! ## Unfolding the denotations -/

section Unfold
variable (L E F : Nat → Nat → Nat)

theorem denL_succ {h : Nat} (ht : L h 0 = 1) (h1 : L h 1 < h) : denL L h = .succ (denL L (L h 1)) := by
  rw [denL]; simp [ht, h1]
theorem denL_max {h : Nat} (ht : L h 0 = 2) (h1 : L h 1 < h) (h2 : L h 2 < h) :
    denL L h = .max (denL L (L h 1)) (denL L (L h 2)) := by
  rw [denL]; simp [ht, h1, h2]
theorem denL_imax {h : Nat} (ht : L h 0 = 3) (h1 : L h 1 < h) (h2 : L h 2 < h) :
    denL L h = .imax (denL L (L h 1)) (denL L (L h 2)) := by
  rw [denL]; simp [ht, h1, h2]
theorem denL_zero {h : Nat} (ht : L h 0 = 0) : denL L h = .zero := by
  rw [denL]; simp [ht]

theorem denE_bvar {h : Nat} (ht : E h 0 = 0) : denE L E h = .bvar (E h 1) := by
  rw [denE]; simp [ht]
theorem denE_fvar {h : Nat} (ht : E h 0 = 1) : denE L E h = .fvar (E h 1) := by
  rw [denE]; simp [ht]
theorem denE_sort {h : Nat} (ht : E h 0 = 2) : denE L E h = .sort (denL L (E h 6)) := by
  rw [denE]; simp [ht]
theorem denE_const {h : Nat} (ht : E h 0 = 3) :
    denE L E h = .const (E h 1) (lvls L (E h 5) (E h 6) (E h 7)) := by
  rw [denE]; simp [ht]
theorem denE_app {h : Nat} (ht : E h 0 = 4) (h1 : E h 2 < h) (h2 : E h 3 < h) :
    denE L E h = .app (denE L E (E h 2)) (denE L E (E h 3)) := by
  rw [denE]; simp [ht, h1, h2]
theorem denE_lam {h : Nat} (ht : E h 0 = 5) (h1 : E h 2 < h) (h2 : E h 3 < h) :
    denE L E h = .lam (denE L E (E h 2)) (denE L E (E h 3)) := by
  rw [denE]; simp [ht, h1, h2]
theorem denE_forallE {h : Nat} (ht : E h 0 = 6) (h1 : E h 2 < h) (h2 : E h 3 < h) :
    denE L E h = .forallE (denE L E (E h 2)) (denE L E (E h 3)) := by
  rw [denE]; simp [ht, h1, h2]
theorem denE_letE {h : Nat} (ht : E h 0 = 7) (h1 : E h 2 < h) (h2 : E h 3 < h) (h3 : E h 4 < h) :
    denE L E h = .letE (denE L E (E h 2)) (denE L E (E h 3)) (denE L E (E h 4)) := by
  rw [denE]; simp [ht, h1, h2, h3]
theorem denE_lit {h : Nat} (ht : E h 0 = 8) : denE L E h = .lit (.natVal (E h 1)) := by
  rw [denE]; simp [ht]
theorem denE_proj {h : Nat} (ht : E h 0 = 9) (h1 : E h 2 < h) :
    denE L E h = .proj (E h 1) (E h 5) (denE L E (E h 2)) := by
  rw [denE]; simp [ht, h1]

theorem denC_cdecl {r : Nat} (ht : F r 15 = 1) (hp : F r 2 < r) :
    denC L E F r = .cdecl (F r 13) (denE L E (F r 9)) :: denC L E F (F r 2) := by
  rw [denC]; simp [ht, hp]
theorem denC_ldecl {r : Nat} (ht : F r 15 = 2) (hp : F r 2 < r) :
    denC L E F r = .ldecl (F r 13) (denE L E (F r 9)) (denE L E (F r 10)) :: denC L E F (F r 2) := by
  rw [denC]; simp [ht, hp]
theorem denC_nil {r : Nat} (ht : F r 15 = 0) : denC L E F r = [] := by
  rw [denC]; simp [ht]

end Unfold

/-! ## Levels: closed, and equal to their stored value -/

/-- The local rule of a level entry (what its kind's atoms give). -/
def LvlWF (L : Nat → Nat → Nat) (h : Nat) : Prop :=
  (L h 0 = 0 ∧ L h 3 = 0) ∨
  (L h 0 = 1 ∧ L h 1 < h ∧ L h 3 = L (L h 1) 3 + 1) ∨
  (L h 0 = 2 ∧ L h 1 < h ∧ L h 2 < h ∧ L h 3 = Nat.max (L (L h 1) 3) (L (L h 2) 3)) ∨
  (L h 0 = 3 ∧ L h 1 < h ∧ L h 2 < h ∧
    L h 3 = (if L (L h 2) 3 = 0 then 0 else Nat.max (L (L h 1) 3) (L (L h 2) 3)))

theorem denL_closed (L : Nat → Nat → Nat) (cap : Nat) (hwf : ∀ h < cap, LvlWF L h) :
    ∀ h < cap, (∀ σ, Level.eval σ (denL L h) = L h 3) ∧ Level.params (denL L h) = [] := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hc
    have ih : ∀ h' < h, (∀ σ, Level.eval σ (denL L h') = L h' 3) ∧ Level.params (denL L h') = [] :=
      fun h' hh => ih h' hh (Nat.lt_trans hh hc)
    rcases hwf h hc with ⟨ht, hv⟩ | ⟨ht, h1, hv⟩ | ⟨ht, h1, h2, hv⟩ | ⟨ht, h1, h2, hv⟩
    · rw [denL_zero L ht]; exact ⟨fun _ => by simp [Level.eval, hv], rfl⟩
    · rw [denL_succ L ht h1]
      obtain ⟨e1, p1⟩ := ih _ h1
      exact ⟨fun σ => by simp [Level.eval, e1 σ, hv], by simp [Level.params, p1]⟩
    · rw [denL_max L ht h1 h2]
      obtain ⟨e1, p1⟩ := ih _ h1
      obtain ⟨e2, p2⟩ := ih _ h2
      exact ⟨fun σ => by simp [Level.eval, e1 σ, e2 σ, hv], by simp [Level.params, p1, p2]⟩
    · rw [denL_imax L ht h1 h2]
      obtain ⟨e1, p1⟩ := ih _ h1
      obtain ⟨e2, p2⟩ := ih _ h2
      exact ⟨fun σ => by simp only [Level.eval, e1 σ, e2 σ, hv], by simp [Level.params, p1, p2]⟩

theorem paramsIn_nil_of_closed {l : Level} (h : Level.params l = []) : l.paramsIn [] = true := by
  simp [Level.paramsIn, h]

theorem equiv_of_val (L : Nat → Nat → Nat) (cap : Nat) (hwf : ∀ h < cap, LvlWF L h) {u v : Nat}
    (hu : u < cap) (hv : v < cap) (h : L u 3 = L v 3) :
    Level.equiv (denL L u) (denL L v) = true := by
  rw [Level.equiv_iff]
  intro σ
  rw [(denL_closed L cap hwf u hu).1 σ, (denL_closed L cap hwf v hv).1 σ, h]

theorem equiv_zero_of_val (L : Nat → Nat → Nat) (cap : Nat) (hwf : ∀ h < cap, LvlWF L h) {u : Nat}
    (hu : u < cap) (h : L u 3 = 0) : Level.equiv (denL L u) .zero = true := by
  rw [Level.equiv_iff]
  intro σ
  rw [(denL_closed L cap hwf u hu).1 σ, h]; rfl

/-! ## Expressions: children are earlier -/

def ExprWF (E : Nat → Nat → Nat) (h : Nat) : Prop :=
  ((E h 0 = 4 ∨ E h 0 = 5 ∨ E h 0 = 6 ∨ E h 0 = 7) → E h 2 < h ∧ E h 3 < h) ∧
  (E h 0 = 7 → E h 4 < h) ∧ (E h 0 = 9 → E h 2 < h)

/-! ## Expressions: range fields

Fields `8` and `9` of an entry bound its loose bound variables and its free variables: every
entry stores upper bounds no smaller than its children's (under a binder, the body's range less
one), checked locally against the children's fields. A substitution whose cutoff is at or above
an entry's range, or an abstraction of a variable at or above its free-variable bound, is then
the identity in one fact row (`kOpKeep`, `kOpAbsKeep`) instead of a walk of the subterm. -/

/-- Entry `h` bounds its expression's loose bound variables (field `8`) and free variables
(field `9`). -/
def RangeWF (L E : Nat → Nat → Nat) (h : Nat) : Prop :=
  (denE L E h).bvarRange ≤ E h 8 ∧ ∀ y, (denE L E h).hasFVarId y = true → y < E h 9

/-- The local range rule of entry `h`, over its children's range fields. -/
def ExprRangeLocal (E : Nat → Nat → Nat) (h : Nat) : Prop :=
  E h 0 ≤ 9 ∧ (E h 0 = 0 → E h 1 < E h 8) ∧ (E h 0 = 1 → E h 1 < E h 9) ∧
  (E h 0 = 4 → E (E h 2) 8 ≤ E h 8 ∧ E (E h 3) 8 ≤ E h 8 ∧ E (E h 2) 9 ≤ E h 9 ∧ E (E h 3) 9 ≤ E h 9) ∧
  ((E h 0 = 5 ∨ E h 0 = 6) →
    E (E h 2) 8 ≤ E h 8 ∧ E (E h 3) 8 ≤ E h 8 + 1 ∧ E (E h 2) 9 ≤ E h 9 ∧ E (E h 3) 9 ≤ E h 9) ∧
  (E h 0 = 7 → E (E h 2) 8 ≤ E h 8 ∧ E (E h 3) 8 ≤ E h 8 ∧ E (E h 4) 8 ≤ E h 8 + 1 ∧
    E (E h 2) 9 ≤ E h 9 ∧ E (E h 3) 9 ≤ E h 9 ∧ E (E h 4) 9 ≤ E h 9) ∧
  (E h 0 = 9 → E (E h 2) 8 ≤ E h 8 ∧ E (E h 2) 9 ≤ E h 9)

/-- Local range rules over well-formed entries give true bounds (induction on the handle). -/
theorem rangeWF_of_local (L E : Nat → Nat → Nat) (cap : Nat) (hwf : ∀ h < cap, ExprWF E h)
    (hloc : ∀ h < cap, ExprRangeLocal E h) : ∀ h < cap, RangeWF L E h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hh
    obtain ⟨hw1, hw2, hw3⟩ := hwf h hh
    obtain ⟨ht9, hb, hf, ha, hbi, hle, hpr⟩ := hloc h hh
    have tg : E h 0 = 0 ∨ E h 0 = 1 ∨ E h 0 = 2 ∨ E h 0 = 3 ∨ E h 0 = 4 ∨ E h 0 = 5 ∨ E h 0 = 6 ∨
        E h 0 = 7 ∨ E h 0 = 8 ∨ E h 0 = 9 := by omega
    rcases tg with t | t | t | t | t | t | t | t | t | t
    · rw [RangeWF, denE_bvar L E t]
      exact ⟨by simp only [Expr.bvarRange]; have := hb t; omega, fun y hy => by simp [Expr.hasFVarId] at hy⟩
    · rw [RangeWF, denE_fvar L E t]
      refine ⟨by simp [Expr.bvarRange], fun y hy => ?_⟩
      simp only [Expr.hasFVarId, beq_iff_eq] at hy
      have := hf t; omega
    · rw [RangeWF, denE_sort L E t]; exact ⟨by simp [Expr.bvarRange], fun y hy => by simp [Expr.hasFVarId] at hy⟩
    · rw [RangeWF, denE_const L E t]; exact ⟨by simp [Expr.bvarRange], fun y hy => by simp [Expr.hasFVarId] at hy⟩
    · obtain ⟨c1, c2⟩ := hw1 (Or.inl t)
      obtain ⟨r1, f1⟩ := ih _ c1 (by omega)
      obtain ⟨r2, f2⟩ := ih _ c2 (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := ha t
      rw [RangeWF, denE_app L E t c1 c2]
      refine ⟨by simp only [Expr.bvarRange]; omega, fun y hy => ?_⟩
      simp only [Expr.hasFVarId, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · have := f1 y hy; omega
      · have := f2 y hy; omega
    · obtain ⟨c1, c2⟩ := hw1 (Or.inr (Or.inl t))
      obtain ⟨r1, f1⟩ := ih _ c1 (by omega)
      obtain ⟨r2, f2⟩ := ih _ c2 (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := hbi (Or.inl t)
      rw [RangeWF, denE_lam L E t c1 c2]
      refine ⟨by simp only [Expr.bvarRange]; omega, fun y hy => ?_⟩
      simp only [Expr.hasFVarId, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · have := f1 y hy; omega
      · have := f2 y hy; omega
    · obtain ⟨c1, c2⟩ := hw1 (Or.inr (Or.inr (Or.inl t)))
      obtain ⟨r1, f1⟩ := ih _ c1 (by omega)
      obtain ⟨r2, f2⟩ := ih _ c2 (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := hbi (Or.inr t)
      rw [RangeWF, denE_forallE L E t c1 c2]
      refine ⟨by simp only [Expr.bvarRange]; omega, fun y hy => ?_⟩
      simp only [Expr.hasFVarId, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · have := f1 y hy; omega
      · have := f2 y hy; omega
    · obtain ⟨c1, c2⟩ := hw1 (Or.inr (Or.inr (Or.inr t)))
      have c3 := hw2 t
      obtain ⟨r1, f1⟩ := ih _ c1 (by omega)
      obtain ⟨r2, f2⟩ := ih _ c2 (by omega)
      obtain ⟨r3, f3⟩ := ih _ c3 (by omega)
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hle t
      rw [RangeWF, denE_letE L E t c1 c2 c3]
      refine ⟨by simp only [Expr.bvarRange]; omega, fun y hy => ?_⟩
      simp only [Expr.hasFVarId, Bool.or_eq_true] at hy
      rcases hy with (hy | hy) | hy
      · have := f1 y hy; omega
      · have := f2 y hy; omega
      · have := f3 y hy; omega
    · rw [RangeWF, denE_lit L E t]; exact ⟨by simp [Expr.bvarRange], fun y hy => by simp [Expr.hasFVarId] at hy⟩
    · have c1 := hw3 t
      obtain ⟨r1, f1⟩ := ih _ c1 (by omega)
      obtain ⟨a1, a2⟩ := hpr t
      rw [RangeWF, denE_proj L E t c1]
      refine ⟨by simp only [Expr.bvarRange]; omega, fun y hy => ?_⟩
      simp only [Expr.hasFVarId] at hy
      have := f1 y hy; omega


/-! ## Operations on denotations -/

@[simp] theorem opApply_inst (k : Nat) (v : Expr) (c : Nat) (e : Expr) :
    opApply 0 k v c e = Expr.instAt c v e := rfl
@[simp] theorem opApply_lift (k : Nat) (v : Expr) (c : Nat) (e : Expr) :
    opApply 1 k v c e = Expr.liftLoose c k e := rfl
@[simp] theorem opApply_abs (k : Nat) (v : Expr) (c : Nat) (e : Expr) :
    opApply 2 k v c e = Expr.abstractAt k c e := rfl

theorem opApply_sort (t k : Nat) (v : Expr) (c : Nat) (u : Level) : opApply t k v c (.sort u) = .sort u := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_const (t k : Nat) (v : Expr) (c : Nat) (n : Nat) (us : List Level) :
    opApply t k v c (.const n us) = .const n us := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_lit (t k : Nat) (v : Expr) (c : Nat) (l : Lit) : opApply t k v c (.lit l) = .lit l := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_app (t k : Nat) (v : Expr) (c : Nat) (f a : Expr) :
    opApply t k v c (.app f a) = .app (opApply t k v c f) (opApply t k v c a) := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_lam (t k : Nat) (v : Expr) (c : Nat) (A b : Expr) :
    opApply t k v c (.lam A b) = .lam (opApply t k v c A) (opApply t k v (c + 1) b) := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_pi (t k : Nat) (v : Expr) (c : Nat) (A b : Expr) :
    opApply t k v c (.forallE A b) = .forallE (opApply t k v c A) (opApply t k v (c + 1) b) := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_letE (t k : Nat) (v : Expr) (c : Nat) (A x b : Expr) :
    opApply t k v c (.letE A x b) = .letE (opApply t k v c A) (opApply t k v c x) (opApply t k v (c + 1) b) := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_proj (t k : Nat) (v : Expr) (c : Nat) (s i : Nat) (e : Expr) :
    opApply t k v c (.proj s i e) = .proj s i (opApply t k v c e) := by
  unfold opApply; split <;> (try split) <;> rfl
theorem opApply_fvar (t k : Nat) (v : Expr) (c : Nat) (x : Nat) (ht : t ≤ 1) :
    opApply t k v c (.fvar x) = .fvar x := by
  unfold opApply; split
  · rfl
  · rw [ite_t (by omega)]; rfl

/-! ## The `tb`-phrased unfolding lemmas -/

section TabsUnfold
variable (tb : Tabs)

theorem Tabs.dE_bvar {h : Nat} (ht : tb.E h 0 = 0) : tb.dE h = .bvar (tb.E h 1) := denE_bvar _ _ ht
theorem Tabs.dE_fvar {h : Nat} (ht : tb.E h 0 = 1) : tb.dE h = .fvar (tb.E h 1) := denE_fvar _ _ ht
theorem Tabs.dE_sort {h : Nat} (ht : tb.E h 0 = 2) : tb.dE h = .sort (denL tb.L (tb.E h 6)) :=
  denE_sort _ _ ht
theorem Tabs.dE_const {h : Nat} (ht : tb.E h 0 = 3) :
    tb.dE h = .const (tb.E h 1) (lvls tb.L (tb.E h 5) (tb.E h 6) (tb.E h 7)) := denE_const _ _ ht
theorem Tabs.dE_lit {h : Nat} (ht : tb.E h 0 = 8) : tb.dE h = .lit (.natVal (tb.E h 1)) := denE_lit _ _ ht
theorem Tabs.dC_nil {r : Nat} (ht : tb.F r 15 = 0) : tb.dC r = [] := denC_nil _ _ _ ht

/-- The declaration a context row adds. -/
def Tabs.decl (r : Nat) : LDecl :=
  if tb.F r 15 = 2 then .ldecl (tb.F r 13) (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10))
  else .cdecl (tb.F r 13) (tb.dE (tb.F r 9))

theorem Tabs.decl_id (r : Nat) : (tb.decl r).id = tb.F r 13 := by
  unfold Tabs.decl; split <;> rfl
theorem Tabs.decl_ty (r : Nat) : (tb.decl r).ty = tb.dE (tb.F r 9) := by
  unfold Tabs.decl; split <;> rfl

/-- A non-empty context row. -/
theorem Tabs.ctx_cons {r : Nat} (hc : CtxSem tb r) (h1 : 1 ≤ tb.F r 15) :
    tb.dC r = tb.decl r :: tb.dC (tb.F r 2) ∧ tb.F r 2 < r ∧
      (tb.dC (tb.F r 2)).fresh (tb.F r 13) = true := by
  obtain ⟨hle, _, hpar⟩ := hc
  obtain ⟨hp, hfr⟩ := hpar (by omega)
  refine ⟨?_, hp, hfr⟩
  rcases (by omega : tb.F r 15 = 1 ∨ tb.F r 15 = 2) with h | h
  · rw [Tabs.dC, denC_cdecl _ _ _ h hp]; unfold Tabs.decl; rw [ite_f (by omega)]
  · rw [Tabs.dC, denC_ldecl _ _ _ h hp]; unfold Tabs.decl; rw [ite_t h]

theorem Tabs.cdecl_of {r : Nat} (hc : CtxSem tb r) (h1 : tb.F r 15 = 1) :
    tb.dC r = .cdecl (tb.F r 13) (tb.dE (tb.F r 9)) :: tb.dC (tb.F r 2) := by
  rw [(tb.ctx_cons hc (by omega)).1]; unfold Tabs.decl; rw [ite_f (by omega)]

theorem Tabs.ldecl_of {r : Nat} (hc : CtxSem tb r) (h1 : tb.F r 15 = 2) :
    tb.dC r = .ldecl (tb.F r 13) (tb.dE (tb.F r 9)) (tb.dE (tb.F r 10)) :: tb.dC (tb.F r 2) := by
  rw [(tb.ctx_cons hc (by omega)).1]; unfold Tabs.decl; rw [ite_t h1]

end TabsUnfold

/-! ## Fact-row programs

Read slots of a fact row: `0` the row `g`, `k = 1 … 7` the premise row `pₖ` (field `k + 1`),
`8 … 11` expression entries at the free addresses `ra 0 … ra 3`, `12, 13` level entries at
`ra 4, ra 5`, `14` a fifth expression entry at `ra 6` (used by `Π` congruence alone, which reads
both sides, their type and the sorts of its two premises). -/

/-- Field `j` of read slot `k` (`0`: row `g`; `1 … 7`: premise `pₖ`). -/
abbrev rP (k j : Nat) : Sym := .rd k j
/-- Field `j` of expression read `k`. -/
abbrev rX (k j : Nat) : Sym := .rd (8 + k) j
/-- Field `j` of the fifth expression read. -/
abbrev rX4 (j : Nat) : Sym := .rd 14 j
/-- Field `j` of level read `k`. -/
abbrev rV (k j : Nat) : Sym := .rd (12 + k) j

def isCls (n : Nat) : Atom := .eq (.f 0) (.c n)
/-- Premise slot `k` has class `n`. -/
def pCls (k n : Nat) : Atom := .eq (rP k 0) (.c n)
/-- Premise slot `k` is in this row's context. -/
def pCtx (k : Nat) : Atom := .eq (rP k 1) (.f 1)
/-- Expression read `k` is at handle `s`. -/
def xAt (k : Nat) (s : Sym) : Atom := .eq (.ra k) s
/-- Expression read `k` has tag `t`. -/
def xTag (k t : Nat) : Atom := .eq (rX k 0) (.c t)

/-- Every private fact row: its context and premises are earlier rows. -/
def factCommon : List Atom :=
  (List.range 8).map (fun j => .lt (.f (j + 1)) .me)

structure KEnv (T : TCtx) (tb : Tabs) (capL capE r : Nat) (ρ : Sym → Nat) : Prop where
  f : ∀ j, j < 17 → ρ (.f j) = tb.F r j
  c : ∀ n, ρ (.c n) = n % 2 ^ 64
  me : ρ .me = r % 2 ^ 64
  rF : ∀ k j, k < 8 → j < 17 → ρ (.rd k j) = tb.F (tb.F r (k + 1)) j
  rE0 : ∀ j, j < 10 → ρ (.rd 8 j) = tb.E (ρ (.ra 0)) j
  rE1 : ∀ j, j < 10 → ρ (.rd 9 j) = tb.E (ρ (.ra 1)) j
  rE2 : ∀ j, j < 10 → ρ (.rd 10 j) = tb.E (ρ (.ra 2)) j
  rE3 : ∀ j, j < 10 → ρ (.rd 11 j) = tb.E (ρ (.ra 3)) j
  rE4 : ∀ j, j < 10 → ρ (.rd 14 j) = tb.E (ρ (.ra 6)) j
  aE0 : ρ (.ra 0) < capE
  aE1 : ρ (.ra 1) < capE
  aE2 : ρ (.ra 2) < capE
  aE3 : ρ (.ra 3) < capE
  aE4 : ρ (.ra 6) < capE
  rL0 : ∀ j, j < 4 → ρ (.rd 12 j) = tb.L (ρ (.ra 4)) j
  rL1 : ∀ j, j < 4 → ρ (.rd 13 j) = tb.L (ρ (.ra 5)) j
  aL0 : ρ (.ra 4) < capL
  aL1 : ρ (.ra 5) < capL
  lt : ∀ j, 1 ≤ j → j ≤ 8 → tb.F r j < r
  ih : ∀ r' < r, RowSem T tb r'
  wL : ∀ h < capL, LvlWF tb.L h
  wE : ∀ h < capE, ExprWF tb.E h
  rng : ∀ h < capE, RangeWF tb.L tb.E h

/-- Turn the atoms of a kind into equations over the tables. -/
macro "unpack " hk:ident " using " hv:ident : tactic => `(tactic| (
  simp (disch := decide) only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, Atom.holds,
    isCls, pCls, pCtx, xAt, xTag, rP, rX, rX4, rV, Nat.reduceAdd,
    KEnv.f $hv, KEnv.c $hv, KEnv.rF $hv, KEnv.rE0 $hv, KEnv.rE1 $hv, KEnv.rE2 $hv, KEnv.rE3 $hv, KEnv.rE4 $hv,
    KEnv.rL0 $hv, KEnv.rL1 $hv, Nat.reducePow, Nat.reduceMod] at $hk:ident))

section Kinds
variable {T : TCtx} {tb : Tabs} {capL capE r : Nat} {ρ : Sym → Nat}

theorem KEnv.prem (hv : KEnv T tb capL capE r ρ) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ 8) :
    RowSem T tb (tb.F r j) := hv.ih _ (hv.lt j h1 h2)

theorem KEnv.app (hv : KEnv T tb capL capE r ρ) {h : Nat} (hh : h < capE) (ht : tb.E h 0 = 4) :
    tb.dE h = .app (tb.dE (tb.E h 2)) (tb.dE (tb.E h 3)) :=
  denE_app _ _ ht ((hv.wE h hh).1 (Or.inl ht)).1 ((hv.wE h hh).1 (Or.inl ht)).2
theorem KEnv.lam (hv : KEnv T tb capL capE r ρ) {h : Nat} (hh : h < capE) (ht : tb.E h 0 = 5) :
    tb.dE h = .lam (tb.dE (tb.E h 2)) (tb.dE (tb.E h 3)) :=
  denE_lam _ _ ht ((hv.wE h hh).1 (Or.inr (Or.inl ht))).1 ((hv.wE h hh).1 (Or.inr (Or.inl ht))).2
theorem KEnv.pi (hv : KEnv T tb capL capE r ρ) {h : Nat} (hh : h < capE) (ht : tb.E h 0 = 6) :
    tb.dE h = .forallE (tb.dE (tb.E h 2)) (tb.dE (tb.E h 3)) :=
  denE_forallE _ _ ht ((hv.wE h hh).1 (Or.inr (Or.inr (Or.inl ht)))).1
    ((hv.wE h hh).1 (Or.inr (Or.inr (Or.inl ht)))).2
theorem KEnv.letE (hv : KEnv T tb capL capE r ρ) {h : Nat} (hh : h < capE) (ht : tb.E h 0 = 7) :
    tb.dE h = .letE (tb.dE (tb.E h 2)) (tb.dE (tb.E h 3)) (tb.dE (tb.E h 4)) :=
  denE_letE _ _ ht ((hv.wE h hh).1 (Or.inr (Or.inr (Or.inr ht)))).1
    ((hv.wE h hh).1 (Or.inr (Or.inr (Or.inr ht)))).2 ((hv.wE h hh).2.1 ht)
theorem KEnv.proj (hv : KEnv T tb capL capE r ρ) {h : Nat} (hh : h < capE) (ht : tb.E h 0 = 9) :
    tb.dE h = .proj (tb.E h 1) (tb.E h 5) (tb.dE (tb.E h 2)) :=
  denE_proj _ _ ht ((hv.wE h hh).2.2 ht)

/-! ### Conversion kinds

A conversion row is `a ≡ b : c`. The rules that start a computation (`refl`, `δ`, `ζ` of a `let`,
`ι`, the sort equation) take a typing row of their left side at `c`; the congruences and `β` read
the `Π` their function is typed at and take an instantiation row for the codomain. -/

/-- Premise `k` types `e` at `A` in this row's context. -/
def tyPrem (k : Nat) (e A : Sym) : List Atom := [pCls k 1, pCtx k, .eq (rP k 9) e, .eq (rP k 10) A]

/-- Premise `k` is the instantiation `e[v] = res` of the outermost bound variable. -/
def instPrem (k : Nat) (v e res : Sym) : List Atom :=
  [pCls k 4, .eq (rP k 13) (.c 0), .eq (rP k 11) v, .eq (rP k 15) (.c 0), .eq (rP k 9) e, .eq (rP k 10) res]

/-- Premise `k` abstracts the variable of context row `p2` in `e`, giving `res`. -/
def absPrem (k : Nat) (e res : Sym) : List Atom :=
  [pCls k 4, .eq (rP k 13) (.c 2), .eq (rP k 14) (rP 2 13), .eq (rP k 15) (.c 0), .eq (rP k 9) e,
   .eq (rP k 10) res]

/-- `a ≡ a : c` from `p1 : a : c`. -/
def kRefl : List Atom := [isCls 0, .eq (.f 9) (.f 10)] ++ tyPrem 1 (.f 9) (.f 11)

theorem kRefl_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kRefl, a.holds ρ) : RowSem T tb r := by
  simp only [kRefl, tyPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, h1, hp0, hp1, hp2, hp3⟩ := hk
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3] at hp
  rw [rowSem_conv T tb h0, ← h1]; exact .refl hp

def kSymm : List Atom :=
  [isCls 0, pCls 1 0, pCtx 1, .eq (rP 1 9) (.f 10), .eq (rP 1 10) (.f 9), .eq (rP 1 11) (.f 11)]

theorem kSymm_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kSymm, a.holds ρ) : RowSem T tb r := by
  simp only [kSymm] at hk; unpack hk using hv
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hk
  have hp := (rowSem_conv T tb h1).1 (hv.prem 2 (by decide) (by decide))
  rw [h2, h3, h4, h5] at hp
  rw [rowSem_conv T tb h0]; exact .symm hp

def kTrans : List Atom :=
  [isCls 0, pCls 1 0, pCtx 1, .eq (rP 1 9) (.f 9), .eq (rP 1 11) (.f 11), pCls 2 0, pCtx 2,
   .eq (rP 2 9) (rP 1 10), .eq (rP 2 10) (.f 10), .eq (rP 2 11) (.f 11)]

theorem kTrans_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTrans, a.holds ρ) : RowSem T tb r := by
  simp only [kTrans] at hk; unpack hk using hv
  obtain ⟨h0, h1, h2, h3, h3', h4, h5, h6, h7, h7'⟩ := hk
  have hp := (rowSem_conv T tb h1).1 (hv.prem 2 (by decide) (by decide))
  have hq := (rowSem_conv T tb h4).1 (hv.prem 3 (by decide) (by decide))
  rw [h2, h3, h3'] at hp; rw [h5, h6, h7, h7'] at hq
  rw [rowSem_conv T tb h0]; exact .trans hp hq

/-- `a ≡ b : c` from `p1 : a ≡ b : A` and `p2 : A ≡ c` at a sort. -/
def kConvType : List Atom :=
  [isCls 0, pCls 1 0, pCtx 1, .eq (rP 1 9) (.f 9), .eq (rP 1 10) (.f 10), pCls 2 0, pCtx 2,
   .eq (rP 2 9) (rP 1 11), .eq (rP 2 10) (.f 11), xAt 0 (rP 2 11), xTag 0 2]

theorem kConvType_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kConvType, a.holds ρ) :
    RowSem T tb r := by
  simp only [kConvType] at hk; unpack hk using hv
  obtain ⟨h0, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, ha0, ht0⟩ := hk
  have hp := (rowSem_conv T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  have hq := (rowSem_conv T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hp1, hp2, hp3] at hp; rw [hq1, hq2, hq3, ← ha0, tb.dE_sort ht0] at hq
  rw [rowSem_conv T tb h0]; exact .convType hp hq

/-- `(λ (x : A), t) v ≡ b : c`: `p1` is `t[v] = b`, `p2` types the `λ` at a `Π (x : A), B` over its own
domain, `p3 : v : A`, and `p4` is `B[v] = c`. -/
def kBeta : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 4, xAt 1 (rX 0 2), xTag 1 5] ++ instPrem 1 (rX 0 3) (rX 1 3) (.f 10) ++
  [pCls 2 1, pCtx 2, .eq (rP 2 9) (rX 0 2), xAt 2 (rP 2 10), xTag 2 6, .eq (rX 2 2) (rX 1 2)] ++
  tyPrem 3 (rX 0 3) (rX 1 2) ++ instPrem 4 (rX 0 3) (rX 2 3) (.f 11)

theorem kBeta_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kBeta, a.holds ρ) : RowSem T tb r := by
  simp only [kBeta, tyPrem, instPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, hp4, hp5, hf0, hf1, hf2, ha2, ht2, hd,
    hx0, hx1, hx2, hx3, hc0, hc1, hc2, hc3, hc4, hc5⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  have hf := (rowSem_ty T tb hf0).1 (hv.prem 3 (by decide) (by decide))
  have hx := (rowSem_ty T tb hx0).1 (hv.prem 4 (by decide) (by decide))
  have hc := (rowSem_op T tb hc0).1 (hv.prem 5 (by decide) (by decide))
  have e0 := hv.app hv.aE0 ht0
  have e1 := hv.lam hv.aE1 ht1
  rw [ha1] at e1
  rw [ha1] at hd hx3 hp4
  rw [hp1, hp2, hp3, hp4, hp5, opApply_inst] at hp
  rw [hc1, hc2, hc3, hc4, hc5, opApply_inst] at hc
  rw [hf1, hf2, ← ha2, hv.pi hv.aE2 ht2, hd, e1] at hf
  rw [hx1, hx2, hx3] at hx
  rw [rowSem_conv T tb h0, ← ha0, e0, e1, ← hp, ← hc]
  exact .beta hf hx

def kZetaLet : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 7] ++ instPrem 1 (rX 0 3) (rX 0 4) (.f 10) ++ tyPrem 2 (.f 9) (.f 11)

theorem kZetaLet_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kZetaLet, a.holds ρ) : RowSem T tb r := by
  simp only [kZetaLet, tyPrem, instPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hp0, hp1, hp2, hp3, hp4, hp5, hq0, hq1, hq2, hq3⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, opApply_inst] at hp
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, ← ha0, hv.letE hv.aE0 ht0] at hq
  rw [rowSem_conv T tb h0, ← ha0, hv.letE hv.aE0 ht0, ← hp]
  exact .zetaLet hq

/-- A `let`-bound variable unfolds to its value, at its declared type. -/
def kZetaFVar : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 1, pCls 1 3, pCtx 1, .eq (rP 1 13) (rX 0 1), .eq (.f 3) (rP 1 2),
   pCls 2 2, .eq (rP 2 15) (.c 2), .eq (rP 2 10) (.f 10), .eq (rP 2 9) (.f 11)]

theorem kZetaFVar_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kZetaFVar, a.holds ρ) :
    RowSem T tb r := by
  simp only [kZetaFVar] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hm0, hm1, hm2, hd, hc0, hc1, hc2, hc3⟩ := hk
  have hm := (rowSem_mem T tb hm0).1 (hv.prem 2 (by decide) (by decide))
  rw [hm1, hm2, ← hd] at hm
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 3 (by decide) (by decide))
  rw [tb.ldecl_of hcs hc1] at hm
  simp only [List.head?_cons] at hm
  have hid := LCtx.find?_id hm
  simp only [LDecl.id] at hid
  rw [hid] at hm
  rw [rowSem_conv T tb h0, ← ha0, tb.dE_fvar ht0, ← hc2, ← hc3]
  exact .zetaFVar hm

/-- `f v ≡ f' v' : c`: `p1 : f ≡ f' : Π (x : A), B`, `p2 : v ≡ v' : A`, and `p3` is `B[v] = c`. -/
def kCongApp : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 4, xAt 1 (.f 10), xTag 1 4,
   pCls 1 0, pCtx 1, .eq (rP 1 9) (rX 0 2), .eq (rP 1 10) (rX 1 2), xAt 2 (rP 1 11), xTag 2 6,
   pCls 2 0, pCtx 2, .eq (rP 2 9) (rX 0 3), .eq (rP 2 10) (rX 1 3), .eq (rP 2 11) (rX 2 2)] ++
  instPrem 3 (rX 0 3) (rX 2 3) (.f 11)

theorem kCongApp_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kCongApp, a.holds ρ) :
    RowSem T tb r := by
  simp only [kCongApp, instPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, ha2, ht2, hq0, hq1, hq2, hq3, hq4,
    hc0, hc1, hc2, hc3, hc4, hc5⟩ := hk
  have hp := (rowSem_conv T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  have hq := (rowSem_conv T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  have hc := (rowSem_op T tb hc0).1 (hv.prem 4 (by decide) (by decide))
  rw [hp1, hp2, hp3, ← ha2, hv.pi hv.aE2 ht2] at hp; rw [hq1, hq2, hq3, hq4] at hq
  rw [hc1, hc2, hc3, hc4, hc5, opApply_inst] at hc
  rw [rowSem_conv T tb h0, ← ha0, ← ha1, hv.app hv.aE0 ht0, hv.app hv.aE1 ht1, ← hc]
  exact .congApp hp hq

/-- The part `λ` and `Π` congruence (`t = 5` / `6`) share: domains convert (`p1`, at a sort) in `Γ`,
bodies (`p3`) in `Γ, x : A` (`p2`), and `p4`, `p5` abstract `x` in the two bodies. -/
def kCongBinder (t : Nat) : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 t, xAt 1 (.f 10), xTag 1 t,
   pCls 1 0, pCtx 1, .eq (rP 1 9) (rX 0 2), .eq (rP 1 10) (rX 1 2), xAt 2 (rP 1 11), xTag 2 2,
   pCls 2 2, .eq (rP 2 15) (.c 1), .eq (rP 2 2) (.f 1), .eq (rP 2 9) (rX 0 2),
   pCls 3 0, .eq (rP 3 1) (.f 3)] ++
  absPrem 4 (rP 3 9) (rX 0 3) ++ absPrem 5 (rP 3 10) (rX 1 3)

/-- `λ` congruence, at `c = Π (x : A), X`: `p6` abstracts `x` in the bodies' type. -/
def kCongLam : List Atom :=
  kCongBinder 5 ++ [xAt 3 (.f 11), xTag 3 6, .eq (rX 3 2) (rX 0 2)] ++ absPrem 6 (rP 3 11) (rX 3 3)

/-- `Π` congruence, at `c = Sort (imax u v)` for the sorts `u` of the domains and `v` of the bodies. -/
def kCongPi : List Atom :=
  kCongBinder 6 ++ [xAt 3 (rP 3 11), xTag 3 2, .eq (.ra 6) (.f 11), .eq (rX4 0) (.c 2),
    .eq (.ra 4) (rX4 6), .eq (rV 0 0) (.c 3), .eq (rX 2 6) (rV 0 1), .eq (rX 3 6) (rV 0 2)]

theorem kCongLam_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kCongLam, a.holds ρ) :
    RowSem T tb r := by
  simp only [kCongLam, kCongBinder, absPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, ha2, ht2, hc0, hc1, hc2, hc3, hq0, hq1,
    ho0, ho1, ho2, ho3, ho4, ho5, hn0, hn1, hn2, hn3, hn4, hn5, ha3, ht3, hd,
    hm0, hm1, hm2, hm3, hm4, hm5⟩ := hk
  have hp := (rowSem_conv T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, ← ha2, tb.dE_sort ht2] at hp
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 3 (by decide) (by decide))
  have hfr := (tb.ctx_cons hcs (by omega)).2.2
  rw [hc2] at hfr
  have hq := (rowSem_conv T tb hq0).1 (hv.prem 4 (by decide) (by decide))
  rw [hq1, tb.cdecl_of hcs hc1, hc2, hc3] at hq
  have ho := (rowSem_op T tb ho0).1 (hv.prem 5 (by decide) (by decide))
  rw [ho1, ho2, ho3, ho4, ho5, opApply_abs] at ho
  have hn := (rowSem_op T tb hn0).1 (hv.prem 6 (by decide) (by decide))
  rw [hn1, hn2, hn3, hn4, hn5, opApply_abs] at hn
  have hm := (rowSem_op T tb hm0).1 (hv.prem 7 (by decide) (by decide))
  rw [hm1, hm2, hm3, hm4, hm5, opApply_abs] at hm
  rw [rowSem_conv T tb h0, ← ha0, ← ha1, ← ha3, hv.lam hv.aE0 ht0, hv.lam hv.aE1 ht1, hv.pi hv.aE3 ht3,
    hd, ← ho, ← hn, ← hm]
  exact .congLam hfr hp hq

theorem kCongPi_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kCongPi, a.holds ρ) :
    RowSem T tb r := by
  simp only [kCongPi, kCongBinder, absPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, ha2, ht2, hc0, hc1, hc2, hc3, hq0, hq1,
    ho0, ho1, ho2, ho3, ho4, ho5, hn0, hn1, hn2, hn3, hn4, hn5, ha3, ht3, ha4, ht4, hl0, hl1, hu, hw⟩ := hk
  have hwc := hv.aL0
  rw [hl0] at hwc hl1 hu hw
  have himax : denL tb.L (tb.E (ρ (.ra 6)) 6) =
      .imax (denL tb.L (tb.L (tb.E (ρ (.ra 6)) 6) 1)) (denL tb.L (tb.L (tb.E (ρ (.ra 6)) 6) 2)) := by
    rcases hv.wL _ hwc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
    · omega
    · omega
    · omega
    · exact denL_imax tb.L hl1 h1 h2
  have hp := (rowSem_conv T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, ← ha2, tb.dE_sort ht2, hu] at hp
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 3 (by decide) (by decide))
  have hfr := (tb.ctx_cons hcs (by omega)).2.2
  rw [hc2] at hfr
  have hq := (rowSem_conv T tb hq0).1 (hv.prem 4 (by decide) (by decide))
  rw [hq1, tb.cdecl_of hcs hc1, hc2, hc3, ← ha3, tb.dE_sort ht3, hw] at hq
  have ho := (rowSem_op T tb ho0).1 (hv.prem 5 (by decide) (by decide))
  rw [ho1, ho2, ho3, ho4, ho5, opApply_abs] at ho
  have hn := (rowSem_op T tb hn0).1 (hv.prem 6 (by decide) (by decide))
  rw [hn1, hn2, hn3, hn4, hn5, opApply_abs] at hn
  rw [rowSem_conv T tb h0, ← ha0, ← ha1, ← ha4, hv.pi hv.aE0 ht0, hv.pi hv.aE1 ht1, tb.dE_sort ht4, himax,
    ← ho, ← hn]
  exact .congForall hfr hp hq

/-- No row satisfies this kind. It holds the selector index of projection congruence, which would
need `projType` in the row semantics; no kind types a projection. -/
def kNone : List Atom := [.eq (.c 0) (.c 1)]

theorem kNone_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kNone, a.holds ρ) :
    RowSem T tb r := by
  simp only [kNone] at hk; unpack hk using hv
  exact absurd hk (by decide)

theorem KEnv.closed (hv : KEnv T tb capL capE r ρ) {h : Nat} (hh : h < capL) :
    (denL tb.L h).paramsIn T.lps = true := by
  simp [Level.paramsIn, (denL_closed tb.L capL hv.wL h hh).2]

def kSortEq : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 2, xAt 1 (.f 10), xTag 1 2, .eq (.ra 4) (rX 0 6), .eq (.ra 5) (rX 1 6),
   .eq (rV 0 3) (rV 1 3)] ++ tyPrem 1 (.f 9) (.f 11)

theorem kSortEq_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kSortEq, a.holds ρ) :
    RowSem T tb r := by
  simp only [kSortEq, tyPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hl0, hl1, hv3, hp0, hp1, hp2, hp3⟩ := hk
  have hu := hv.aL0; have hw := hv.aL1
  rw [hl0] at hu hv3; rw [hl1] at hw hv3
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, ← ha0, tb.dE_sort ht0] at hp
  rw [rowSem_conv T tb h0, ← ha0, ← ha1, tb.dE_sort ht0, tb.dE_sort ht1]
  exact .sortEq (equiv_of_val tb.L capL hv.wL hu hw hv3) (hv.closed hw) hp

/-- `λ (x : A), f x ≡ f : c` for `p2 : f : c` and `c = Π (x : A), B`. -/
def kEtaLam : List Atom :=
  [isCls 0, xAt 0 (.f 9), xTag 0 5, xAt 1 (rX 0 3), xTag 1 4, xAt 2 (rX 1 3), xTag 2 0,
   .eq (rX 2 1) (.c 0),
   pCls 1 4, .eq (rP 1 13) (.c 1), .eq (rP 1 14) (.c 1), .eq (rP 1 15) (.c 0), .eq (rP 1 9) (.f 10),
   .eq (rP 1 10) (rX 1 2)] ++ tyPrem 2 (.f 10) (.f 11) ++ [xAt 3 (.f 11), xTag 3 6, .eq (rX 3 2) (rX 0 2)]

theorem kEtaLam_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kEtaLam, a.holds ρ) :
    RowSem T tb r := by
  simp only [kEtaLam, tyPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, ha2, ht2, hb0, hp0, hp1, hp2, hp3, hp4, hp5,
    hq0, hq1, hq2, hq3, ha3, ht3, hd⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, opApply_lift] at hp
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, ← ha3, hv.pi hv.aE3 ht3, hd] at hq
  have e2 := tb.dE_bvar ht2
  rw [hb0] at e2
  have e1 := hv.app hv.aE1 ht1
  rw [← ha2, e2, ← hp] at e1
  rw [rowSem_conv T tb h0, ← ha0, hv.lam hv.aE0 ht0, ← ha1, e1, ← ha3, hv.pi hv.aE3 ht3, hd]
  exact .etaLam hq

/-- `a ≡ b : c` for `p1 : c : Sort 0`, `p2 : a : c` and `p3 : b : c`. -/
def kProofIrrel : List Atom :=
  [isCls 0, pCls 1 1, pCtx 1, .eq (rP 1 9) (.f 11), xAt 0 (rP 1 10), xTag 0 2, .eq (.ra 4) (rX 0 6),
   .eq (rV 0 3) (.c 0)] ++ tyPrem 2 (.f 9) (.f 11) ++ tyPrem 3 (.f 10) (.f 11)

theorem kProofIrrel_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kProofIrrel, a.holds ρ) :
    RowSem T tb r := by
  simp only [kProofIrrel, tyPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, hP0, hP1, hP2, ha0, ht0, hl0, hz, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3⟩ := hk
  have hP := (rowSem_ty T tb hP0).1 (hv.prem 2 (by decide) (by decide))
  have hu := hv.aL0
  rw [hl0] at hu hz
  rw [hP1, hP2, ← ha0, tb.dE_sort ht0] at hP
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 3 (by decide) (by decide))
  rw [hp1, hp2, hp3] at hp
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 4 (by decide) (by decide))
  rw [hq1, hq2, hq3] at hq
  rw [rowSem_conv T tb h0]
  exact .proofIrrel
    (.conv hP (.sortEq (equiv_zero_of_val tb.L capL hv.wL hu hz) rfl (.sort (hv.closed hu)))) hp hq

/-- `δ`: the public fact `p1` unfolds the constant, `p2` types it at `c`. -/
def kAxConv : List Atom :=
  [isCls 0, pCls 1 7, .eq (rP 1 9) (.f 9), .eq (rP 1 10) (.f 10)] ++ tyPrem 2 (.f 9) (.f 11)

theorem kAxConv_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kAxConv, a.holds ρ) :
    RowSem T tb r := by
  simp only [kAxConv, tyPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, hp0, hp1, hp2, hq0, hq1, hq2, hq3⟩ := hk
  obtain ⟨c, us, lps, v, ha, hd, hl, hb⟩ :=
    (rowSem_axc T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1] at ha; rw [hp2] at hb
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, ha] at hq
  rw [rowSem_conv T tb h0, ha, hb]; exact .delta hd hl hq

/-! ### Context and membership kinds -/

def kCtxNil : List Atom := [isCls 2, .eq (.f 15) (.c 0)]

theorem kCtxNil_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kCtxNil, a.holds ρ) :
    RowSem T tb r := by
  simp only [kCtxNil] at hk; unpack hk using hv
  obtain ⟨h0, h1⟩ := hk
  rw [rowSem_ctx T tb h0]
  refine ⟨by omega, ?_, fun h => absurd h1 h⟩
  rw [tb.dC_nil h1]; intro d hd; cases hd

/-- A `cdecl` (`t = 1`) or `ldecl` (`t = 2`) over the context row `p1`, binding `n1 ≥ nxt p1`. -/
def kCtxDecl (t : Nat) : List Atom :=
  [isCls 2, .eq (.f 15) (.c t), pCls 1 2, .le (rP 1 14) (.f 13), .add (.f 13) (.c 1) (.f 14)]

theorem ctxDecl_sem (hv : KEnv T tb capL capE r ρ) (h0 : tb.F r 0 = 2) (ht : tb.F r 15 = 1 ∨ tb.F r 15 = 2)
    (hp0 : tb.F (tb.F r 2) 0 = 2) (hle : tb.F (tb.F r 2) 14 ≤ tb.F r 13)
    (hadd : tb.F r 13 + 1 = tb.F r 14) : RowSem T tb r := by
  have hpar := (rowSem_ctx T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  have hlt := hv.lt 2 (by decide) (by decide)
  have hids : ∀ d ∈ tb.dC (tb.F r 2), d.id < tb.F r 13 := fun d hd => by
    have := hpar.2.1 d hd; omega
  rw [rowSem_ctx T tb h0]
  have hcons : tb.dC r = tb.decl r :: tb.dC (tb.F r 2) := by
    rcases ht with h | h
    · rw [Tabs.dC, denC_cdecl _ _ _ h hlt]; unfold Tabs.decl; rw [ite_f (by omega)]
    · rw [Tabs.dC, denC_ldecl _ _ _ h hlt]; unfold Tabs.decl; rw [ite_t h]
  refine ⟨by omega, ?_, fun _ => ⟨hlt, ?_⟩⟩
  · rw [hcons]; intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [tb.decl_id]; omega
    · have := hids d hd; omega
  · simp only [LCtx.fresh, List.all_eq_true, bne_iff_ne, ne_eq]
    intro d hd heq; have := hids d hd; omega

theorem kCtxC_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kCtxDecl 1, a.holds ρ) :
    RowSem T tb r := by
  simp only [kCtxDecl] at hk; unpack hk using hv
  obtain ⟨h0, h1, hp0, hle, hadd⟩ := hk
  exact ctxDecl_sem hv h0 (.inl h1) hp0 hle hadd

theorem kCtxL_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kCtxDecl 2, a.holds ρ) :
    RowSem T tb r := by
  simp only [kCtxDecl] at hk; unpack hk using hv
  obtain ⟨h0, h1, hp0, hle, hadd⟩ := hk
  exact ctxDecl_sem hv h0 (.inr h1) hp0 hle hadd

/-- `x` is the newest declaration of `g`; `p1 = g`. -/
def kMemHere : List Atom := [isCls 3, pCls 0 2, .eq (rP 0 13) (.f 13), .le (.c 1) (rP 0 15), .eq (.f 2) (.f 1)]

theorem kMemHere_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kMemHere, a.holds ρ) :
    RowSem T tb r := by
  simp only [kMemHere] at hk; unpack hk using hv
  obtain ⟨h0, hg0, hx, hn, hd⟩ := hk
  have hcs := (rowSem_ctx T tb hg0).1 (hv.prem 1 (by decide) (by decide))
  rw [rowSem_mem T tb h0, hd, (tb.ctx_cons hcs hn).1]
  simp [LCtx.find?, tb.decl_id, hx]

/-- `x` is older than the newest declaration of `g`: look in `g`'s parent (sub-row `p2`). -/
def kMemThere : List Atom :=
  [isCls 3, pCls 0 2, .le (.c 1) (rP 0 15), .lt (.f 13) (rP 0 13),
   pCls 2 3, .eq (rP 2 1) (rP 0 2), .eq (rP 2 13) (.f 13), .eq (rP 2 2) (.f 2)]

theorem kMemThere_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kMemThere, a.holds ρ) :
    RowSem T tb r := by
  simp only [kMemThere] at hk; unpack hk using hv
  obtain ⟨h0, hg0, hn, hlt, hs0, hs1, hs2, hs3⟩ := hk
  have hcs := (rowSem_ctx T tb hg0).1 (hv.prem 1 (by decide) (by decide))
  have hs := (rowSem_mem T tb hs0).1 (hv.prem 3 (by decide) (by decide))
  rw [hs1, hs2, hs3] at hs
  rw [rowSem_mem T tb h0, (tb.ctx_cons hcs hn).1, ← hs]
  have : (tb.decl (tb.F r 1)).id ≠ tb.F r 13 := by rw [tb.decl_id]; omega
  have hb : ((tb.decl (tb.F r 1)).id == tb.F r 13) = false := by simpa using this
  simp only [LCtx.find?, List.find?_cons, hb]

/-! ### Substitution, lifting and abstraction kinds (`OP`: `n1` tag, `n2` k, `c` v, `n3` cutoff) -/

/-- Sort (`t = 2`), constant (`3`) and literal (`8`) nodes are left alone by every operation. -/
def kOpLeaf (t : Nat) : List Atom := [isCls 4, xAt 0 (.f 9), xTag 0 t, .eq (.f 10) (.f 9)]

theorem kOpLeaf_sound (t : Nat) (htt : t = 2 ∨ t = 3 ∨ t = 8) (hv : KEnv T tb capL capE r ρ)
    (hk : ∀ a ∈ kOpLeaf t, a.holds ρ) : RowSem T tb r := by
  simp only [kOpLeaf] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hb⟩ := hk
  rw [rowSem_op T tb h0, hb, ← ha0]
  have ht : tb.E (ρ (.ra 0)) 0 = t := by rw [ht0]; rcases htt with rfl | rfl | rfl <;> rfl
  rcases htt with rfl | rfl | rfl
  · rw [tb.dE_sort ht]; exact opApply_sort ..
  · rw [tb.dE_const ht]; exact opApply_const ..
  · rw [tb.dE_lit ht]; exact opApply_lit ..

def kOpFvarKeep : List Atom := [isCls 4, xAt 0 (.f 9), xTag 0 1, .le (.f 13) (.c 1), .eq (.f 10) (.f 9)]

theorem kOpFvarKeep_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpFvarKeep, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpFvarKeep] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hle, hb⟩ := hk
  rw [rowSem_op T tb h0, hb, ← ha0, tb.dE_fvar ht0]; exact opApply_fvar _ _ _ _ _ hle

def kOpBvarAbs : List Atom := [isCls 4, xAt 0 (.f 9), xTag 0 0, .eq (.f 13) (.c 2), .eq (.f 10) (.f 9)]

theorem kOpBvarAbs_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpBvarAbs, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpBvarAbs] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hb⟩ := hk
  rw [rowSem_op T tb h0, hb, ← ha0, tb.dE_bvar ht0, h2, opApply_abs]; rfl

/-- Instantiation or lifting (`n1 ≤ 1`) at a cutoff at or above the entry's range is the
identity: one row for a subterm with no loose bound variable at or above the cutoff. -/
def kOpKeep : List Atom :=
  [isCls 4, xAt 0 (.f 9), .le (.f 13) (.c 1), .le (rX 0 8) (.f 15), .eq (.f 10) (.f 9)]

theorem kOpKeep_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpKeep, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpKeep] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht, hle, hb⟩ := hk
  have hr := (hv.rng _ hv.aE0).1
  rw [ha0] at hr hle
  rw [rowSem_op T tb h0, hb]
  have hc : (tb.dE (tb.F r 9)).bvarRange ≤ tb.F r 15 := Nat.le_trans hr hle
  rcases (by omega : tb.F r 13 = 0 ∨ tb.F r 13 = 1) with e | e <;> rw [e]
  · exact Expr.instAt_of_range_le _ _ _ hc
  · exact Expr.liftLoose_of_range_le _ _ _ hc

/-- Abstraction (`n1 = 2`) of a variable at or above the entry's free-variable bound is the
identity. -/
def kOpAbsKeep : List Atom :=
  [isCls 4, xAt 0 (.f 9), .eq (.f 13) (.c 2), .le (rX 0 9) (.f 14), .eq (.f 10) (.f 9)]

theorem kOpAbsKeep_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpAbsKeep, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpAbsKeep] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht, hle, hb⟩ := hk
  have hf := (hv.rng _ hv.aE0).2
  rw [ha0] at hf hle
  rw [rowSem_op T tb h0, hb, ht, opApply_abs]
  apply Expr.abstractAt_of_not_hasFVarId
  cases hx : (tb.dE (tb.F r 9)).hasFVarId (tb.F r 14)
  · rfl
  · have := hf _ hx; omega

def kInstBvarLt : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 0, .eq (.f 13) (.c 0), .lt (rX 0 1) (.f 15), .eq (.f 10) (.f 9)]

theorem kInstBvarLt_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kInstBvarLt, a.holds ρ) :
    RowSem T tb r := by
  simp only [kInstBvarLt] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hlt, hb⟩ := hk
  rw [rowSem_op T tb h0, hb, ← ha0, tb.dE_bvar ht0, h2, opApply_inst]
  simp [Expr.instAt, hlt]

def kInstBvarEq : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 0, .eq (.f 13) (.c 0), .eq (rX 0 1) (.f 15),
   pCls 1 4, .eq (rP 1 13) (.c 1), .eq (rP 1 14) (.f 15), .eq (rP 1 15) (.c 0), .eq (rP 1 9) (.f 11),
   .eq (rP 1 10) (.f 10)]

theorem kInstBvarEq_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kInstBvarEq, a.holds ρ) :
    RowSem T tb r := by
  simp only [kInstBvarEq] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, heq, hp0, hp1, hp2, hp3, hp4, hp5⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, opApply_lift] at hp
  rw [rowSem_op T tb h0, ← ha0, tb.dE_bvar ht0, h2, opApply_inst, heq, ← hp]
  simp [Expr.instAt]

def kInstBvarGt : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 0, .eq (.f 13) (.c 0), .lt (.f 15) (rX 0 1), xAt 1 (.f 10), xTag 1 0,
   .add (rX 1 1) (.c 1) (rX 0 1)]

theorem kInstBvarGt_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kInstBvarGt, a.holds ρ) :
    RowSem T tb r := by
  simp only [kInstBvarGt] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hlt, ha1, ht1, hadd⟩ := hk
  rw [rowSem_op T tb h0, ← ha0, ← ha1, tb.dE_bvar ht0, tb.dE_bvar ht1, h2, opApply_inst]
  simp only [Expr.instAt]
  rw [ite_f (by omega), ite_f (by omega)]
  congr 1; omega

def kLiftBvarLt : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 0, .eq (.f 13) (.c 1), .lt (rX 0 1) (.f 15), .eq (.f 10) (.f 9)]

theorem kLiftBvarLt_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kLiftBvarLt, a.holds ρ) :
    RowSem T tb r := by
  simp only [kLiftBvarLt] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hlt, hb⟩ := hk
  rw [rowSem_op T tb h0, hb, ← ha0, tb.dE_bvar ht0, h2, opApply_lift]
  simp [Expr.liftLoose, hlt]

def kLiftBvarGe : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 0, .eq (.f 13) (.c 1), .le (.f 15) (rX 0 1), xAt 1 (.f 10), xTag 1 0,
   .add (rX 0 1) (.f 14) (rX 1 1)]

theorem kLiftBvarGe_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kLiftBvarGe, a.holds ρ) :
    RowSem T tb r := by
  simp only [kLiftBvarGe] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hle, ha1, ht1, hadd⟩ := hk
  rw [rowSem_op T tb h0, ← ha0, ← ha1, tb.dE_bvar ht0, tb.dE_bvar ht1, h2, opApply_lift]
  simp only [Expr.liftLoose]
  rw [ite_f (by omega), hadd]

def kAbsFvarEq : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 1, .eq (.f 13) (.c 2), .eq (rX 0 1) (.f 14), xAt 1 (.f 10), xTag 1 0,
   .eq (rX 1 1) (.f 15)]

theorem kAbsFvarEq_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kAbsFvarEq, a.holds ρ) :
    RowSem T tb r := by
  simp only [kAbsFvarEq] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hx, ha1, ht1, hc⟩ := hk
  rw [rowSem_op T tb h0, ← ha0, ← ha1, tb.dE_fvar ht0, tb.dE_bvar ht1, h2, opApply_abs]
  simp [Expr.abstractAt, hx, hc]

/-- `fvar y` with `y < x` (`kAbsFvarLt`) or `x < y` (`kAbsFvarGt`) is left alone by abstraction. -/
def kAbsFvarLt : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 1, .eq (.f 13) (.c 2), .lt (rX 0 1) (.f 14), .eq (.f 10) (.f 9)]
def kAbsFvarGt : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 1, .eq (.f 13) (.c 2), .lt (.f 14) (rX 0 1), .eq (.f 10) (.f 9)]

theorem absFvarNe_sem (h0 : tb.F r 0 = 4) (ht0 : tb.E (ρ (.ra 0)) 0 = 1)
    (ha0 : ρ (.ra 0) = tb.F r 9) (h2 : tb.F r 13 = 2) (hne : tb.E (ρ (.ra 0)) 1 ≠ tb.F r 14)
    (hb : tb.F r 10 = tb.F r 9) : RowSem T tb r := by
  rw [rowSem_op T tb h0, hb, ← ha0, tb.dE_fvar ht0, h2, opApply_abs]
  simp only [Expr.abstractAt]
  rw [ite_f hne]

theorem kAbsFvarLt_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kAbsFvarLt, a.holds ρ) :
    RowSem T tb r := by
  simp only [kAbsFvarLt] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hne, hb⟩ := hk
  exact absFvarNe_sem h0 ht0 ha0 h2 (by omega) hb

theorem kAbsFvarGt_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kAbsFvarGt, a.holds ρ) :
    RowSem T tb r := by
  simp only [kAbsFvarGt] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, h2, hne, hb⟩ := hk
  exact absFvarNe_sem h0 ht0 ha0 h2 (by omega) hb

/-- Congruence through an application node: both children by sub-operations `p1`, `p2`. -/
def sameOp (k : Nat) : List Atom :=
  [pCls k 4, .eq (rP k 13) (.f 13), .eq (rP k 14) (.f 14), .eq (rP k 11) (.f 11)]

def kOpApp : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 4, xAt 1 (.f 10), xTag 1 4] ++
  sameOp 1 ++ [.eq (rP 1 15) (.f 15), .eq (rP 1 9) (rX 0 2), .eq (rP 1 10) (rX 1 2)] ++
  sameOp 2 ++ [.eq (rP 2 15) (.f 15), .eq (rP 2 9) (rX 0 3), .eq (rP 2 10) (rX 1 3)]

theorem kOpApp_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpApp, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpApp, sameOp, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hq0, hq1, hq2, hq3, hq4, hq5, hq6⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, hp6] at hp
  have hq := (rowSem_op T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, hq4, hq5, hq6] at hq
  rw [rowSem_op T tb h0, ← ha0, ← ha1, hv.app hv.aE0 ht0, hv.app hv.aE1 ht1, opApply_app, hp, hq]

/-- Congruence through `λ` (`t = 5`) / `Π` (`t = 6`): the body's cutoff is one more. -/
def kOpBinder (t : Nat) : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 t, xAt 1 (.f 10), xTag 1 t] ++
  sameOp 1 ++ [.eq (rP 1 15) (.f 15), .eq (rP 1 9) (rX 0 2), .eq (rP 1 10) (rX 1 2)] ++
  sameOp 2 ++ [.add (.f 15) (.c 1) (rP 2 15), .eq (rP 2 9) (rX 0 3), .eq (rP 2 10) (rX 1 3)]

theorem kOpLam_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpBinder 5, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpBinder, sameOp, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hq0, hq1, hq2, hq3, hq4, hq5, hq6⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, hp6] at hp
  have hq := (rowSem_op T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, ← hq4, hq5, hq6] at hq
  rw [rowSem_op T tb h0, ← ha0, ← ha1, hv.lam hv.aE0 ht0, hv.lam hv.aE1 ht1, opApply_lam, hp, hq]

theorem kOpPi_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpBinder 6, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpBinder, sameOp, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hq0, hq1, hq2, hq3, hq4, hq5, hq6⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, hp6] at hp
  have hq := (rowSem_op T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, ← hq4, hq5, hq6] at hq
  rw [rowSem_op T tb h0, ← ha0, ← ha1, hv.pi hv.aE0 ht0, hv.pi hv.aE1 ht1, opApply_pi, hp, hq]

def kOpLet : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 7, xAt 1 (.f 10), xTag 1 7] ++
  sameOp 1 ++ [.eq (rP 1 15) (.f 15), .eq (rP 1 9) (rX 0 2), .eq (rP 1 10) (rX 1 2)] ++
  sameOp 2 ++ [.eq (rP 2 15) (.f 15), .eq (rP 2 9) (rX 0 3), .eq (rP 2 10) (rX 1 3)] ++
  sameOp 3 ++ [.add (.f 15) (.c 1) (rP 3 15), .eq (rP 3 9) (rX 0 4), .eq (rP 3 10) (rX 1 4)]

theorem kOpLet_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpLet, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpLet, sameOp, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hq0, hq1, hq2, hq3, hq4, hq5, hq6,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, hp6] at hp
  have hq := (rowSem_op T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, hq4, hq5, hq6] at hq
  have hs := (rowSem_op T tb hs0).1 (hv.prem 4 (by decide) (by decide))
  rw [hs1, hs2, hs3, ← hs4, hs5, hs6] at hs
  rw [rowSem_op T tb h0, ← ha0, ← ha1, hv.letE hv.aE0 ht0, hv.letE hv.aE1 ht1, opApply_letE, hp, hq, hs]

def kOpProj : List Atom :=
  [isCls 4, xAt 0 (.f 9), xTag 0 9, xAt 1 (.f 10), xTag 1 9, .eq (rX 0 1) (rX 1 1), .eq (rX 0 5) (rX 1 5)] ++
  sameOp 1 ++ [.eq (rP 1 15) (.f 15), .eq (rP 1 9) (rX 0 2), .eq (rP 1 10) (rX 1 2)]

theorem kOpProj_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kOpProj, a.holds ρ) :
    RowSem T tb r := by
  simp only [kOpProj, sameOp, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hs, hi, hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩ := hk
  have hp := (rowSem_op T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, hp4, hp5, hp6] at hp
  rw [rowSem_op T tb h0, ← ha0, ← ha1, hv.proj hv.aE0 ht0, hv.proj hv.aE1 ht1, opApply_proj, hp, hs, hi]

/-! ### Typing kinds -/

def kTyFvar : List Atom :=
  [isCls 1, xAt 0 (.f 9), xTag 0 1, pCls 1 3, pCtx 1, .eq (rP 1 13) (rX 0 1), .eq (.f 3) (rP 1 2),
   pCls 2 2, .le (.c 1) (rP 2 15), .eq (.f 10) (rP 2 9)]

theorem kTyFvar_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyFvar, a.holds ρ) : RowSem T tb r := by
  simp only [kTyFvar] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hm0, hm1, hm2, hd, hc0, hc1, hc2⟩ := hk
  have hm := (rowSem_mem T tb hm0).1 (hv.prem 2 (by decide) (by decide))
  rw [hm1, hm2, ← hd] at hm
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 3 (by decide) (by decide))
  rw [(tb.ctx_cons hcs hc1).1] at hm
  simp only [List.head?_cons] at hm
  rw [rowSem_ty T tb h0, ← ha0, tb.dE_fvar ht0, hc2, ← tb.decl_ty]
  exact .fvar hm

def kTySort : List Atom :=
  [isCls 1, xAt 0 (.f 9), xTag 0 2, xAt 1 (.f 10), xTag 1 2, .eq (.ra 4) (rX 1 6), .eq (rV 0 0) (.c 1),
   .eq (rV 0 1) (rX 0 6)]

theorem kTySort_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTySort, a.holds ρ) : RowSem T tb r := by
  simp only [kTySort] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hl0, hs, hc⟩ := hk
  have hw := hv.aL0
  rw [hl0] at hw hs hc
  rcases hv.wL _ hw with ⟨h, _⟩ | ⟨_, h1, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · omega
  · have hsucc := denL_succ tb.L hs h1
    rw [hc] at hsucc h1
    have hcl := (denL_closed tb.L capL hv.wL _ (Nat.lt_trans h1 hw)).2
    rw [rowSem_ty T tb h0, ← ha0, ← ha1, tb.dE_sort ht0, tb.dE_sort ht1, hsucc]
    exact .sort (by simp [Level.paramsIn, hcl])
  · omega
  · omega

def kTyAx : List Atom := [isCls 1, pCls 1 8, .eq (rP 1 9) (.f 9), .eq (rP 1 10) (.f 10)]

theorem kTyAx_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyAx, a.holds ρ) : RowSem T tb r := by
  simp only [kTyAx] at hk; unpack hk using hv
  obtain ⟨h0, hp0, hp1, hp2⟩ := hk
  have hp := (rowSem_axt T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2] at hp
  rw [rowSem_ty T tb h0]; exact hp _

def kTyApp : List Atom :=
  [isCls 1, xAt 0 (.f 9), xTag 0 4, pCls 1 1, pCtx 1, .eq (rP 1 9) (rX 0 2), xAt 1 (rP 1 10), xTag 1 6,
   pCls 2 1, pCtx 2, .eq (rP 2 9) (rX 0 3), .eq (rP 2 10) (rX 1 2),
   pCls 3 4, .eq (rP 3 13) (.c 0), .eq (rP 3 11) (rX 0 3), .eq (rP 3 15) (.c 0), .eq (rP 3 9) (rX 1 3),
   .eq (rP 3 10) (.f 10)]

theorem kTyApp_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyApp, a.holds ρ) : RowSem T tb r := by
  simp only [kTyApp] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hp0, hp1, hp2, ha1, ht1, hq0, hq1, hq2, hq3, hs0, hs1, hs2, hs3, hs4, hs5⟩ := hk
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, ← ha1, hv.pi hv.aE1 ht1] at hp
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3] at hq
  have hs := (rowSem_op T tb hs0).1 (hv.prem 4 (by decide) (by decide))
  rw [hs1, hs2, hs3, hs4, hs5, opApply_inst] at hs
  rw [rowSem_ty T tb h0, ← ha0, hv.app hv.aE0 ht0, ← hs]
  exact .app hp hq

def kTyLam : List Atom :=
  [isCls 1, xAt 0 (.f 9), xTag 0 5, xAt 1 (.f 10), xTag 1 6, .eq (rX 0 2) (rX 1 2),
   pCls 1 1, pCtx 1, .eq (rP 1 9) (rX 0 2), xAt 2 (rP 1 10), xTag 2 2,
   pCls 2 2, .eq (rP 2 15) (.c 1), .eq (rP 2 2) (.f 1), .eq (rP 2 9) (rX 0 2),
   pCls 3 1, .eq (rP 3 1) (.f 3),
   pCls 4 4, .eq (rP 4 13) (.c 2), .eq (rP 4 14) (rP 2 13), .eq (rP 4 15) (.c 0), .eq (rP 4 9) (rP 3 9),
   .eq (rP 4 10) (rX 0 3),
   pCls 5 4, .eq (rP 5 13) (.c 2), .eq (rP 5 14) (rP 2 13), .eq (rP 5 15) (.c 0), .eq (rP 5 9) (rP 3 10),
   .eq (rP 5 10) (rX 1 3)]

theorem kTyLam_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyLam, a.holds ρ) : RowSem T tb r := by
  simp only [kTyLam] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hdom, hp0, hp1, hp2, ha2, ht2, hc0, hc1, hc2, hc3, hq0, hq1,
    ho0, ho1, ho2, ho3, ho4, ho5, hn0, hn1, hn2, hn3, hn4, hn5⟩ := hk
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, ← ha2, tb.dE_sort ht2] at hp
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 3 (by decide) (by decide))
  have hfr := (tb.ctx_cons hcs (by omega)).2.2
  rw [hc2] at hfr
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 4 (by decide) (by decide))
  rw [hq1, tb.cdecl_of hcs hc1, hc2, hc3] at hq
  have ho := (rowSem_op T tb ho0).1 (hv.prem 5 (by decide) (by decide))
  rw [ho1, ho2, ho3, ho4, ho5, opApply_abs] at ho
  have hn := (rowSem_op T tb hn0).1 (hv.prem 6 (by decide) (by decide))
  rw [hn1, hn2, hn3, hn4, hn5, opApply_abs] at hn
  rw [rowSem_ty T tb h0, ← ha0, ← ha1, hv.lam hv.aE0 ht0, hv.pi hv.aE1 ht1, ← ho, ← hn, ← hdom]
  exact .lam hfr hp hq

def kTyPi : List Atom :=
  [isCls 1, xAt 0 (.f 9), xTag 0 6, xAt 1 (.f 10), xTag 1 2, .eq (.ra 4) (rX 1 6), .eq (rV 0 0) (.c 3),
   pCls 1 1, pCtx 1, .eq (rP 1 9) (rX 0 2), xAt 2 (rP 1 10), xTag 2 2, .eq (rX 2 6) (rV 0 1),
   pCls 2 2, .eq (rP 2 15) (.c 1), .eq (rP 2 2) (.f 1), .eq (rP 2 9) (rX 0 2),
   pCls 3 1, .eq (rP 3 1) (.f 3), xAt 3 (rP 3 10), xTag 3 2, .eq (rX 3 6) (rV 0 2),
   pCls 4 4, .eq (rP 4 13) (.c 2), .eq (rP 4 14) (rP 2 13), .eq (rP 4 15) (.c 0), .eq (rP 4 9) (rP 3 9),
   .eq (rP 4 10) (rX 0 3)]

theorem kTyPi_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyPi, a.holds ρ) : RowSem T tb r := by
  simp only [kTyPi] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, ha1, ht1, hl0, hl1, hp0, hp1, hp2, ha2, ht2, hu, hc0, hc1, hc2, hc3, hq0, hq1,
    ha3, ht3, hw, ho0, ho1, ho2, ho3, ho4, ho5⟩ := hk
  have hwc := hv.aL0
  rw [hl0] at hwc hl1 hu hw
  have himax : denL tb.L (tb.E (ρ (.ra 1)) 6) =
      .imax (denL tb.L (tb.L (tb.E (ρ (.ra 1)) 6) 1)) (denL tb.L (tb.L (tb.E (ρ (.ra 1)) 6) 2)) := by
    rcases hv.wL _ hwc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
    · omega
    · omega
    · omega
    · exact denL_imax tb.L hl1 h1 h2
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, ← ha2, tb.dE_sort ht2, hu] at hp
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 3 (by decide) (by decide))
  have hfr := (tb.ctx_cons hcs (by omega)).2.2
  rw [hc2] at hfr
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 4 (by decide) (by decide))
  rw [hq1, tb.cdecl_of hcs hc1, hc2, hc3, ← ha3, tb.dE_sort ht3, hw] at hq
  have ho := (rowSem_op T tb ho0).1 (hv.prem 5 (by decide) (by decide))
  rw [ho1, ho2, ho3, ho4, ho5, opApply_abs] at ho
  rw [rowSem_ty T tb h0, ← ha0, ← ha1, hv.pi hv.aE0 ht0, tb.dE_sort ht1, himax, ← ho]
  exact .forallE hfr hp hq

def kTyLet : List Atom :=
  [isCls 1, xAt 0 (.f 9), xTag 0 7,
   pCls 1 1, pCtx 1, .eq (rP 1 9) (rX 0 2), xAt 1 (rP 1 10), xTag 1 2,
   pCls 2 1, pCtx 2, .eq (rP 2 9) (rX 0 3), .eq (rP 2 10) (rX 0 2),
   pCls 3 2, .eq (rP 3 15) (.c 2), .eq (rP 3 2) (.f 1), .eq (rP 3 9) (rX 0 2), .eq (rP 3 10) (rX 0 3),
   pCls 4 1, .eq (rP 4 1) (.f 4),
   pCls 5 4, .eq (rP 5 13) (.c 2), .eq (rP 5 14) (rP 3 13), .eq (rP 5 15) (.c 0), .eq (rP 5 9) (rP 4 9),
   .eq (rP 5 10) (rX 0 4),
   pCls 6 4, .eq (rP 6 13) (.c 2), .eq (rP 6 14) (rP 3 13), .eq (rP 6 15) (.c 0), .eq (rP 6 9) (rP 4 10),
   pCls 7 4, .eq (rP 7 13) (.c 0), .eq (rP 7 11) (rX 0 3), .eq (rP 7 15) (.c 0), .eq (rP 7 9) (rP 6 10),
   .eq (rP 7 10) (.f 10)]

theorem kTyLet_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyLet, a.holds ρ) : RowSem T tb r := by
  simp only [kTyLet] at hk; unpack hk using hv
  obtain ⟨h0, ha0, ht0, hp0, hp1, hp2, ha1, ht1, hq0, hq1, hq2, hq3, hc0, hc1, hc2, hc3, hc4,
    hb0, hb1, ho0, ho1, ho2, ho3, ho4, ho5, hn0, hn1, hn2, hn3, hn4, hs0, hs1, hs2, hs3, hs4, hs5⟩ := hk
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, ← ha1, tb.dE_sort ht1] at hp
  have hq := (rowSem_ty T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3] at hq
  have hcs := (rowSem_ctx T tb hc0).1 (hv.prem 4 (by decide) (by decide))
  have hfr := (tb.ctx_cons hcs (by omega)).2.2
  rw [hc2] at hfr
  have hb := (rowSem_ty T tb hb0).1 (hv.prem 5 (by decide) (by decide))
  rw [hb1, tb.ldecl_of hcs hc1, hc2, hc3, hc4] at hb
  have ho := (rowSem_op T tb ho0).1 (hv.prem 6 (by decide) (by decide))
  rw [ho1, ho2, ho3, ho4, ho5, opApply_abs] at ho
  have hn := (rowSem_op T tb hn0).1 (hv.prem 7 (by decide) (by decide))
  rw [hn1, hn2, hn3, hn4, opApply_abs] at hn
  have hs := (rowSem_op T tb hs0).1 (hv.prem 8 (by decide) (by decide))
  rw [hs1, hs2, hs3, hs4, hs5, opApply_inst, ← hn] at hs
  rw [rowSem_ty T tb h0, ← ha0, hv.letE hv.aE0 ht0, ← ho, ← hs]
  exact .letE hfr hp hq hb

/-- Conversion of the type along an equation at a sort. -/
def kTyConv : List Atom :=
  [isCls 1, pCls 1 1, pCtx 1, .eq (rP 1 9) (.f 9), pCls 2 0, pCtx 2, .eq (rP 2 9) (rP 1 10),
   .eq (rP 2 10) (.f 10), xAt 0 (rP 2 11), xTag 0 2]

theorem kTyConv_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyConv, a.holds ρ) : RowSem T tb r := by
  simp only [kTyConv] at hk; unpack hk using hv
  obtain ⟨h0, hp0, hp1, hp2, hq0, hq1, hq2, hq3, ha0, ht0⟩ := hk
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2] at hp
  have hq := (rowSem_conv T tb hq0).1 (hv.prem 3 (by decide) (by decide))
  rw [hq1, hq2, hq3, ← ha0, tb.dE_sort ht0] at hq
  rw [rowSem_ty T tb h0]; exact .conv hp hq

/-- The right side `a` of an equation `x ≡ a : b` has its type. -/
def kTyOfConv : List Atom :=
  [isCls 1, pCls 1 0, pCtx 1, .eq (rP 1 10) (.f 9), .eq (rP 1 11) (.f 10)]

theorem kTyOfConv_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kTyOfConv, a.holds ρ) :
    RowSem T tb r := by
  simp only [kTyOfConv] at hk; unpack hk using hv
  obtain ⟨h0, hp0, hp1, hp2, hp3⟩ := hk
  have hp := (rowSem_conv T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3] at hp
  rw [rowSem_ty T tb h0]; exact .ofDefEq hp

/-- The goal: `p1 : HasType Γ a b` with `Γ = ctx g` empty. -/
def kGoal : List Atom :=
  [isCls 9, pCls 0 2, .eq (rP 0 15) (.c 0), pCls 1 1, .eq (rP 1 1) (.f 1), .eq (rP 1 9) (.f 9),
   .eq (rP 1 10) (.f 10)]

theorem kGoal_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kGoal, a.holds ρ) : RowSem T tb r := by
  simp only [kGoal] at hk; unpack hk using hv
  obtain ⟨h0, hg0, hg1, hp0, hp1, hp2, hp3⟩ := hk
  have hp := (rowSem_ty T tb hp0).1 (hv.prem 2 (by decide) (by decide))
  rw [hp1, hp2, hp3, tb.dC_nil hg1] at hp
  rw [rowSem_goal T tb h0]; exact hp

/-! ### Iota: a walk over the redex's arguments, then the rule -/

theorem schema_m_le {σ : Nat} (h : SchemaSem T tb σ) : tb.F σ 15 ≤ tb.F σ 13 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnp, _, hm, _, _⟩ := h
  omega

theorem mkApps_snoc (f : Expr) (as : List Expr) (a : Expr) :
    Expr.mkApps f (as ++ [a]) = .app (Expr.mkApps f as) a := by
  rw [mkApps_append]; rfl

def kIStart : List Atom :=
  [isCls 5, pCls 1 6, .eq (.f 13) (.c 0), .eq (.f 9) (rP 1 9), .eq (.f 10) (rP 1 10), .eq (.f 11) (rP 1 11)]

theorem kIStart_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kIStart, a.holds ρ) : RowSem T tb r := by
  simp only [kIStart] at hk; unpack hk using hv
  obtain ⟨h0, hs0, hj, hL, hR, hK⟩ := hk
  rw [rowSem_walk T tb h0]
  refine ⟨hs0, [], [], by simp [hj], by simp [hj], by rw [hL]; rfl, by rw [hK]; rfl, ?_⟩
  rw [hR]; simp [Expr.mkApps]

/-- The walk invariant of the previous row, re-expressed over this row's schema. -/
theorem walk_prev (hv : KEnv T tb capL capE r ρ) (hw0 : tb.F (tb.F r 3) 0 = 5)
    (hσ : tb.F (tb.F r 3) 2 = tb.F r 2) :
    ∃ (pre cargs : List Expr), pre.length = min (tb.F (tb.F r 3) 13) (tb.F (tb.F r 2) 13) ∧
      cargs.length = tb.F (tb.F r 3) 13 - tb.F (tb.F r 2) 13 ∧
      tb.dE (tb.F (tb.F r 3) 9) = Expr.mkApps (tb.dE (tb.F (tb.F r 2) 9)) pre ∧
      tb.dE (tb.F (tb.F r 3) 11) = Expr.mkApps (tb.dE (tb.F (tb.F r 2) 11)) cargs ∧
      tb.dE (tb.F (tb.F r 3) 10) =
        Expr.mkApps (tb.dE (tb.F (tb.F r 2) 10)) (pre.take (tb.F (tb.F r 2) 15) ++ cargs.drop (tb.F (tb.F r 2) 16)) := by
  have hw := (rowSem_walk T tb hw0).1 (hv.prem 3 (by decide) (by decide))
  simp only [WalkSem, hσ] at hw
  exact hw.2

def kIPreSel : List Atom :=
  [isCls 5, pCls 1 6, pCls 2 5, .eq (rP 2 2) (.f 2), .add (rP 2 13) (.c 1) (.f 13), .lt (rP 2 13) (rP 1 15),
   xAt 0 (.f 9), xTag 0 4, .eq (rX 0 2) (rP 2 9), .eq (rX 0 3) (.f 12),
   xAt 1 (.f 10), xTag 1 4, .eq (rX 1 2) (rP 2 10), .eq (rX 1 3) (.f 12), .eq (.f 11) (rP 2 11)]

theorem kIPreSel_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kIPreSel, a.holds ρ) : RowSem T tb r := by
  simp only [kIPreSel] at hk; unpack hk using hv
  obtain ⟨h0, hs0, hw0, hσ, hj, hlt, ha0, ht0, hx0, hv0, ha1, ht1, hx1, hv1, hK⟩ := hk
  have hml := schema_m_le ((rowSem_schema T tb hs0).1 (hv.prem 2 (by decide) (by decide)))
  obtain ⟨pre, cargs, hl1, hl2, hL, hKK, hR⟩ := walk_prev hv hw0 hσ
  have hcn : cargs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hcn
  rw [rowSem_walk T tb h0]
  have e1 : (pre ++ [tb.dE (tb.F r 12)]).take (tb.F (tb.F r 2) 15) = pre ++ [tb.dE (tb.F r 12)] :=
    List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
  have e2 : pre.take (tb.F (tb.F r 2) 15) = pre := List.take_of_length_le (by omega)
  refine ⟨hs0, pre ++ [tb.dE (tb.F r 12)], [], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_nil]; omega
  · rw [← ha0, hv.app hv.aE0 ht0, hx0, hv0, hL, mkApps_snoc]
  · rw [hK, hKK]
  · rw [← ha1, hv.app hv.aE1 ht1, hx1, hv1, hR, e1, e2]
    simp [mkApps_snoc]

def kIPreUnsel : List Atom :=
  [isCls 5, pCls 1 6, pCls 2 5, .eq (rP 2 2) (.f 2), .add (rP 2 13) (.c 1) (.f 13), .le (rP 1 15) (rP 2 13),
   .lt (rP 2 13) (rP 1 13), xAt 0 (.f 9), xTag 0 4, .eq (rX 0 2) (rP 2 9), .eq (rX 0 3) (.f 12),
   .eq (.f 10) (rP 2 10), .eq (.f 11) (rP 2 11)]

theorem kIPreUnsel_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kIPreUnsel, a.holds ρ) :
    RowSem T tb r := by
  simp only [kIPreUnsel] at hk; unpack hk using hv
  obtain ⟨h0, hs0, hw0, hσ, hj, hle, hlt, ha0, ht0, hx0, hv0, hR', hK⟩ := hk
  obtain ⟨pre, cargs, hl1, hl2, hL, hKK, hR⟩ := walk_prev hv hw0 hσ
  have hcn : cargs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hcn
  rw [rowSem_walk T tb h0]
  refine ⟨hs0, pre ++ [tb.dE (tb.F r 12)], [], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_nil]; omega
  · rw [← ha0, hv.app hv.aE0 ht0, hx0, hv0, hL, mkApps_snoc]
  · rw [hK, hKK]
  · rw [hR', hR, List.take_append_of_le_length (by omega)]

def kICargDrop : List Atom :=
  [isCls 5, pCls 1 6, pCls 2 5, .eq (rP 2 2) (.f 2), .add (rP 2 13) (.c 1) (.f 13), .le (rP 1 13) (rP 2 13),
   .add (rP 1 13) (rP 1 16) (.f 14), .lt (rP 2 13) (.f 14),
   xAt 0 (.f 11), xTag 0 4, .eq (rX 0 2) (rP 2 11), .eq (rX 0 3) (.f 12),
   .eq (.f 9) (rP 2 9), .eq (.f 10) (rP 2 10)]

theorem kICargDrop_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kICargDrop, a.holds ρ) :
    RowSem T tb r := by
  simp only [kICargDrop] at hk; unpack hk using hv
  obtain ⟨h0, hs0, hw0, hσ, hj, hle, hsum, hlt, ha0, ht0, hx0, hv0, hL', hR'⟩ := hk
  obtain ⟨pre, cargs, hl1, hl2, hL, hKK, hR⟩ := walk_prev hv hw0 hσ
  rw [rowSem_walk T tb h0]
  have e1 : (cargs ++ [tb.dE (tb.F r 12)]).drop (tb.F (tb.F r 2) 16) = [] :=
    List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_singleton]; omega)
  have e2 : cargs.drop (tb.F (tb.F r 2) 16) = [] := List.drop_eq_nil_of_le (by omega)
  refine ⟨hs0, pre, cargs ++ [tb.dE (tb.F r 12)], by omega, ?_, by rw [hL', hL], ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · rw [← ha0, hv.app hv.aE0 ht0, hx0, hv0, hKK, mkApps_snoc]
  · rw [hR', hR, e1, e2]

def kICargSel : List Atom :=
  [isCls 5, pCls 1 6, pCls 2 5, .eq (rP 2 2) (.f 2), .add (rP 2 13) (.c 1) (.f 13),
   .add (rP 1 13) (rP 1 16) (.f 14), .le (.f 14) (rP 2 13),
   xAt 0 (.f 11), xTag 0 4, .eq (rX 0 2) (rP 2 11), .eq (rX 0 3) (.f 12),
   xAt 1 (.f 10), xTag 1 4, .eq (rX 1 2) (rP 2 10), .eq (rX 1 3) (.f 12), .eq (.f 9) (rP 2 9)]

theorem kICargSel_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kICargSel, a.holds ρ) :
    RowSem T tb r := by
  simp only [kICargSel] at hk; unpack hk using hv
  obtain ⟨h0, hs0, hw0, hσ, hj, hsum, hle, ha0, ht0, hx0, hv0, ha1, ht1, hx1, hv1, hL'⟩ := hk
  obtain ⟨pre, cargs, hl1, hl2, hL, hKK, hR⟩ := walk_prev hv hw0 hσ
  rw [rowSem_walk T tb h0]
  refine ⟨hs0, pre, cargs ++ [tb.dE (tb.F r 12)], by omega, ?_, by rw [hL', hL], ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · rw [← ha0, hv.app hv.aE0 ht0, hx0, hv0, hKK, mkApps_snoc]
  · rw [← ha1, hv.app hv.aE1 ht1, hx1, hv1, hR, List.drop_append_of_le_length (by omega),
      ← List.append_assoc, mkApps_snoc]

/-- `ι`: the completed walk `p1` (over schema `p2`) gives `rec pre (k cargs) ≡ rhs kept`, at the type
`p3` finds for the redex. -/
def kIota : List Atom :=
  [isCls 0, pCls 1 5, .eq (.f 3) (rP 1 2), pCls 2 6, .add (rP 2 13) (rP 2 14) (rP 1 13),
   xAt 0 (.f 9), xTag 0 4, .eq (rX 0 2) (rP 1 9), .eq (rX 0 3) (rP 1 11), .eq (.f 10) (rP 1 10)] ++
  tyPrem 3 (.f 9) (.f 11)

theorem kIota_sound (hv : KEnv T tb capL capE r ρ) (hk : ∀ a ∈ kIota, a.holds ρ) : RowSem T tb r := by
  simp only [kIota, tyPrem, List.cons_append, List.nil_append] at hk; unpack hk using hv
  obtain ⟨h0, hw0, hσ, hs0, hj, ha0, ht0, hx0, hx1, hR', hy0, hy1, hy2, hy3⟩ := hk
  have hy := (rowSem_ty T tb hy0).1 (hv.prem 4 (by decide) (by decide))
  rw [hy1, hy2, hy3, ← ha0, hv.app hv.aE0 ht0, hx0, hx1] at hy
  have hw := (rowSem_walk T tb hw0).1 (hv.prem 2 (by decide) (by decide))
  simp only [WalkSem, ← hσ] at hw
  obtain ⟨_, pre, cargs, hl1, hl2, hL, hK, hR⟩ := hw
  have hsch := (rowSem_schema T tb hs0).1 (hv.prem 3 (by decide) (by decide))
  obtain ⟨rn, kn, us, cus, lps, ri, rule, hrH, hkH, hri, hrule, hus, hnp, hnk, hm, hdp, hrhs⟩ := hsch
  rw [hL, hK, hrH, hkH] at hy
  have hiota := DefEq.iota (T := T) (Γ := tb.dC (tb.F r 1)) (pre := pre) (cargs := cargs) (extra := [])
    (cus := cus) (A := tb.dE (tb.F r 11)) hri hrule hus (by omega) (by omega)
    (by rw [List.append_nil, mkApps_append]; exact hy)
  rw [List.append_nil, List.append_nil, mkApps_append] at hiota
  rw [rowSem_conv T tb h0, ← ha0, hv.app hv.aE0 ht0, hx0, hx1, hL, hK, hR', hR, hrH, hkH, hrhs, hm, hdp]
  exact hiota

end Kinds

/-! ## The kind tables -/

/-- The kinds a private fact row may take (its selector index is its position). -/
def factKinds : List (List Atom) :=
  [kRefl, kSymm, kTrans, kBeta, kZetaLet, kZetaFVar, kCongApp, kCongLam, kCongPi, kNone,
   kSortEq, kEtaLam, kProofIrrel, kAxConv, kIota,
   kTyFvar, kTySort, kTyAx, kTyApp, kTyLam, kTyPi, kTyLet, kTyConv,
   kCtxNil, kCtxDecl 1, kCtxDecl 2, kMemHere, kMemThere,
   kOpLeaf 2, kOpLeaf 3, kOpLeaf 8, kOpFvarKeep, kOpBvarAbs, kInstBvarLt, kInstBvarEq, kInstBvarGt,
   kLiftBvarLt, kLiftBvarGe, kAbsFvarEq, kAbsFvarLt, kAbsFvarGt, kOpApp, kOpBinder 5, kOpBinder 6, kOpLet,
   kOpProj,
   kIStart, kIPreSel, kIPreUnsel, kICargDrop, kICargSel, kOpKeep, kOpAbsKeep, kConvType, kTyOfConv]

/-- The kinds of the last fact row. -/
def goalKinds : List (List Atom) := [kGoal]

theorem factKinds_sound {T : TCtx} {tb : Tabs} {capL capE r : Nat} {ρ : Sym → Nat}
    (hv : KEnv T tb capL capE r ρ) : ∀ atoms ∈ factKinds, (∀ a ∈ atoms, a.holds ρ) → RowSem T tb r := by
  intro atoms hmem hk
  simp only [factKinds, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact kRefl_sound hv hk
  · exact kSymm_sound hv hk
  · exact kTrans_sound hv hk
  · exact kBeta_sound hv hk
  · exact kZetaLet_sound hv hk
  · exact kZetaFVar_sound hv hk
  · exact kCongApp_sound hv hk
  · exact kCongLam_sound hv hk
  · exact kCongPi_sound hv hk
  · exact kNone_sound hv hk
  · exact kSortEq_sound hv hk
  · exact kEtaLam_sound hv hk
  · exact kProofIrrel_sound hv hk
  · exact kAxConv_sound hv hk
  · exact kIota_sound hv hk
  · exact kTyFvar_sound hv hk
  · exact kTySort_sound hv hk
  · exact kTyAx_sound hv hk
  · exact kTyApp_sound hv hk
  · exact kTyLam_sound hv hk
  · exact kTyPi_sound hv hk
  · exact kTyLet_sound hv hk
  · exact kTyConv_sound hv hk
  · exact kCtxNil_sound hv hk
  · exact kCtxC_sound hv hk
  · exact kCtxL_sound hv hk
  · exact kMemHere_sound hv hk
  · exact kMemThere_sound hv hk
  · exact kOpLeaf_sound 2 (by decide) hv hk
  · exact kOpLeaf_sound 3 (by decide) hv hk
  · exact kOpLeaf_sound 8 (by decide) hv hk
  · exact kOpFvarKeep_sound hv hk
  · exact kOpBvarAbs_sound hv hk
  · exact kInstBvarLt_sound hv hk
  · exact kInstBvarEq_sound hv hk
  · exact kInstBvarGt_sound hv hk
  · exact kLiftBvarLt_sound hv hk
  · exact kLiftBvarGe_sound hv hk
  · exact kAbsFvarEq_sound hv hk
  · exact kAbsFvarLt_sound hv hk
  · exact kAbsFvarGt_sound hv hk
  · exact kOpApp_sound hv hk
  · exact kOpLam_sound hv hk
  · exact kOpPi_sound hv hk
  · exact kOpLet_sound hv hk
  · exact kOpProj_sound hv hk
  · exact kIStart_sound hv hk
  · exact kIPreSel_sound hv hk
  · exact kIPreUnsel_sound hv hk
  · exact kICargDrop_sound hv hk
  · exact kICargSel_sound hv hk
  · exact kOpKeep_sound hv hk
  · exact kOpAbsKeep_sound hv hk
  · exact kConvType_sound hv hk
  · exact kTyOfConv_sound hv hk

/-! ## Level and expression entries -/

/-- Level entry programs (reads: slot 0 = child `ch1`, slot 1 = child `ch2`). -/
def lvlKinds : List (List Atom) :=
  let lt2 : List Atom := [.lt (.f 1) .me, .lt (.f 2) .me]
  [[.eq (.f 0) (.c 0), .eq (.f 3) (.c 0)],
   [.eq (.f 0) (.c 1), .lt (.f 1) .me, .add (.rd 0 3) (.c 1) (.f 3)],
   [.eq (.f 0) (.c 2)] ++ lt2 ++ [.le (.rd 1 3) (.rd 0 3), .eq (.f 3) (.rd 0 3)],
   [.eq (.f 0) (.c 2)] ++ lt2 ++ [.le (.rd 0 3) (.rd 1 3), .eq (.f 3) (.rd 1 3)],
   [.eq (.f 0) (.c 3)] ++ lt2 ++ [.eq (.rd 1 3) (.c 0), .eq (.f 3) (.c 0)],
   [.eq (.f 0) (.c 3)] ++ lt2 ++ [.le (.c 1) (.rd 1 3), .le (.rd 1 3) (.rd 0 3), .eq (.f 3) (.rd 0 3)],
   [.eq (.f 0) (.c 3)] ++ lt2 ++ [.le (.c 1) (.rd 1 3), .le (.rd 0 3) (.rd 1 3), .eq (.f 3) (.rd 1 3)]]

theorem lvlKinds_sound (L : Nat → Nat → Nat) (h : Nat) (ρ : Sym → Nat)
    (hf : ∀ j, j < 4 → ρ (.f j) = L h j) (hc : ∀ n, ρ (.c n) = n % 2 ^ 64) (hme : ρ .me = h % 2 ^ 64)
    (hr0 : ∀ j, j < 4 → ρ (.rd 0 j) = L (L h 1) j) (hr1 : ∀ j, j < 4 → ρ (.rd 1 j) = L (L h 2) j)
    (atoms : List Atom) (hmem : atoms ∈ lvlKinds) (hk : ∀ a ∈ atoms, a.holds ρ) : LvlWF L h := by
  have hmod : h % 2 ^ 64 ≤ h := Nat.mod_le _ _
  simp only [lvlKinds, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (disch := decide) only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    Atom.holds, hf, hc, hme, hr0, hr1, Nat.reducePow, Nat.reduceMod] at hk <;> unfold LvlWF
  · exact .inl hk
  · obtain ⟨h0, h1, h2⟩ := hk; exact .inr (.inl ⟨h0, by omega, by omega⟩)
  · obtain ⟨h0, h1, h2, h3, h4⟩ := hk
    exact .inr (.inr (.inl ⟨h0, by omega, by omega, by rw [h4]; exact (Nat.max_eq_left h3).symm⟩))
  · obtain ⟨h0, h1, h2, h3, h4⟩ := hk
    exact .inr (.inr (.inl ⟨h0, by omega, by omega, by rw [h4]; exact (Nat.max_eq_right h3).symm⟩))
  · obtain ⟨h0, h1, h2, h3, h4⟩ := hk
    exact .inr (.inr (.inr ⟨h0, by omega, by omega, by rw [h4, h3]; rfl⟩))
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hk
    refine .inr (.inr (.inr ⟨h0, by omega, by omega, ?_⟩))
    rw [h5, ite_f (by omega)]; exact (Nat.max_eq_left h4).symm
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hk
    refine .inr (.inr (.inr ⟨h0, by omega, by omega, ?_⟩))
    rw [h5, ite_f (by omega)]; exact (Nat.max_eq_right h4).symm

/-- Expression entry programs (reads: slots `0, 1, 2` = children `ch1, ch2, ch3`; free word
`ra 0` = the entry's range plus one, for a binder body). -/
def exprKinds : List (List Atom) :=
  let rg (k : Nat) : List Atom := [.le (.rd k 8) (.f 8), .le (.rd k 9) (.f 9)]
  let body (k : Nat) : List Atom := [.add (.f 8) (.c 1) (.ra 0), .le (.rd k 8) (.ra 0), .le (.rd k 9) (.f 9)]
  [[.eq (.f 0) (.c 0), .lt (.f 1) (.f 8)], [.eq (.f 0) (.c 1), .lt (.f 1) (.f 9)],
   [.eq (.f 0) (.c 2)], [.eq (.f 0) (.c 3)], [.eq (.f 0) (.c 8)],
   [.eq (.f 0) (.c 4), .lt (.f 2) .me, .lt (.f 3) .me] ++ rg 0 ++ rg 1,
   [.eq (.f 0) (.c 5), .lt (.f 2) .me, .lt (.f 3) .me] ++ rg 0 ++ body 1,
   [.eq (.f 0) (.c 6), .lt (.f 2) .me, .lt (.f 3) .me] ++ rg 0 ++ body 1,
   [.eq (.f 0) (.c 7), .lt (.f 2) .me, .lt (.f 3) .me, .lt (.f 4) .me] ++ rg 0 ++ rg 1 ++ body 2,
   [.eq (.f 0) (.c 9), .lt (.f 2) .me] ++ rg 0]

theorem exprKinds_sound (E : Nat → Nat → Nat) (h : Nat) (ρ : Sym → Nat)
    (hf : ∀ j, j < 10 → ρ (.f j) = E h j) (hc : ∀ n, ρ (.c n) = n % 2 ^ 64) (hme : ρ .me = h % 2 ^ 64)
    (h0 : ∀ j, j < 10 → ρ (.rd 0 j) = E (E h 2) j) (h1 : ∀ j, j < 10 → ρ (.rd 1 j) = E (E h 3) j)
    (h2 : ∀ j, j < 10 → ρ (.rd 2 j) = E (E h 4) j)
    (atoms : List Atom) (hmem : atoms ∈ exprKinds) (hk : ∀ a ∈ atoms, a.holds ρ) :
    ExprWF E h ∧ ExprRangeLocal E h := by
  have hmod : h % 2 ^ 64 ≤ h := Nat.mod_le _ _
  simp only [exprKinds, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (disch := decide) only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    Atom.holds, hf, hc, hme, h0, h1, h2, Nat.reducePow, Nat.reduceMod] at hk <;>
  unfold ExprWF ExprRangeLocal <;> omega

/-! ## Soundness of the flat certificate -/

/-- What the circuit gives about one fact row: its fields and reads. -/
structure FView (tb : Tabs) (capL capE r : Nat) (ρ : Sym → Nat) : Prop where
  f : ∀ j, j < 17 → ρ (.f j) = tb.F r j
  c : ∀ n, ρ (.c n) = n % 2 ^ 64
  me : ρ .me = r % 2 ^ 64
  rF : ∀ k j, k < 8 → j < 17 → ρ (.rd k j) = tb.F (tb.F r (k + 1)) j
  rE0 : ∀ j, j < 10 → ρ (.rd 8 j) = tb.E (ρ (.ra 0)) j
  rE1 : ∀ j, j < 10 → ρ (.rd 9 j) = tb.E (ρ (.ra 1)) j
  rE2 : ∀ j, j < 10 → ρ (.rd 10 j) = tb.E (ρ (.ra 2)) j
  rE3 : ∀ j, j < 10 → ρ (.rd 11 j) = tb.E (ρ (.ra 3)) j
  rE4 : ∀ j, j < 10 → ρ (.rd 14 j) = tb.E (ρ (.ra 6)) j
  aE0 : ρ (.ra 0) < capE
  aE1 : ρ (.ra 1) < capE
  aE2 : ρ (.ra 2) < capE
  aE3 : ρ (.ra 3) < capE
  aE4 : ρ (.ra 6) < capE
  rL0 : ∀ j, j < 4 → ρ (.rd 12 j) = tb.L (ρ (.ra 4)) j
  rL1 : ∀ j, j < 4 → ρ (.rd 13 j) = tb.L (ρ (.ra 5)) j
  aL0 : ρ (.ra 4) < capL
  aL1 : ρ (.ra 5) < capL

/-- **The flat certificate is sound**: if the public rows are true, every level and expression
entry obeys its local rule and every private fact row satisfies the atoms of its common part and
of one of its kinds, then every fact row is true. -/
theorem flat_sound (T : TCtx) (tb : Tabs) (capL capE capF Q : Nat)
    (hL : ∀ h < capL, LvlWF tb.L h) (hE : ∀ h < capE, ExprWF tb.E h)
    (hR : ∀ h < capE, RangeWF tb.L tb.E h)
    (hpub : ∀ r < Q, RowSem T tb r)
    (hpriv : ∀ r, Q ≤ r → r < capF → ∃ ρ, FView tb capL capE r ρ ∧ (∀ a ∈ factCommon, a.holds ρ) ∧
      ∃ atoms ∈ (if r + 1 = capF then goalKinds else factKinds), ∀ a ∈ atoms, a.holds ρ) :
    ∀ r < capF, RowSem T tb r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    by_cases hq : r < Q
    · exact hpub r hq
    obtain ⟨ρ, fv, hcm, atoms, hmem, hk⟩ := hpriv r (by omega) hr
    have hlt : ∀ j, 1 ≤ j → j ≤ 8 → tb.F r j < r := by
      intro j h1 h2
      have := hcm (.lt (.f j) .me) (by
        simp only [factCommon, List.mem_map, List.mem_range]
        exact ⟨j - 1, by omega, by congr 2; omega⟩)
      simp only [Atom.holds] at this
      rw [fv.f j (by omega), fv.me] at this
      exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
    have hv : KEnv T tb capL capE r ρ :=
      ⟨fv.f, fv.c, fv.me, fv.rF, fv.rE0, fv.rE1, fv.rE2, fv.rE3, fv.rE4, fv.aE0, fv.aE1, fv.aE2, fv.aE3,
        fv.aE4, fv.rL0, fv.rL1, fv.aL0, fv.aL1, hlt, fun r' hr' => ih r' hr' (Nat.lt_trans hr' hr), hL, hE, hR⟩
    split at hmem
    · simp only [goalKinds, List.mem_singleton] at hmem
      subst hmem; exact kGoal_sound hv hk
    · exact factKinds_sound hv atoms hmem hk

end PanZk.ZkLean.Flat

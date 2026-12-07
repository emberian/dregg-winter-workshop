/-
# PanZk.ZkLean.Syntax — kernel expressions, the `2 × Word64` arena, and the substitution table

Kernel expressions have no metavariable constructor: an `Expr` is a `bvar`, `fvar`, `sort`,
`const`, `app`, `lam`, `forallE`, `letE`, `lit` or `proj`, so an elaborator hole cannot be
represented. Names (constants, free variables, universe parameters) are interned as `Nat`.

The circuit stores expressions in a write-once arena of `2 × UInt64` rows addressed by `UInt32`
handles. Each row carries two summaries computed in `O(1)` from its children's rows:

* `bvarRange` (16 bits): one more than the largest loose de Bruijn index (`0` when closed). It
  replaces a 1-bit "has loose bvar" flag: `bvarRange e ≤ k` makes lifting and instantiation at
  cutoff `k` the identity (`liftLoose_of_range_le`, `instAt_of_range_le`) for every `k`, which a
  single bit cannot express (`PanZk.ZkLean.Teeth`).
* `hasFVar` (1 bit): whether a free variable occurs.

`decodeArena` checks every row against these local rules (children strictly earlier, summaries
recomputed, no 16-bit overflow) and `decodeArena_range` proves the stored summaries equal the
recursive definitions. `SubstRow` is the flat `(src, cutoff, arg, dst)` witness table for
instantiation; `checkSubstTable_sound` proves each accepted row denotes `instAt`.
-/

namespace PanZk.ZkLean

set_option autoImplicit false

/-! ## Levels and expressions -/

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Lit where
  | natVal (n : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Expr where
  | bvar (i : Nat)
  | fvar (x : Nat)
  | sort (u : Level)
  | const (c : Nat) (us : List Level)
  | app (f a : Expr)
  | lam (ty body : Expr)
  | forallE (ty body : Expr)
  | letE (ty val body : Expr)
  | lit (l : Lit)
  | proj (s : Nat) (i : Nat) (e : Expr)
  deriving DecidableEq, Repr, Inhabited

namespace Level

/-- Substitute universe parameters `ps[i] ↦ us[i]`. -/
def instParams (ps : List Nat) (us : List Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (instParams ps us l)
  | .max a b => .max (instParams ps us a) (instParams ps us b)
  | .imax a b => .imax (instParams ps us a) (instParams ps us b)
  | .param n => (lookup ps us n).getD (.param n)
where
  lookup : List Nat → List Level → Nat → Option Level
    | p :: ps, u :: us, n => if p = n then some u else lookup ps us n
    | _, _, _ => none

/-- Universe parameters occurring in a level. -/
def params : Level → List Nat
  | .zero => []
  | .succ l => params l
  | .max a b | .imax a b => params a ++ params b
  | .param n => [n]

/-- Every parameter of `l` is one of `ps`. -/
def paramsIn (ps : List Nat) (l : Level) : Bool := (params l).all (fun p => ps.contains p)

end Level

namespace Expr

/-- One more than the largest loose bound variable index (`0` iff locally closed). -/
def bvarRange : Expr → Nat
  | .bvar i => i + 1
  | .fvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => max (bvarRange f) (bvarRange a)
  | .lam ty b | .forallE ty b => max (bvarRange ty) (bvarRange b - 1)
  | .letE ty v b => max (max (bvarRange ty) (bvarRange v)) (bvarRange b - 1)
  | .proj _ _ e => bvarRange e

def hasFVar : Expr → Bool
  | .fvar _ => true
  | .bvar _ | .sort _ | .const _ _ | .lit _ => false
  | .app f a | .lam f a | .forallE f a => hasFVar f || hasFVar a
  | .letE ty v b => hasFVar ty || hasFVar v || hasFVar b
  | .proj _ _ e => hasFVar e

/-- Does free variable `x` occur? -/
def hasFVarId (x : Nat) : Expr → Bool
  | .fvar y => y == x
  | .bvar _ | .sort _ | .const _ _ | .lit _ => false
  | .app f a | .lam f a | .forallE f a => hasFVarId x f || hasFVarId x a
  | .letE ty v b => hasFVarId x ty || hasFVarId x v || hasFVarId x b
  | .proj _ _ e => hasFVarId x e

/-- Constant names occurring in an expression. -/
def consts : Expr → List Nat
  | .const c _ => [c]
  | .bvar _ | .fvar _ | .sort _ | .lit _ => []
  | .app f a | .lam f a | .forallE f a => consts f ++ consts a
  | .letE ty v b => consts ty ++ consts v ++ consts b
  | .proj s _ e => s :: consts e

/-- Universe levels occurring in an expression. -/
def levels : Expr → List Level
  | .sort u => [u]
  | .const _ us => us
  | .bvar _ | .fvar _ | .lit _ => []
  | .app f a | .lam f a | .forallE f a => levels f ++ levels a
  | .letE ty v b => levels ty ++ levels v ++ levels b
  | .proj _ _ e => levels e

/-- Add `d` to every loose bound variable with index `≥ c`. -/
def liftLoose (c d : Nat) : Expr → Expr
  | .bvar i => if i < c then .bvar i else .bvar (i + d)
  | .fvar x => .fvar x
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (liftLoose c d f) (liftLoose c d a)
  | .lam ty b => .lam (liftLoose c d ty) (liftLoose (c + 1) d b)
  | .forallE ty b => .forallE (liftLoose c d ty) (liftLoose (c + 1) d b)
  | .letE ty v b => .letE (liftLoose c d ty) (liftLoose c d v) (liftLoose (c + 1) d b)
  | .proj s i e => .proj s i (liftLoose c d e)

/-- Instantiate loose bound variable `c` with `v` (lifted over the `c` binders crossed) and
lower the loose bound variables above it. -/
def instAt (c : Nat) (v : Expr) : Expr → Expr
  | .bvar i => if i < c then .bvar i else if i = c then liftLoose 0 c v else .bvar (i - 1)
  | .fvar x => .fvar x
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (instAt c v f) (instAt c v a)
  | .lam ty b => .lam (instAt c v ty) (instAt (c + 1) v b)
  | .forallE ty b => .forallE (instAt c v ty) (instAt (c + 1) v b)
  | .letE ty v' b => .letE (instAt c v ty) (instAt c v v') (instAt (c + 1) v b)
  | .proj s i e => .proj s i (instAt c v e)

/-- Instantiate the outermost loose bound variable. -/
abbrev inst1 (body v : Expr) : Expr := instAt 0 v body

/-- Replace free variable `x` by bound variable `c` (under `c` binders). -/
def abstractAt (x c : Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar y => if y = x then .bvar c else .fvar y
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (abstractAt x c f) (abstractAt x c a)
  | .lam ty b => .lam (abstractAt x c ty) (abstractAt x (c + 1) b)
  | .forallE ty b => .forallE (abstractAt x c ty) (abstractAt x (c + 1) b)
  | .letE ty v b => .letE (abstractAt x c ty) (abstractAt x c v) (abstractAt x (c + 1) b)
  | .proj s i e => .proj s i (abstractAt x c e)

/-- Substitute universe parameters. -/
def instLevels (ps : List Nat) (us : List Level) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .sort u => .sort (u.instParams ps us)
  | .const n vs => .const n (vs.map (Level.instParams ps us))
  | .lit l => .lit l
  | .app f a => .app (instLevels ps us f) (instLevels ps us a)
  | .lam ty b => .lam (instLevels ps us ty) (instLevels ps us b)
  | .forallE ty b => .forallE (instLevels ps us ty) (instLevels ps us b)
  | .letE ty v b => .letE (instLevels ps us ty) (instLevels ps us v) (instLevels ps us b)
  | .proj s i e => .proj s i (instLevels ps us e)

/-- `f a₁ … aₙ`. -/
def mkApps (f : Expr) : List Expr → Expr
  | [] => f
  | a :: as => mkApps (.app f a) as

/-- Head and arguments of an application spine. -/
def getAppFnArgs : Expr → Expr × List Expr
  | .app f a => let (h, as) := getAppFnArgs f; (h, as ++ [a])
  | e => (e, [])

/-- Number of leading `forallE` binders. -/
def piArity : Expr → Nat
  | .forallE _ b => piArity b + 1
  | _ => 0

/-- `Π (x : ty), body` with `x` abstracted. -/
def mkPi (x : Nat) (ty body : Expr) : Expr := .forallE ty (abstractAt x 0 body)

/-- `fun (x : ty) => body` with `x` abstracted. -/
def mkLam (x : Nat) (ty body : Expr) : Expr := .lam ty (abstractAt x 0 body)

/-- Close `body` over the telescope `xs` (outermost first) with `Π`. -/
def mkPis : List (Nat × Expr) → Expr → Expr
  | [], body => body
  | (x, ty) :: xs, body => mkPi x ty (mkPis xs body)

/-- Close `body` over the telescope `xs` (outermost first) with `fun`. -/
def mkLams : List (Nat × Expr) → Expr → Expr
  | [], body => body
  | (x, ty) :: xs, body => mkLam x ty (mkLams xs body)

/-- Open `n` leading `Π` binders with free variables `start, start + 1, …`; returns the
telescope (outermost first) and the remaining body. -/
def openPis : Nat → Nat → Expr → Option (List (Nat × Expr) × Expr)
  | 0, _, e => some ([], e)
  | n + 1, start, .forallE ty b => do
      let (tel, body) ← openPis n (start + 1) (inst1 b (.fvar start))
      pure ((start, ty) :: tel, body)
  | _ + 1, _, _ => none

/-! ### `bvarRange` makes substitution at any cutoff the identity -/

theorem liftLoose_of_range_le : ∀ (e : Expr) (c d : Nat), e.bvarRange ≤ c → liftLoose c d e = e
  | .bvar i, c, d, h => by simp [bvarRange] at h; simp [liftLoose]; omega
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, d, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [liftLoose, liftLoose_of_range_le f c d h.1, liftLoose_of_range_le a c d h.2]
  | .lam ty b, c, d, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [liftLoose, liftLoose_of_range_le ty c d h.1, liftLoose_of_range_le b (c + 1) d (by omega)]
  | .forallE ty b, c, d, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [liftLoose, liftLoose_of_range_le ty c d h.1, liftLoose_of_range_le b (c + 1) d (by omega)]
  | .letE ty v b, c, d, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [liftLoose, liftLoose_of_range_le ty c d h.1.1, liftLoose_of_range_le v c d h.1.2,
        liftLoose_of_range_le b (c + 1) d (by omega)]
  | .proj s i e, c, d, h => by
      simp only [bvarRange] at h
      simp [liftLoose, liftLoose_of_range_le e c d h]

theorem instAt_of_range_le : ∀ (e : Expr) (c : Nat) (v : Expr), e.bvarRange ≤ c → instAt c v e = e
  | .bvar i, c, v, h => by
      simp [bvarRange] at h; simp [instAt]; omega
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, v, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [instAt, instAt_of_range_le f c v h.1, instAt_of_range_le a c v h.2]
  | .lam ty b, c, v, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [instAt, instAt_of_range_le ty c v h.1, instAt_of_range_le b (c + 1) v (by omega)]
  | .forallE ty b, c, v, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [instAt, instAt_of_range_le ty c v h.1, instAt_of_range_le b (c + 1) v (by omega)]
  | .letE ty v' b, c, v, h => by
      simp only [bvarRange, Nat.max_le] at h
      simp [instAt, instAt_of_range_le ty c v h.1.1, instAt_of_range_le v' c v h.1.2,
        instAt_of_range_le b (c + 1) v (by omega)]
  | .proj s i e, c, v, h => by
      simp only [bvarRange] at h
      simp [instAt, instAt_of_range_le e c v h]

/-- Abstracting a variable that does not occur is the identity. -/
theorem abstractAt_of_not_hasFVarId : ∀ (e : Expr) (x c : Nat), e.hasFVarId x = false →
    abstractAt x c e = e
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .fvar y, x, c, h => by
      simp [hasFVarId] at h; simp [abstractAt]; omega
  | .app f a, x, c, h => by
      simp only [hasFVarId, Bool.or_eq_false_iff] at h
      simp [abstractAt, abstractAt_of_not_hasFVarId f x c h.1, abstractAt_of_not_hasFVarId a x c h.2]
  | .lam ty b, x, c, h => by
      simp only [hasFVarId, Bool.or_eq_false_iff] at h
      simp [abstractAt, abstractAt_of_not_hasFVarId ty x c h.1, abstractAt_of_not_hasFVarId b x (c+1) h.2]
  | .forallE ty b, x, c, h => by
      simp only [hasFVarId, Bool.or_eq_false_iff] at h
      simp [abstractAt, abstractAt_of_not_hasFVarId ty x c h.1, abstractAt_of_not_hasFVarId b x (c+1) h.2]
  | .letE ty v b, x, c, h => by
      simp only [hasFVarId, Bool.or_eq_false_iff] at h
      simp [abstractAt, abstractAt_of_not_hasFVarId ty x c h.1.1, abstractAt_of_not_hasFVarId v x c h.1.2,
        abstractAt_of_not_hasFVarId b x (c+1) h.2]
  | .proj s i e, x, c, h => by
      simp only [hasFVarId] at h
      simp [abstractAt, abstractAt_of_not_hasFVarId e x c h]

end Expr

/-! ## The `2 × UInt64` arena row

```text
w0 = tag (bits 0..7) | hasFVar (bit 8) | bvarRange (bits 16..31) | a (bits 32..63)
w1 = b (bits 0..31)  | c (bits 32..63)
```

Handles `a`, `b`, `c` are full 32-bit fields: there is no 16-bit handle field to wrap around. -/

structure Row where
  w0 : UInt64
  w1 : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace Row

def pack (tag fv range a b c : Nat) : Row :=
  ⟨UInt64.ofNat (tag + 256 * fv + 65536 * range + 4294967296 * a),
   UInt64.ofNat (b + 4294967296 * c)⟩

def tag (r : Row) : Nat := r.w0.toNat % 256
def fv (r : Row) : Nat := r.w0.toNat / 256 % 2
def range (r : Row) : Nat := r.w0.toNat / 65536 % 65536
def a (r : Row) : Nat := r.w0.toNat / 4294967296
def b (r : Row) : Nat := r.w1.toNat % 4294967296
def c (r : Row) : Nat := r.w1.toNat / 4294967296
/-- Bits 9..15 of `w0`; must be zero. -/
def pad (r : Row) : Nat := r.w0.toNat / 512 % 128

theorem unpack_pack (tag fv range a b c : Nat) (ht : tag < 256) (hf : fv < 2)
    (hr : range < 65536) (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296) :
    (pack tag fv range a b c).tag = tag ∧ (pack tag fv range a b c).fv = fv ∧
    (pack tag fv range a b c).range = range ∧ (pack tag fv range a b c).a = a ∧
    (pack tag fv range a b c).b = b ∧ (pack tag fv range a b c).c = c ∧
    (pack tag fv range a b c).pad = 0 := by
  simp only [pack, Row.tag, Row.fv, Row.range, Row.a, Row.b, Row.c, Row.pad, UInt64.toNat_ofNat']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A row is determined by its fields (when the padding bits are zero). -/
theorem eq_pack (r : Row) (hp : r.pad = 0) : r = pack r.tag r.fv r.range r.a r.b r.c := by
  have h0 := r.w0.toNat_lt
  have h1 := r.w1.toNat_lt
  simp only [pack, Row.tag, Row.fv, Row.range, Row.a, Row.b, Row.c, Row.pad] at hp ⊢
  cases r with
  | mk w0 w1 =>
    simp only at h0 h1 hp ⊢
    congr 1
    · apply UInt64.toNat.inj; rw [UInt64.toNat_ofNat']; omega
    · apply UInt64.toNat.inj; rw [UInt64.toNat_ofNat']; omega

end Row

/-! ## Level arena

Level rows use `tag ∈ {0 zero, 1 succ a, 2 max a b, 3 imax a b, 4 param a, 5 nil, 6 cons a b}`;
`nil`/`cons` build the universe-argument lists of `const` nodes. -/

inductive LEntry where
  | lvl (l : Level)
  | lst (ls : List Level)
  deriving DecidableEq, Repr, Inhabited

def LEntry.getLvl? : LEntry → Option Level
  | .lvl l => some l
  | _ => none

def LEntry.getLst? : LEntry → Option (List Level)
  | .lst l => some l
  | _ => none

/-- Decode one level row given the entries already decoded (children must be strictly earlier). -/
def decodeLevelRow (done : List LEntry) (r : Row) : Option LEntry :=
  if r.fv ≠ 0 ∨ r.range ≠ 0 ∨ r.pad ≠ 0 then none else
  match r.tag with
  | 0 => if r.a = 0 ∧ r.b = 0 ∧ r.c = 0 then some (.lvl .zero) else none
  | 1 => do
      guard (r.b = 0 ∧ r.c = 0)
      let l ← (← done[r.a]?).getLvl?
      pure (.lvl (.succ l))
  | 2 => do
      guard (r.c = 0)
      let x ← (← done[r.a]?).getLvl?
      let y ← (← done[r.b]?).getLvl?
      pure (.lvl (.max x y))
  | 3 => do
      guard (r.c = 0)
      let x ← (← done[r.a]?).getLvl?
      let y ← (← done[r.b]?).getLvl?
      pure (.lvl (.imax x y))
  | 4 => if r.b = 0 ∧ r.c = 0 then some (.lvl (.param r.a)) else none
  | 5 => if r.a = 0 ∧ r.b = 0 ∧ r.c = 0 then some (.lst []) else none
  | 6 => do
      guard (r.c = 0)
      let x ← (← done[r.a]?).getLvl?
      let xs ← (← done[r.b]?).getLst?
      pure (.lst (x :: xs))
  | _ => none

def decodeLevelsFrom (done : List LEntry) : List Row → Option (List LEntry)
  | [] => some done
  | r :: rs => do
      let e ← decodeLevelRow done r
      decodeLevelsFrom (done ++ [e]) rs

def decodeLevels (rows : List Row) : Option (List LEntry) := decodeLevelsFrom [] rows

/-! ## Expression arena

Expression rows use `tag ∈ {0 bvar, 1 fvar, 2 sort, 3 const, 4 app, 5 lam, 6 forallE, 7 letE,
8 lit, 9 proj}`. Child handles index already-decoded rows; `sort`/`const` index the level arena;
a `lit` stores its value as `a + 2³² b`. Each decoded entry keeps its stored summaries. -/

structure ADecoded where
  e : Expr
  range : Nat
  fv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The local `O(1)` summary rule for `bvarRange` at a binder: `max ty (body - 1)`. -/
def binderRange (ty body : Nat) : Nat := max ty (body - 1)

/-- The node a row denotes, with summaries computed by the local rules from the children's
stored summaries (`none` on a malformed row or a forward reference). -/
def shape (lv : List LEntry) (done : List ADecoded) (r : Row) : Option ADecoded :=
  match r.tag with
  | 0 => if r.b = 0 ∧ r.c = 0 then some ⟨.bvar r.a, r.a + 1, false⟩ else none
  | 1 => if r.b = 0 ∧ r.c = 0 then some ⟨.fvar r.a, 0, true⟩ else none
  | 2 =>
    if r.b = 0 ∧ r.c = 0 then
      match lv[r.a]? with
      | some (.lvl u) => some ⟨.sort u, 0, false⟩
      | _ => none
    else none
  | 3 =>
    if r.c = 0 then
      match lv[r.b]? with
      | some (.lst us) => some ⟨.const r.a us, 0, false⟩
      | _ => none
    else none
  | 4 =>
    if r.c = 0 then
      match done[r.a]?, done[r.b]? with
      | some f, some x => some ⟨.app f.e x.e, max f.range x.range, f.fv || x.fv⟩
      | _, _ => none
    else none
  | 5 =>
    if r.c = 0 then
      match done[r.a]?, done[r.b]? with
      | some t, some b => some ⟨.lam t.e b.e, binderRange t.range b.range, t.fv || b.fv⟩
      | _, _ => none
    else none
  | 6 =>
    if r.c = 0 then
      match done[r.a]?, done[r.b]? with
      | some t, some b => some ⟨.forallE t.e b.e, binderRange t.range b.range, t.fv || b.fv⟩
      | _, _ => none
    else none
  | 7 =>
    match done[r.a]?, done[r.b]?, done[r.c]? with
    | some t, some v, some b =>
      some ⟨.letE t.e v.e b.e, binderRange (max t.range v.range) b.range, t.fv || v.fv || b.fv⟩
    | _, _, _ => none
  | 8 => if r.c = 0 then some ⟨.lit (.natVal (r.a + 4294967296 * r.b)), 0, false⟩ else none
  | 9 =>
    match done[r.c]? with
    | some x => some ⟨.proj r.a r.b x.e, x.range, x.fv⟩
    | none => none
  | _ => none

/-- Decode one row: its shape, with the stored summaries equal to the recomputed ones and the
range below `2¹⁶` (a range that does not fit is refused, never truncated). -/
def decodeExprRow (lv : List LEntry) (done : List ADecoded) (r : Row) : Option ADecoded :=
  if r.pad = 0 then
    match shape lv done r with
    | some d => if d.range < 65536 ∧ r.range = d.range ∧ (r.fv == 1) = d.fv then some d else none
    | none => none
  else none

def decodeExprsFrom (lv : List LEntry) (done : List ADecoded) : List Row → Option (List ADecoded)
  | [] => some done
  | r :: rs =>
    match decodeExprRow lv done r with
    | some d => decodeExprsFrom lv (done ++ [d]) rs
    | none => none

def decodeArena (lv : List LEntry) (rows : List Row) : Option (List ADecoded) :=
  decodeExprsFrom lv [] rows

/-- Summaries of a decoded entry are the recursive ones. -/
def ADecoded.Faithful (d : ADecoded) : Prop :=
  d.range = d.e.bvarRange ∧ d.fv = d.e.hasFVar

theorem shape_faithful (lv : List LEntry) (done : List ADecoded) (r : Row) (d : ADecoded)
    (hdone : ∀ x ∈ done, x.Faithful) (h : shape lv done r = some d) : d.Faithful := by
  have hget : ∀ {i : Nat} {x : ADecoded}, done[i]? = some x →
      x.range = x.e.bvarRange ∧ x.fv = x.e.hasFVar := fun hx =>
    hdone _ (List.mem_of_getElem? hx)
  unfold shape at h
  split at h <;> (repeat' split at h) <;> (try contradiction)
  all_goals (injection h with h; subst h)
  all_goals (simp only [ADecoded.Faithful, Expr.bvarRange, Expr.hasFVar, binderRange])
  all_goals (try exact ⟨rfl, rfl⟩)
  all_goals
    (repeat (first
      | (rename_i hx; (have hx' := hget hx); revert hx'; clear hx)))
  all_goals (intros; simp_all)

theorem decodeExprRow_faithful (lv : List LEntry) (done : List ADecoded) (r : Row) (d : ADecoded)
    (hdone : ∀ x ∈ done, x.Faithful) (h : decodeExprRow lv done r = some d) : d.Faithful := by
  unfold decodeExprRow at h
  split at h
  · split at h
    · rename_i d' hs
      split at h
      · cases h; exact shape_faithful lv done r _ hdone hs
      · contradiction
    · contradiction
  · contradiction

theorem decodeExprsFrom_faithful (lv : List LEntry) : ∀ (done : List ADecoded) (rows : List Row)
    (out : List ADecoded), (∀ x ∈ done, x.Faithful) → decodeExprsFrom lv done rows = some out →
    ∀ x ∈ out, x.Faithful
  | done, [], out, hd, h => by cases h; exact hd
  | done, r :: rs, out, hd, h => by
    unfold decodeExprsFrom at h
    split at h
    · rename_i d hr
      refine decodeExprsFrom_faithful lv (done ++ [d]) rs out ?_ h
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hd x hx
      · simp at hx; subst hx; exact decodeExprRow_faithful lv done r _ hd hr
    · contradiction

/-- **Arena summaries are sound.** Every entry of an accepted arena stores its true
`bvarRange` (so `range ≤ k` licenses the substitution bypass at cutoff `k`) and `hasFVar`. -/
theorem decodeArena_range (lv : List LEntry) (rows : List Row) (out : List ADecoded)
    (h : decodeArena lv rows = some out) : ∀ x ∈ out, x.range = x.e.bvarRange ∧ x.fv = x.e.hasFVar :=
  decodeExprsFrom_faithful lv [] rows out (by simp) h

/-! ## Arena structure lemmas -/

theorem decodeExprsFrom_prefix (lv : List LEntry) : ∀ (done : List ADecoded) (rows : List Row)
    (out : List ADecoded), decodeExprsFrom lv done rows = some out →
    out.length = done.length + rows.length ∧ ∃ rest, out = done ++ rest
  | done, [], out, h => by cases h; exact ⟨by simp, [], by simp⟩
  | done, r :: rs, out, h => by
    unfold decodeExprsFrom at h
    split at h
    · rename_i d _
      obtain ⟨hl, rest, hr⟩ := decodeExprsFrom_prefix lv (done ++ [d]) rs out h
      exact ⟨by simp at hl; simp; omega, [d] ++ rest, by simp [hr]⟩
    · contradiction

/-- Every entry of an accepted arena is the `shape` of its row over the entries before it. -/
theorem decodeArena_shape (lv : List LEntry) (rows : List Row) (out : List ADecoded)
    (h : decodeArena lv rows = some out) :
    out.length = rows.length ∧ ∀ (i : Nat) (r : Row) (d : ADecoded), rows[i]? = some r →
      out[i]? = some d → shape lv (out.take i) r = some d := by
  suffices H : ∀ (done : List ADecoded) (rows : List Row) (out : List ADecoded),
      decodeExprsFrom lv done rows = some out →
      ∀ (i : Nat) (r : Row) (d : ADecoded), rows[i]? = some r → out[done.length + i]? = some d →
        shape lv (out.take (done.length + i)) r = some d by
    refine ⟨by simpa using (decodeExprsFrom_prefix lv [] rows out h).1, fun i r d hr hd => ?_⟩
    simpa using H [] rows out h i r d hr (by simpa using hd)
  intro done rows
  induction rows generalizing done with
  | nil => intro out _ i r d hr; simp at hr
  | cons r0 rs ih =>
    intro out h i r d hr hd
    unfold decodeExprsFrom at h
    split at h
    · rename_i d0 h0
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr; subst hr
        obtain ⟨_, rest, hrest⟩ := decodeExprsFrom_prefix lv _ rs out h
        subst hrest
        simp only [Nat.add_zero, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hd
        subst hd
        rw [Nat.add_zero, List.append_assoc, List.take_left']
        · unfold decodeExprRow at h0
          split at h0
          · split at h0
            · rename_i d' hs
              split at h0
              · cases h0; exact hs
              · contradiction
            · contradiction
          · contradiction
        · rfl
      | succ i =>
        simp only [List.getElem?_cons_succ] at hr
        have := ih (done ++ [d0]) out h i r d hr (by simpa [Nat.add_assoc, Nat.add_comm 1] using hd)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · contradiction

theorem getElem?_take_some {α : Type} {l : List α} {n i : Nat} {x : α}
    (h : (l.take n)[i]? = some x) : l[i]? = some x := by
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · contradiction

theorem shape_bvar {lv out r d} (h : shape lv out r = some d) (ht : r.tag = 0) :
    d.e = .bvar r.a := by
  unfold shape at h; rw [ht] at h; simp only at h
  split at h
  · cases h; rfl
  · contradiction

theorem shape_app {lv out r d} (h : shape lv out r = some d) (ht : r.tag = 4) :
    ∃ f x, out[r.a]? = some f ∧ out[r.b]? = some x ∧ d.e = .app f.e x.e := by
  unfold shape at h; rw [ht] at h; simp only at h
  split at h
  · split at h
    · rename_i f x hf hx; cases h; exact ⟨f, x, hf, hx, rfl⟩
    · contradiction
  · contradiction

theorem shape_binder {lv out r d} (h : shape lv out r = some d) (ht : r.tag = 5 ∨ r.tag = 6) :
    ∃ t b, out[r.a]? = some t ∧ out[r.b]? = some b ∧
      d.e = (if r.tag = 5 then Expr.lam t.e b.e else Expr.forallE t.e b.e) := by
  unfold shape at h
  rcases ht with ht | ht <;> rw [ht] at h <;> simp only at h
  all_goals
    split at h
    · split at h
      · rename_i t b ht' hb; cases h; exact ⟨t, b, ht', hb, by simp [ht]⟩
      · contradiction
    · contradiction

theorem shape_letE {lv out r d} (h : shape lv out r = some d) (ht : r.tag = 7) :
    ∃ t v b, out[r.a]? = some t ∧ out[r.b]? = some v ∧ out[r.c]? = some b ∧
      d.e = .letE t.e v.e b.e := by
  unfold shape at h; rw [ht] at h; simp only at h
  split at h
  · rename_i t v b h1 h2 h3; cases h; exact ⟨t, v, b, h1, h2, h3, rfl⟩
  · contradiction

theorem shape_proj {lv out r d} (h : shape lv out r = some d) (ht : r.tag = 9) :
    ∃ x, out[r.c]? = some x ∧ d.e = .proj r.a r.b x.e := by
  unfold shape at h; rw [ht] at h; simp only at h
  split at h
  · rename_i x hx; cases h; exact ⟨x, hx, rfl⟩
  · contradiction

/-- Rows with tags other than `bvar`, `app`, `lam`, `forallE`, `letE`, `proj` are closed. -/
theorem shape_closed {lv out r d} (h : shape lv out r = some d) (hd : d.Faithful)
    (ht : r.tag ≠ 0 ∧ r.tag ≠ 4 ∧ r.tag ≠ 5 ∧ r.tag ≠ 6 ∧ r.tag ≠ 7 ∧ r.tag ≠ 9) :
    d.range = 0 := by
  unfold shape at h
  split at h <;> (try omega) <;> (repeat' split at h) <;> (try contradiction) <;> cases h <;> rfl

/-! ## The substitution witness tables

A lift row `(src, cutoff, delta, dst)` asserts `dst = liftLoose cutoff delta src`; a substitution
row `(src, cutoff, arg, dst)` asserts `dst = instAt cutoff arg src` (handles into one accepted
arena). Each row is checked locally: either the `bvarRange` bypass (`range src ≤ cutoff`, then
`dst = src`), or one rule step whose premises are rows earlier in the same table. -/

structure LiftRow where
  src : Nat
  cutoff : Nat
  delta : Nat
  dst : Nat
  deriving DecidableEq, Repr, Inhabited

structure SubstRow where
  src : Nat
  cutoff : Nat
  arg : Nat
  dst : Nat
  deriving DecidableEq, Repr, Inhabited

def liftRowOk (rows : List Row) (out : List ADecoded) (prior : List LiftRow) (w : LiftRow) : Bool :=
  match out[w.src]?, rows[w.src]?, rows[w.dst]? with
  | some ds, some rs, some rd =>
    if ds.range ≤ w.cutoff then w.dst == w.src
    else
      match rs.tag with
      | 0 => rd.tag == 0 && rd.a == rs.a + w.delta
      | 4 => rd.tag == 4 && prior.contains ⟨rs.a, w.cutoff, w.delta, rd.a⟩ &&
          prior.contains ⟨rs.b, w.cutoff, w.delta, rd.b⟩
      | 5 | 6 => rd.tag == rs.tag && prior.contains ⟨rs.a, w.cutoff, w.delta, rd.a⟩ &&
          prior.contains ⟨rs.b, w.cutoff + 1, w.delta, rd.b⟩
      | 7 => rd.tag == 7 && prior.contains ⟨rs.a, w.cutoff, w.delta, rd.a⟩ &&
          prior.contains ⟨rs.b, w.cutoff, w.delta, rd.b⟩ &&
          prior.contains ⟨rs.c, w.cutoff + 1, w.delta, rd.c⟩
      | 9 => rd.tag == 9 && rd.a == rs.a && rd.b == rs.b &&
          prior.contains ⟨rs.c, w.cutoff, w.delta, rd.c⟩
      | _ => false
  | _, _, _ => false

def substRowOk (rows : List Row) (out : List ADecoded) (lifts : List LiftRow) (prior : List SubstRow)
    (w : SubstRow) : Bool :=
  match out[w.src]?, out[w.arg]?, rows[w.src]?, rows[w.dst]? with
  | some ds, some _, some rs, some rd =>
    if ds.range ≤ w.cutoff then w.dst == w.src
    else
      match rs.tag with
      | 0 =>
        if rs.a = w.cutoff then lifts.contains ⟨w.arg, 0, w.cutoff, w.dst⟩
        else rd.tag == 0 && rd.a + 1 == rs.a
      | 4 => rd.tag == 4 && prior.contains ⟨rs.a, w.cutoff, w.arg, rd.a⟩ &&
          prior.contains ⟨rs.b, w.cutoff, w.arg, rd.b⟩
      | 5 | 6 => rd.tag == rs.tag && prior.contains ⟨rs.a, w.cutoff, w.arg, rd.a⟩ &&
          prior.contains ⟨rs.b, w.cutoff + 1, w.arg, rd.b⟩
      | 7 => rd.tag == 7 && prior.contains ⟨rs.a, w.cutoff, w.arg, rd.a⟩ &&
          prior.contains ⟨rs.b, w.cutoff, w.arg, rd.b⟩ &&
          prior.contains ⟨rs.c, w.cutoff + 1, w.arg, rd.c⟩
      | 9 => rd.tag == 9 && rd.a == rs.a && rd.b == rs.b &&
          prior.contains ⟨rs.c, w.cutoff, w.arg, rd.c⟩
      | _ => false
  | _, _, _, _ => false

def checkLiftTable (rows : List Row) (out : List ADecoded) : List LiftRow → List LiftRow → Bool
  | _, [] => true
  | prior, w :: ws => liftRowOk rows out prior w && checkLiftTable rows out (prior ++ [w]) ws

def checkSubstTable (rows : List Row) (out : List ADecoded) (lifts : List LiftRow) :
    List SubstRow → List SubstRow → Bool
  | _, [] => true
  | prior, w :: ws => substRowOk rows out lifts prior w && checkSubstTable rows out lifts (prior ++ [w]) ws

def LiftRow.Denotes (out : List ADecoded) (w : LiftRow) : Prop :=
  ∃ ds dd, out[w.src]? = some ds ∧ out[w.dst]? = some dd ∧ dd.e = Expr.liftLoose w.cutoff w.delta ds.e

def SubstRow.Denotes (out : List ADecoded) (w : SubstRow) : Prop :=
  ∃ ds dv dd, out[w.src]? = some ds ∧ out[w.arg]? = some dv ∧ out[w.dst]? = some dd ∧
    dd.e = Expr.instAt w.cutoff dv.e ds.e

section Tables

variable {lv : List LEntry} {rows : List Row} {out : List ADecoded}

/-- A decoded row: its entry, its node structure over earlier entries, faithful summaries. -/
private theorem getOut (hdec : decodeArena lv rows = some out) {i : Nat} {r : Row}
    (hr : rows[i]? = some r) :
    ∃ d n, out[i]? = some d ∧ shape lv (out.take n) r = some d ∧ d.Faithful := by
  obtain ⟨hl, hs⟩ := decodeArena_shape lv rows out hdec
  have hi : i < out.length := hl ▸ (List.getElem?_eq_some_iff.1 hr).1
  refine ⟨out[i], i, by simp [hi], hs i r _ hr (by simp [hi]), ?_⟩
  exact decodeArena_range lv rows out hdec _ (List.getElem_mem hi)

private theorem contains_mem {α : Type} [DecidableEq α] {l : List α} {x : α}
    (h : l.contains x = true) : x ∈ l := by simpa using h

private theorem some_inj {α : Type} {o : Option α} {a b : α} (h1 : o = some a) (h2 : o = some b) :
    a = b := by rw [h1] at h2; cases h2; rfl

/-- The step shared by lift and substitution rows at a node with children: the destination row is
the same constructor over the rows the premises name. -/
theorem liftRowOk_sound (hdec : decodeArena lv rows = some out) (prior : List LiftRow) (w : LiftRow)
    (hprior : ∀ p ∈ prior, p.Denotes out) (h : liftRowOk rows out prior w = true) : w.Denotes out := by
  unfold liftRowOk at h
  split at h
  · rename_i ds rs rd hds hrs hrd
    obtain ⟨ds', n, hds', hss, hfs⟩ := getOut hdec hrs
    cases some_inj hds' hds
    obtain ⟨dd, m, hdd, hsd, _⟩ := getOut hdec hrd
    split at h
    · rename_i hle
      have hw := beq_iff_eq.1 h
      exact ⟨ds, ds, hds, by rw [hw]; exact hds, (Expr.liftLoose_of_range_le _ _ _ (hfs.1 ▸ hle)).symm⟩
    · rename_i hgt
      refine ⟨ds, dd, hds, hdd, ?_⟩
      split at h <;> rename_i htag <;> (try simp only [Bool.and_eq_true, beq_iff_eq] at h)
      · have e1 := shape_bvar hss htag
        have e2 := shape_bvar hsd h.1
        have : ds.range = rs.a + 1 := by rw [hfs.1, e1]; rfl
        rw [e1, e2, h.2]; simp only [Expr.liftLoose, show ¬ rs.a < w.cutoff by omega, ↓reduceIte]
      · obtain ⟨f, x, hf, hx, e1⟩ := shape_app hss htag
        obtain ⟨f', x', hf', hx', e2⟩ := shape_app hsd h.1.1
        obtain ⟨a1, b1, ha1, hb1, he1⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a2, b2, ha2, hb2, he2⟩ := hprior _ (contains_mem h.2)
        cases some_inj ha1 (getElem?_take_some hf); cases some_inj hb1 (getElem?_take_some hf')
        cases some_inj ha2 (getElem?_take_some hx); cases some_inj hb2 (getElem?_take_some hx')
        rw [e1, e2, he1, he2]; rfl
      · have hb : rs.tag = 5 ∨ rs.tag = 6 := .inl htag
        obtain ⟨t, b, ht, hb', e1⟩ := shape_binder hss hb
        obtain ⟨t', b'', ht', hb'', e2⟩ := shape_binder hsd (h.1.1 ▸ hb)
        obtain ⟨a1, c1, ha1, hc1, he1⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a2, c2, ha2, hc2, he2⟩ := hprior _ (contains_mem h.2)
        cases some_inj ha1 (getElem?_take_some ht); cases some_inj hc1 (getElem?_take_some ht')
        cases some_inj ha2 (getElem?_take_some hb'); cases some_inj hc2 (getElem?_take_some hb'')
        rw [e1, e2, h.1.1]
        rcases hb with h5 | h6
        · simp [h5, he1, he2, Expr.liftLoose]
        · simp [h6, he1, he2, Expr.liftLoose]
      · have hb : rs.tag = 5 ∨ rs.tag = 6 := .inr htag
        obtain ⟨t, b, ht, hb', e1⟩ := shape_binder hss hb
        obtain ⟨t', b'', ht', hb'', e2⟩ := shape_binder hsd (h.1.1 ▸ hb)
        obtain ⟨a1, c1, ha1, hc1, he1⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a2, c2, ha2, hc2, he2⟩ := hprior _ (contains_mem h.2)
        cases some_inj ha1 (getElem?_take_some ht); cases some_inj hc1 (getElem?_take_some ht')
        cases some_inj ha2 (getElem?_take_some hb'); cases some_inj hc2 (getElem?_take_some hb'')
        rw [e1, e2, h.1.1]
        rcases hb with h5 | h6
        · simp [h5, he1, he2, Expr.liftLoose]
        · simp [h6, he1, he2, Expr.liftLoose]
      · obtain ⟨t, v, b, ht, hv, hb, e1⟩ := shape_letE hss htag
        obtain ⟨t', v', b', ht', hv', hb', e2⟩ := shape_letE hsd h.1.1.1
        obtain ⟨a1, c1, ha1, hc1, he1⟩ := hprior _ (contains_mem h.1.1.2)
        obtain ⟨a2, c2, ha2, hc2, he2⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a3, c3, ha3, hc3, he3⟩ := hprior _ (contains_mem h.2)
        cases some_inj ha1 (getElem?_take_some ht); cases some_inj hc1 (getElem?_take_some ht')
        cases some_inj ha2 (getElem?_take_some hv); cases some_inj hc2 (getElem?_take_some hv')
        cases some_inj ha3 (getElem?_take_some hb); cases some_inj hc3 (getElem?_take_some hb')
        rw [e1, e2, he1, he2, he3]; rfl
      · obtain ⟨x, hx, e1⟩ := shape_proj hss htag
        obtain ⟨x', hx', e2⟩ := shape_proj hsd h.1.1.1
        obtain ⟨a1, c1, ha1, hc1, he1⟩ := hprior _ (contains_mem h.2)
        cases some_inj ha1 (getElem?_take_some hx); cases some_inj hc1 (getElem?_take_some hx')
        rw [e1, e2, he1, h.1.1.2, h.1.2]; rfl
      · simp at h
  · contradiction

theorem checkLiftTable_sound (hdec : decodeArena lv rows = some out) :
    ∀ (prior ws : List LiftRow), (∀ p ∈ prior, p.Denotes out) →
      checkLiftTable rows out prior ws = true → ∀ w ∈ ws, w.Denotes out
  | _, [], _, _ => by simp
  | prior, w :: ws, hp, h => by
    simp only [checkLiftTable, Bool.and_eq_true] at h
    have hw := liftRowOk_sound hdec prior w hp h.1
    have hrest := checkLiftTable_sound hdec (prior ++ [w]) ws
      (fun p hp' => by
        rcases List.mem_append.1 hp' with hp' | hp'
        · exact hp p hp'
        · simp at hp'; subst hp'; exact hw) h.2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact hrest x hx

theorem substRowOk_sound (hdec : decodeArena lv rows = some out) (lifts : List LiftRow)
    (hlifts : ∀ l ∈ lifts, l.Denotes out) (prior : List SubstRow) (w : SubstRow)
    (hprior : ∀ p ∈ prior, p.Denotes out) (h : substRowOk rows out lifts prior w = true) :
    w.Denotes out := by
  unfold substRowOk at h
  split at h
  · rename_i ds dv rs rd hds hdv hrs hrd
    obtain ⟨ds', n, hds', hss, hfs⟩ := getOut hdec hrs
    cases some_inj hds' hds
    obtain ⟨dd, m, hdd, hsd, _⟩ := getOut hdec hrd
    split at h
    · rename_i hle
      have hw := beq_iff_eq.1 h
      exact ⟨ds, dv, ds, hds, hdv, by rw [hw]; exact hds,
        (Expr.instAt_of_range_le _ _ _ (hfs.1 ▸ hle)).symm⟩
    · rename_i hgt
      refine ⟨ds, dv, dd, hds, hdv, hdd, ?_⟩
      split at h <;> rename_i htag
      · have e1 := shape_bvar hss htag
        have : ds.range = rs.a + 1 := by rw [hfs.1, e1]; rfl
        split at h
        · rename_i hk
          obtain ⟨a1, c1, ha1, hc1, he1⟩ := hlifts _ (contains_mem h)
          cases some_inj ha1 hdv; cases some_inj hc1 hdd
          rw [e1, he1]; simp [Expr.instAt, hk]
        · rename_i hk
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have e2 := shape_bvar hsd h.1
          rw [e1, e2]; simp only [Expr.instAt]
          simp only [show ¬ rs.a < w.cutoff by omega, hk, ↓reduceIte, Expr.bvar.injEq]; omega
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨f, x, hf, hx, e1⟩ := shape_app hss htag
        obtain ⟨f', x', hf', hx', e2⟩ := shape_app hsd h.1.1
        obtain ⟨a1, v1, b1, ha1, hv1, hb1, he1⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a2, v2, b2, ha2, hv2, hb2, he2⟩ := hprior _ (contains_mem h.2)
        cases some_inj hv1 hdv; cases some_inj hv2 hdv
        cases some_inj ha1 (getElem?_take_some hf); cases some_inj hb1 (getElem?_take_some hf')
        cases some_inj ha2 (getElem?_take_some hx); cases some_inj hb2 (getElem?_take_some hx')
        rw [e1, e2, he1, he2]; rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hb : rs.tag = 5 ∨ rs.tag = 6 := .inl htag
        obtain ⟨t, b, ht, hb', e1⟩ := shape_binder hss hb
        obtain ⟨t', b'', ht', hb'', e2⟩ := shape_binder hsd (h.1.1 ▸ hb)
        obtain ⟨a1, v1, c1, ha1, hv1, hc1, he1⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a2, v2, c2, ha2, hv2, hc2, he2⟩ := hprior _ (contains_mem h.2)
        cases some_inj hv1 hdv; cases some_inj hv2 hdv
        cases some_inj ha1 (getElem?_take_some ht); cases some_inj hc1 (getElem?_take_some ht')
        cases some_inj ha2 (getElem?_take_some hb'); cases some_inj hc2 (getElem?_take_some hb'')
        rw [e1, e2, h.1.1]
        rcases hb with h5 | h6
        · simp [h5, he1, he2, Expr.instAt]
        · simp [h6, he1, he2, Expr.instAt]
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hb : rs.tag = 5 ∨ rs.tag = 6 := .inr htag
        obtain ⟨t, b, ht, hb', e1⟩ := shape_binder hss hb
        obtain ⟨t', b'', ht', hb'', e2⟩ := shape_binder hsd (h.1.1 ▸ hb)
        obtain ⟨a1, v1, c1, ha1, hv1, hc1, he1⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a2, v2, c2, ha2, hv2, hc2, he2⟩ := hprior _ (contains_mem h.2)
        cases some_inj hv1 hdv; cases some_inj hv2 hdv
        cases some_inj ha1 (getElem?_take_some ht); cases some_inj hc1 (getElem?_take_some ht')
        cases some_inj ha2 (getElem?_take_some hb'); cases some_inj hc2 (getElem?_take_some hb'')
        rw [e1, e2, h.1.1]
        rcases hb with h5 | h6
        · simp [h5, he1, he2, Expr.instAt]
        · simp [h6, he1, he2, Expr.instAt]
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨t, v, b, ht, hv, hb, e1⟩ := shape_letE hss htag
        obtain ⟨t', v', b', ht', hv', hb', e2⟩ := shape_letE hsd h.1.1.1
        obtain ⟨a1, v1, c1, ha1, hv1, hc1, he1⟩ := hprior _ (contains_mem h.1.1.2)
        obtain ⟨a2, v2, c2, ha2, hv2, hc2, he2⟩ := hprior _ (contains_mem h.1.2)
        obtain ⟨a3, v3, c3, ha3, hv3, hc3, he3⟩ := hprior _ (contains_mem h.2)
        cases some_inj hv1 hdv; cases some_inj hv2 hdv; cases some_inj hv3 hdv
        cases some_inj ha1 (getElem?_take_some ht); cases some_inj hc1 (getElem?_take_some ht')
        cases some_inj ha2 (getElem?_take_some hv); cases some_inj hc2 (getElem?_take_some hv')
        cases some_inj ha3 (getElem?_take_some hb); cases some_inj hc3 (getElem?_take_some hb')
        rw [e1, e2, he1, he2, he3]; rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨x, hx, e1⟩ := shape_proj hss htag
        obtain ⟨x', hx', e2⟩ := shape_proj hsd h.1.1.1
        obtain ⟨a1, v1, c1, ha1, hv1, hc1, he1⟩ := hprior _ (contains_mem h.2)
        cases some_inj hv1 hdv
        cases some_inj ha1 (getElem?_take_some hx); cases some_inj hc1 (getElem?_take_some hx')
        rw [e1, e2, he1, h.1.1.2, h.1.2]; rfl
      · simp at h
  · contradiction

/-- **The substitution table is sound.** Over an accepted arena, with an accepted lift table,
every row of an accepted substitution table denotes `dst = instAt cutoff arg src`. -/
theorem checkSubstTable_sound (hdec : decodeArena lv rows = some out) (lifts : List LiftRow)
    (hl : checkLiftTable rows out [] lifts = true) :
    ∀ (prior ws : List SubstRow), (∀ p ∈ prior, p.Denotes out) →
      checkSubstTable rows out lifts prior ws = true → ∀ w ∈ ws, w.Denotes out
  | _, [], _, _ => by simp
  | prior, w :: ws, hp, h => by
    have hlifts := checkLiftTable_sound hdec [] lifts (by simp) hl
    simp only [checkSubstTable, Bool.and_eq_true] at h
    have hw := substRowOk_sound hdec lifts hlifts prior w hp h.1
    have hrest := checkSubstTable_sound hdec lifts hl (prior ++ [w]) ws
      (fun p hp' => by
        rcases List.mem_append.1 hp' with hp' | hp'
        · exact hp p hp'
        · simp at hp'; subst hp'; exact hw) h.2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact hrest x hx

end Tables


end PanZk.ZkLean

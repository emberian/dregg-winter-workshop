import Std.Data.HashMap.Lemmas
import PanZk.ZkHol.Arena

/-!
# Flat relational memo table for substitution, instantiation and binder checks

The recursive operations of the HOL kernel (`termSubst`, `closeFv`, `fvSubst`, `tmTySubst`,
`tySubst`, the free-variable side condition of `absThm`, and binder typing) are not run by a
stack machine. The witness carries a flat table of memo rows

```text
(kind, src, env, cut, dst, m1, m2, m3)
```

each claiming one fact about one arena node, for instance "`dst` is `src` with `env` substituted
for de Bruijn index `cut`". A row is checked locally (`memoOk`): it reads its `src` row and the
rows `m1 m2 m3` it points to, which must be *earlier* memo rows for the children of `src` with
the right `env` and `cut`. When `rngAt src ≤ cut` a substitution or binder row is accepted in one
step with `dst = src`: `src` has no loose bound variable at or above `cut`.

`memo_sound` proves, by strong induction on the memo index, that every row of a locally checked
table states a true fact about the decoded terms (`Sem`). `wt_row` then shows that the arena's
local typing rules, with each abstraction's binder obligation discharged by a memo row, give a
typing derivation `Wt` for every term row.

| kind | fact (`Sem`)                                                     |
|------|------------------------------------------------------------------|
| 0    | `dst = termSubst cut env src`                                    |
| 1    | `dst = closeFv cut v src`, `v` the free variable row `env`       |
| 2    | `fvFree v src`                                                   |
| 3    | every loose `bvar cut` of `src` has type `env`                   |
| 4    | `dst = tySubst σ src`, `σ` type environment `env`                |
| 5    | `dst = tmTySubst σ src`                                          |
| 6    | `dst = fvSubst θ src`, `θ` term environment `env`                |
| 7    | `env ∈ src` (hypothesis list)                                    |
| 8    | every member of `src` is in `env` or is `cut - 1` (`cut ≠ 0`)    |
| 9    | `v` is free in no member of `src`                                |
| 10   | the image of every member of `src` (mode `cut`) is in `dst`      |
-/

namespace PanZk.ZkHol

open PanZk.OpenTheory
open PanZk.HolMeta

/-- Every loose occurrence of de Bruijn index `k` has type `b`. -/
def bvOkT (k : Nat) (b : HolType) : Term → Prop
  | .mk _ (.bvar i ty) => i = k → ty = b
  | .mk _ (.app f a _) => bvOkT k b f ∧ bvOkT k b a
  | .mk _ (.abs _ body _) => bvOkT (k + 1) b body
  | .mk _ (.const _ _ _) => True
  | .mk _ (.fvar _ _) => True

theorem termSubst_of_rng (a : Term) : (t : Term) → (k : Nat) → rngT t ≤ k → termSubst k a t = t
  | .mk id (.bvar i ty), k, h => by
    simp only [rngT] at h
    have h1 : i ≠ k := by omega
    have h2 : ¬ k < i := by omega
    simp [termSubst, h1, h2]
  | .mk id (.app f x ty), k, h => by
    simp only [rngT] at h
    have hf := termSubst_of_rng a f k (Nat.le_trans (Nat.le_max_left _ _) h)
    have hx := termSubst_of_rng a x k (Nat.le_trans (Nat.le_max_right _ _) h)
    simp [termSubst, hf, hx]
  | .mk id (.abs bty body ty), k, h => by
    simp only [rngT] at h
    have hb := termSubst_of_rng a body (k + 1) (by omega)
    simp [termSubst, hb]
  | .mk id (.const n p ty), k, _ => by simp [termSubst]
  | .mk id (.fvar n ty), k, _ => by simp [termSubst]

theorem bvOk_of_rng (b : HolType) : (t : Term) → (k : Nat) → rngT t ≤ k → bvOkT k b t
  | .mk id (.bvar i ty), k, h => by
    simp only [rngT] at h
    intro hi; omega
  | .mk id (.app f x ty), k, h => by
    simp only [rngT] at h
    exact ⟨bvOk_of_rng b f k (Nat.le_trans (Nat.le_max_left _ _) h),
      bvOk_of_rng b x k (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .mk id (.abs bty body ty), k, h => by
    simp only [rngT] at h
    exact bvOk_of_rng b body (k + 1) (by omega)
  | .mk id (.const n p ty), k, _ => trivial
  | .mk id (.fvar n ty), k, _ => trivial

theorem find?_congr {α : Type} {p q : α → Bool} :
    (l : List α) → (∀ x, x ∈ l → p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.find?_cons]
    rw [h y List.mem_cons_self, find?_congr l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- One memo row. Fields are 32-bit in the wire encoding. -/
structure MRow where
  kind : Nat
  src : Nat
  env : Nat
  cut : Nat
  dst : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  deriving DecidableEq, Repr

/-- The witness: arena, tables, memo table and substitution environments. A type environment
is a list of `(string handle, type row)`, a term environment a list of
`(free variable row, closed term row)`; the first entry for a key wins. -/
structure Witness where
  ar : List Node
  tb : Tables
  memo : List MRow
  tyEnvs : List (List (Nat × Nat))
  fvEnvs : List (List (Nat × Nat))
  deriving Repr

section
variable (W : Witness)

def tyEnvAt (e : Nat) : List (Nat × Nat) := (W.tyEnvs[e]?).getD []

def fvEnvAt (e : Nat) : List (Nat × Nat) := (W.fvEnvs[e]?).getD []

def lookTy (e s : Nat) : Option (Nat × Nat) := (tyEnvAt W e).find? (fun p => p.1 == s)

def lookFv (e n ty : Nat) : Option (Nat × Nat) :=
  (fvEnvAt W e).find? (fun p => viewAt W.ar p.1 == .fvar n ty)

def dstAt (p : Nat) : Nat :=
  match W.memo[p]? with
  | some q => q.dst
  | none => 0

/-- Memo row `p` is older than row `j` and has the given kind and key. -/
def ptrOk (j p kind src env cut : Nat) : Bool :=
  decide (p < j) &&
    match W.memo[p]? with
    | some q => q.kind == kind && q.src == src && q.env == env && q.cut == cut
    | none => false

private def memoWith (view : Nat → View) (rng dst : Nat → Nat)
    (ptr : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (tyLookup : Nat → Nat → Option (Nat × Nat)) (fvLookup : Nat → Nat → Nat → Option (Nat × Nat))
    (j : Nat) (m : MRow) : Bool :=
  let d1 := dst m.m1
  let d2 := dst m.m2
  let d3 := dst m.m3
  match m.kind with
  | 0 =>
    (view m.src).isTm && (view m.env).isTm &&
      if rng m.src ≤ m.cut then m.dst == m.src
      else
        match view m.src with
        | .bvar i ty =>
          if i = m.cut then m.dst == m.env
          else if m.cut < i then view m.dst == .bvar (i - 1) ty
          else m.dst == m.src
        | .app f x ty =>
          ptr j m.m1 0 f m.env m.cut && ptr j m.m2 0 x m.env m.cut &&
            view m.dst == .app d1 d2 ty
        | .abs bty body ty =>
          ptr j m.m1 0 body m.env (m.cut + 1) && view m.dst == .abs bty d1 ty
        | .const _ _ | .fvar _ _ => m.dst == m.src
        | _ => false
  | 1 =>
    match view m.env with
    | .fvar vn vty =>
      match view m.src with
      | .fvar n ty =>
        if n = vn ∧ ty = vty then view m.dst == .bvar m.cut vty else m.dst == m.src
      | .const _ _ | .bvar _ _ => m.dst == m.src
      | .app f x ty =>
        ptr j m.m1 1 f m.env m.cut && ptr j m.m2 1 x m.env m.cut &&
          view m.dst == .app d1 d2 ty
      | .abs bty body ty =>
        ptr j m.m1 1 body m.env (m.cut + 1) && view m.dst == .abs bty d1 ty
      | _ => false
    | _ => false
  | 2 =>
    match view m.env with
    | .fvar vn vty =>
      match view m.src with
      | .fvar n ty => !decide (n = vn ∧ ty = vty)
      | .const _ _ | .bvar _ _ => true
      | .app f x _ => ptr j m.m1 2 f m.env 0 && ptr j m.m2 2 x m.env 0
      | .abs _ body _ => ptr j m.m1 2 body m.env 0
      | _ => false
    | _ => false
  | 3 =>
    (view m.src).isTm &&
      if rng m.src ≤ m.cut then true
      else
        match view m.src with
        | .bvar i ty => !decide (i = m.cut) || ty == m.env
        | .app f x _ => ptr j m.m1 3 f m.env m.cut && ptr j m.m2 3 x m.env m.cut
        | .abs _ body _ => ptr j m.m1 3 body m.env (m.cut + 1)
        | .const _ _ | .fvar _ _ => true
        | _ => false
  | 4 =>
    match view m.src with
    | .tyvar s =>
      match tyLookup m.env s with
      | some p => m.dst == p.2
      | none => m.dst == m.src
    | .tyop0 _ => m.dst == m.src
    | .tyop1 n x => ptr j m.m1 4 x m.env 0 && view m.dst == .tyop1 n d1
    | .tyop2 n x y =>
      ptr j m.m1 4 x m.env 0 && ptr j m.m2 4 y m.env 0 &&
        view m.dst == .tyop2 n d1 d2
    | _ => false
  | 5 =>
    match view m.src with
    | .const n ty => ptr j m.m1 4 ty m.env 0 && view m.dst == .const n d1
    | .fvar n ty => ptr j m.m1 4 ty m.env 0 && view m.dst == .fvar n d1
    | .bvar i ty => ptr j m.m1 4 ty m.env 0 && view m.dst == .bvar i d1
    | .app f x ty =>
      ptr j m.m1 5 f m.env 0 && ptr j m.m2 5 x m.env 0 && ptr j m.m3 4 ty m.env 0 &&
        view m.dst == .app d1 d2 d3
    | .abs bty body ty =>
      ptr j m.m1 4 bty m.env 0 && ptr j m.m2 5 body m.env 0 &&
        ptr j m.m3 4 ty m.env 0 && view m.dst == .abs d1 d2 d3
    | _ => false
  | 6 =>
    match view m.src with
    | .fvar n ty =>
      match fvLookup m.env n ty with
      | some p => m.dst == p.2
      | none => m.dst == m.src
    | .const _ _ | .bvar _ _ => m.dst == m.src
    | .app f x ty =>
      ptr j m.m1 6 f m.env 0 && ptr j m.m2 6 x m.env 0 &&
        view m.dst == .app d1 d2 ty
    | .abs bty body ty => ptr j m.m1 6 body m.env 0 && view m.dst == .abs bty d1 ty
    | _ => false
  | 7 =>
    match view m.src with
    | .hcons hd tl => m.env == hd || ptr j m.m1 7 tl m.env 0
    | _ => false
  | 8 =>
    match view m.src with
    | .hnil => true
    | .hcons hd tl =>
      ((m.cut != 0 && hd == m.cut - 1) || ptr j m.m1 7 m.env hd 0) &&
        ptr j m.m2 8 tl m.env m.cut
    | _ => false
  | 9 =>
    match view m.src with
    | .hnil => true
    | .hcons hd tl => ptr j m.m1 2 hd m.env 0 && ptr j m.m2 9 tl m.env 0
    | _ => false
  | 10 =>
    match view m.src with
    | .hnil => true
    | .hcons hd tl =>
      ptr j m.m1 (if m.cut = 0 then 6 else 5) hd m.env 0 && ptr j m.m2 7 m.dst d1 0 &&
        ptr j m.m3 10 tl m.env m.cut && d3 == m.dst
    | _ => false
  | _ => false

/-- Local check of memo row `m` at index `j`. -/
def memoOk (j : Nat) (m : MRow) : Bool :=
  specializeRow% memoWith (viewAt W.ar) (rngAt W.ar) (dstAt W) (ptrOk W) (lookTy W) (lookFv W) j m

def memoAllOk : Bool :=
  (List.range W.memo.length).all fun j =>
    match W.memo[j]? with
    | some q => memoOk W j q
    | none => false

/-- Every abstraction row's bound variable has the binder type, by a memo row of kind 3. -/
def absCovered : Bool :=
  (List.range W.ar.length).all fun h =>
    match viewAt W.ar h with
    | .abs bty body _ =>
      W.memo.any fun q => q.kind == 3 && q.src == body && q.env == bty && q.cut == 0
    | _ => true

/-- Type environments map strings to type rows; term environments map free variable rows to
closed term rows of the variable's type. -/
def envsOk : Bool :=
  W.tyEnvs.all (fun env => env.all fun p =>
      decide (p.1 < W.tb.strs.length) && (viewAt W.ar p.2).isTy) &&
    W.fvEnvs.all (fun env => env.all fun p =>
      match viewAt W.ar p.1 with
      | .fvar _ ty => (viewAt W.ar p.2).isTm && tyAt W.ar p.2 == ty && rngAt W.ar p.2 == 0
      | _ => false)

private abbrev EnvPair := Nat × Nat

/-- Per-environment first bindings. For free variables use the actual
arena view, even when the arena is malformed or contains duplicate views. -/
private def envIndex {κ : Type} [BEq κ] [Hashable κ] (key : EnvPair → κ)
    (envs : List (List EnvPair)) : Nat → κ → Option EnvPair :=
  let tables := (envs.map fun env =>
    env.foldr (fun p (m : Std.HashMap κ EnvPair) => m.insert (key p) p) ∅).toArray
  fun e x => tables[e]?.bind fun m => m[x]?

private theorem envIndex_eq {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (key : EnvPair → κ)
    (envs : List (List EnvPair)) :
    envIndex key envs = fun e x => (envs[e]?.getD []).find? fun p => key p == x := by
  funext e x
  simp only [envIndex, List.getElem?_toArray, List.getElem?_map]
  cases envs[e]? with
  | none => rfl
  | some ps =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.find?_cons]
      cases key p == x <;> rfl

private def memoDst (rows : Array MRow) (p : Nat) :=
  match rows[p]? with
  | some q => q.dst
  | none => 0

private def memoPtr (rows : Array MRow) (j p kind src env cut : Nat) : Bool :=
  decide (p < j) &&
    match rows[p]? with
    | some q => q.kind == kind && q.src == src && q.env == env && q.cut == cut
    | none => false

private theorem memoDst_eq : memoDst W.memo.toArray = dstAt W := by
  funext p
  simp [memoDst, dstAt]

private theorem memoPtr_eq : memoPtr W.memo.toArray = ptrOk W := by
  funext j p kind src env cut
  simp [memoPtr, ptrOk]

def memoAllOkRows (ar : Array Node) (rows : Array MRow) : Bool :=
  let tys := envIndex Prod.fst W.tyEnvs
  let fvs := envIndex (fun p => arrayView ar p.1) W.fvEnvs
  let check := memoWith (arrayView ar) (arrayRng ar) (memoDst rows) (memoPtr rows)
    tys (fun e n t => fvs e (.fvar n t))
  (List.range rows.size).all fun j =>
    match rows[j]? with
    | some q => check j q
    | none => false

def memoAllOkFast : Bool := memoAllOkRows W W.ar.toArray W.memo.toArray

@[csimp] theorem memoAllOk_eq_fast : memoAllOk = memoAllOkFast := by
  funext W
  simp only [memoAllOkFast, memoAllOkRows, List.size_toArray, List.getElem?_toArray, memoDst_eq,
    memoPtr_eq, arrayView_eq, arrayRng_eq, envIndex_eq]
  rfl

private def binderIndex (rows : List MRow) :=
  Std.HashSet.ofList (rows.map fun q => (q.kind, q.src, q.env, q.cut))

private theorem binderIndex_eq (rows : List MRow) (body bty : Nat) :
    (binderIndex rows).contains (3, body, bty, 0) =
      rows.any fun q => q.kind == 3 && q.src == body && q.env == bty && q.cut == 0 := by
  rw [Bool.eq_iff_iff]
  simp [binderIndex, Std.HashSet.contains_ofList, List.any_eq_true, and_assoc]

def absCoveredRows (ar : Array Node) : Bool :=
  let covered := binderIndex W.memo
  (List.range ar.size).all fun h =>
    match arrayView ar h with
    | .abs bty body _ => covered.contains (3, body, bty, 0)
    | _ => true

def absCoveredFast : Bool := absCoveredRows W W.ar.toArray

@[csimp] theorem absCovered_eq_fast : absCovered = absCoveredFast := by
  funext W
  simp only [absCovered, absCoveredFast, absCoveredRows, List.size_toArray, arrayView_eq, binderIndex_eq]

def envsOkRows (ar : Array Node) : Bool :=
  let n := W.tb.strs.length
  W.tyEnvs.all (fun env => env.all fun p =>
      decide (p.1 < n) && (arrayView ar p.2).isTy) &&
    W.fvEnvs.all (fun env => env.all fun p =>
      match arrayView ar p.1 with
      | .fvar _ ty => (arrayView ar p.2).isTm && arrayTy ar p.2 == ty && arrayRng ar p.2 == 0
      | _ => false)

def envsOkFast : Bool := envsOkRows W W.ar.toArray

@[csimp] theorem envsOk_eq_fast : envsOk = envsOkFast := by
  funext W
  simp only [envsOk, envsOkFast, envsOkRows, arrayView_eq, arrayTy_eq, arrayRng_eq]

#assert_std_axioms memoAllOk_eq_fast absCovered_eq_fast envsOk_eq_fast

def baseOk : Bool :=
  arenaOk W.ar W.tb && tablesOk W.ar W.tb && envsOk W && memoAllOk W && absCovered W

/-- Share the two indexes across the witness checks and the subsequent rule pass. -/
def baseOkRows (ar : Array Node) (rows : Array MRow) : Bool :=
  arenaOkRows ar W.tb && tablesOkFast W.ar W.tb && envsOkRows W ar &&
    memoAllOkRows W ar rows && absCoveredRows W ar

def baseOkFast : Bool := baseOkRows W W.ar.toArray W.memo.toArray

@[csimp] theorem baseOk_eq_fast : baseOk = baseOkFast := by
  funext W
  rw [baseOk, arenaOk_eq_fast, tablesOk_eq_fast, envsOk_eq_fast, memoAllOk_eq_fast,
    absCovered_eq_fast]
  rfl

#assert_std_axioms baseOk_eq_fast

/-!
## Meaning of a memo row
-/

/-- The type substitution of environment `e`. -/
def sigmaOf (e : Nat) : String → HolType := fun s =>
  match (tyEnvAt W e).find? (fun p => decide (strAt W.tb p.1 = s)) with
  | some p => decTy W.ar W.tb p.2
  | none => .mk 0 (.var s)

open Classical in
/-- The term substitution of environment `e`. -/
noncomputable def thetaOf (e : Nat) : FvMap := fun n ty =>
  match (fvEnvAt W e).find? (fun p => decide (decTm W.ar W.tb p.1 = .mk 0 (.fvar n ty))) with
  | some p =>
    if hw : Nonempty (Wt [] (decTm W.ar W.tb p.2) ty) then
      some ⟨decTm W.ar W.tb p.2, Classical.choice hw⟩
    else none
  | none => none

/-- The image of a hypothesis under a `kind 10` mode. -/
noncomputable def mapMode (cut e : Nat) (t : Term) : Term :=
  if cut = 0 then fvSubst (thetaOf W e) t else tmTySubst (sigmaOf W e) t

def Sem (kind src env cut dst : Nat) : Prop :=
  let tm := decTm W.ar W.tb
  let ty := decTy W.ar W.tb
  match kind with
  | 0 => tm dst = termSubst cut (tm env) (tm src)
  | 1 => ∀ vn vty, viewAt W.ar env = .fvar vn vty →
      tm dst = closeFv cut (nameAt W.tb vn) (ty vty) (tm src)
  | 2 => ∀ vn vty, viewAt W.ar env = .fvar vn vty → fvFree (nameAt W.tb vn) (ty vty) (tm src)
  | 3 => bvOkT cut (ty env) (tm src)
  | 4 => ty dst = tySubst (sigmaOf W env) (ty src)
  | 5 => tm dst = tmTySubst (sigmaOf W env) (tm src)
  | 6 => tm dst = fvSubst (thetaOf W env) (tm src)
  | 7 => tm env ∈ decL W.ar W.tb src
  | 8 => ∀ y, y ∈ decL W.ar W.tb src → (cut ≠ 0 ∧ y = tm (cut - 1)) ∨ y ∈ decL W.ar W.tb env
  | 9 => ∀ vn vty, viewAt W.ar env = .fvar vn vty →
      ∀ y, y ∈ decL W.ar W.tb src → fvFree (nameAt W.tb vn) (ty vty) y
  | 10 => ∀ y, y ∈ decL W.ar W.tb src → mapMode W cut env y ∈ decL W.ar W.tb dst
  | _ => False

end

/-!
## Soundness of the memo table
-/

section
variable {W : Witness}

theorem baseOk_parts (h : baseOk W = true) :
    arenaOk W.ar W.tb = true ∧ tablesOk W.ar W.tb = true ∧ envsOk W = true ∧
      memoAllOk W = true ∧ absCovered W = true := by
  unfold baseOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem memoAllOk_row (hM : memoAllOk W = true) {j : Nat} {q : MRow} (hq : W.memo[j]? = some q) :
    memoOk W j q = true := by
  unfold memoAllOk at hM
  rw [List.all_eq_true] at hM
  have := hM j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1)
  rw [hq] at this
  exact this

/-- The induction hypothesis for kind `K` below index `j`. -/
def KIH (W : Witness) (j K : Nat) : Prop :=
  ∀ p, p < j → ∀ q, W.memo[p]? = some q → q.kind = K → Sem W K q.src q.env q.cut q.dst

theorem ptr_sem {j p K s e c : Nat} (hp : ptrOk W j p K s e c = true) (ih : KIH W j K) :
    Sem W K s e c (dstAt W p) := by
  unfold ptrOk at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hlt, hq⟩ := hp
  cases hm : W.memo[p]? with
  | none => rw [hm] at hq; simp at hq
  | some q =>
    rw [hm] at hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
    have hs := ih p hlt q hm h1
    rw [h2, h3, h4] at hs
    simp only [dstAt, hm]
    exact hs

theorem kih_of {j : Nat} (ih : ∀ p, p < j → ∀ q, W.memo[p]? = some q →
    Sem W q.kind q.src q.env q.cut q.dst) (K : Nat) : KIH W j K := by
  intro p hp q hq hk
  have := ih p hp q hq
  rw [hk] at this
  exact this

variable (hA : arenaOk W.ar W.tb = true) (hT : tablesOk W.ar W.tb = true)
include hA hT

omit hT in
theorem sem_tsub {j : Nat} {m : MRow} (hk : m.kind = 0) (hok : memoOk W j m = true)
    (ih : KIH W j 0) : Sem W 0 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk, Bool.and_eq_true] at hok
  obtain ⟨⟨hsrc, _⟩, hrest⟩ := hok
  show decTm W.ar W.tb m.dst = termSubst m.cut (decTm W.ar W.tb m.env) (decTm W.ar W.tb m.src)
  by_cases hr : rngAt W.ar m.src ≤ m.cut
  · rw [ite_eq_left hr, beq_iff_eq] at hrest
    rw [hrest, termSubst_of_rng _ _ _ (rngAt_eq_rngT hA _ hsrc ▸ hr)]
  · rw [ite_eq_right hr] at hrest
    split at hrest
    · next i ty hv =>
      rw [decTm_bvar hv]
      by_cases hi : i = m.cut
      · rw [ite_eq_left hi, beq_iff_eq] at hrest
        simp [termSubst, hi, hrest]
      · rw [ite_eq_right hi] at hrest
        by_cases hc : m.cut < i
        · rw [ite_eq_left hc, beq_iff_eq] at hrest
          rw [decTm_bvar hrest]
          simp [termSubst, hi, hc]
        · rw [ite_eq_right hc, beq_iff_eq] at hrest
          rw [hrest, decTm_bvar hv]
          simp [termSubst, hi, hc]
    · next f x ty hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨h1, h2⟩, hd⟩ := hrest
      have s1 := ptr_sem h1 ih
      have s2 := ptr_sem h2 ih
      simp only [Sem] at s1 s2
      rw [decTm_app_ok hA hd, decTm_app_ok hA hv, s1, s2]
      rfl
    · next bty body ty hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨h1, hd⟩ := hrest
      have s1 := ptr_sem h1 ih
      simp only [Sem] at s1
      rw [decTm_abs_ok hA hd, decTm_abs_ok hA hv, s1]
      rfl
    · next n ty hv =>
      rw [beq_iff_eq] at hrest
      rw [hrest, decTm_const hv]
      rfl
    · next n ty hv =>
      rw [beq_iff_eq] at hrest
      rw [hrest, decTm_fvar hv]
      rfl
    · simp at hrest

theorem sem_close {j : Nat} {m : MRow} (hk : m.kind = 1) (hok : memoOk W j m = true)
    (ih : KIH W j 1) : Sem W 1 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  split at hok
  · next vn vty hve =>
    intro vn' vty' hve'
    rw [hve] at hve'
    injection hve' with e1 e2
    subst e1 e2
    show decTm W.ar W.tb m.dst =
      closeFv m.cut (nameAt W.tb vn) (decTy W.ar W.tb vty) (decTm W.ar W.tb m.src)
    split at hok
    · next n ty hv =>
      rw [decTm_fvar hv]
      by_cases he : n = vn ∧ ty = vty
      · rw [ite_eq_left he, beq_iff_eq] at hok
        obtain ⟨rfl, rfl⟩ := he
        rw [decTm_bvar hok]
        simp [closeFv]
      · rw [ite_eq_right he, beq_iff_eq] at hok
        rw [hok, decTm_fvar hv]
        simp [closeFv, fvar_fields_ne hA hT hv hve he]
    · next n ty hv =>
      rw [beq_iff_eq] at hok
      rw [hok, decTm_const hv]; rfl
    · next i ty hv =>
      rw [beq_iff_eq] at hok
      rw [hok, decTm_bvar hv]; rfl
    · next f x ty hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨h1, h2⟩, hd⟩ := hok
      have s1 := ptr_sem h1 ih vn vty hve
      have s2 := ptr_sem h2 ih vn vty hve
      rw [decTm_app_ok hA hd, decTm_app_ok hA hv, s1, s2]
      rfl
    · next bty body ty hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨h1, hd⟩ := hok
      have s1 := ptr_sem h1 ih vn vty hve
      rw [decTm_abs_ok hA hd, decTm_abs_ok hA hv, s1]
      rfl
    · simp at hok
  · simp at hok

theorem sem_nfree {j : Nat} {m : MRow} (hk : m.kind = 2) (hok : memoOk W j m = true)
    (ih : KIH W j 2) : Sem W 2 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  split at hok
  · next vn vty hve =>
    intro vn' vty' hve'
    rw [hve] at hve'
    injection hve' with e1 e2
    subst e1 e2
    show fvFree (nameAt W.tb vn) (decTy W.ar W.tb vty) (decTm W.ar W.tb m.src)
    split at hok
    · next n ty hv =>
      rw [decTm_fvar hv]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hok
      exact fvar_fields_ne hA hT hv hve hok
    · next n ty hv => rw [decTm_const hv]; trivial
    · next i ty hv => rw [decTm_bvar hv]; trivial
    · next f x ty hv =>
      simp only [Bool.and_eq_true] at hok
      rw [decTm_app_ok hA hv]
      exact ⟨ptr_sem hok.1 ih vn vty hve, ptr_sem hok.2 ih vn vty hve⟩
    · next bty body ty hv =>
      rw [decTm_abs_ok hA hv]
      exact ⟨trivial, ptr_sem hok ih vn vty hve⟩
    · simp at hok
  · simp at hok

omit hT in
theorem sem_bvok {j : Nat} {m : MRow} (hk : m.kind = 3) (hok : memoOk W j m = true)
    (ih : KIH W j 3) : Sem W 3 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk, Bool.and_eq_true] at hok
  obtain ⟨hsrc, hrest⟩ := hok
  show bvOkT m.cut (decTy W.ar W.tb m.env) (decTm W.ar W.tb m.src)
  by_cases hr : rngAt W.ar m.src ≤ m.cut
  · exact bvOk_of_rng _ _ _ (rngAt_eq_rngT hA _ hsrc ▸ hr)
  · rw [ite_eq_right hr] at hrest
    split at hrest
    · next i ty hv =>
      rw [decTm_bvar hv]
      intro hi
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
        at hrest
      rcases hrest with h | h
      · exact absurd hi h
      · rw [h]
    · next f x ty hv =>
      simp only [Bool.and_eq_true] at hrest
      rw [decTm_app_ok hA hv]
      exact ⟨ptr_sem hrest.1 ih, ptr_sem hrest.2 ih⟩
    · next bty body ty hv =>
      rw [decTm_abs_ok hA hv]
      exact ptr_sem hrest ih
    · next n ty hv => rw [decTm_const hv]; trivial
    · next n ty hv => rw [decTm_fvar hv]; trivial
    · simp at hrest

omit hA in
theorem lookTy_sigma (hE : envsOk W = true) {e s : Nat} (hs : s < W.tb.strs.length) :
    sigmaOf W e (strAt W.tb s) =
      match lookTy W e s with
      | some p => decTy W.ar W.tb p.2
      | none => .mk 0 (.var (strAt W.tb s)) := by
  unfold sigmaOf lookTy
  have hc : (tyEnvAt W e).find? (fun p => decide (strAt W.tb p.1 = strAt W.tb s)) =
      (tyEnvAt W e).find? (fun p => p.1 == s) := by
    apply find?_congr
    intro p hp
    have hk : p.1 < W.tb.strs.length := by
      unfold envsOk at hE
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hE
      unfold tyEnvAt at hp
      cases he : W.tyEnvs[e]? with
      | none => rw [he] at hp; simp at hp
      | some env =>
        rw [he] at hp
        exact (hE.1 env (List.mem_of_getElem? he) p hp).1
    by_cases h : p.1 = s
    · simp [h]
    · have : strAt W.tb p.1 ≠ strAt W.tb s := fun h' => h (str_inj hT hk hs h')
      simp [h, this]
  rw [hc]

theorem sem_tyinst (hE : envsOk W = true) {j : Nat} {m : MRow} (hk : m.kind = 4)
    (hok : memoOk W j m = true) (ih : KIH W j 4) : Sem W 4 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  show decTy W.ar W.tb m.dst = tySubst (sigmaOf W m.env) (decTy W.ar W.tb m.src)
  split at hok
  · next s hv =>
    have hr := rowOk_at hA hv (by simp)
    simp only [rowOk, hv, decide_eq_true_eq] at hr
    rw [decTy_tyvar hv]
    simp only [tySubst]
    rw [lookTy_sigma hT hE hr]
    split at hok
    · next p hp => rw [beq_iff_eq.mp hok]
    · next hp => rw [beq_iff_eq.mp hok, decTy_tyvar hv]
  · next n hv =>
    rw [beq_iff_eq] at hok
    rw [hok, decTy_tyop0 hv]
    simp [tySubst, tySubstList]
  · next n x hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have s1 := ptr_sem hok.1 ih
    simp only [Sem] at s1
    rw [decTy_tyop1_ok hA hok.2, decTy_tyop1_ok hA hv, s1]
    simp [tySubst, tySubstList]
  · next n x y hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have s1 := ptr_sem hok.1.1 ih
    have s2 := ptr_sem hok.1.2 ih
    simp only [Sem] at s1 s2
    rw [decTy_tyop2_ok hA hok.2, decTy_tyop2_ok hA hv, s1, s2]
    simp [tySubst, tySubstList]
  · simp at hok

omit hT in
theorem sem_tminst {j : Nat} {m : MRow} (hk : m.kind = 5) (hok : memoOk W j m = true)
    (ih4 : KIH W j 4) (ih5 : KIH W j 5) : Sem W 5 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  show decTm W.ar W.tb m.dst = tmTySubst (sigmaOf W m.env) (decTm W.ar W.tb m.src)
  split at hok
  · next n ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have s1 := ptr_sem hok.1 ih4
    simp only [Sem] at s1
    rw [decTm_const hok.2, decTm_const hv, s1]; rfl
  · next n ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have s1 := ptr_sem hok.1 ih4
    simp only [Sem] at s1
    rw [decTm_fvar hok.2, decTm_fvar hv, s1]; rfl
  · next i ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have s1 := ptr_sem hok.1 ih4
    simp only [Sem] at s1
    rw [decTm_bvar hok.2, decTm_bvar hv, s1]; rfl
  · next f x ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hd⟩ := hok
    have s1 := ptr_sem h1 ih5
    have s2 := ptr_sem h2 ih5
    have s3 := ptr_sem h3 ih4
    simp only [Sem] at s1 s2 s3
    rw [decTm_app_ok hA hd, decTm_app_ok hA hv, s1, s2, s3]; rfl
  · next bty body ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hd⟩ := hok
    have s1 := ptr_sem h1 ih4
    have s2 := ptr_sem h2 ih5
    have s3 := ptr_sem h3 ih4
    simp only [Sem] at s1 s2 s3
    rw [decTm_abs_ok hA hd, decTm_abs_ok hA hv, s1, s2, s3]; rfl
  · simp at hok

/-!
## Typing
-/

omit hT in
theorem bvok_sound (hM : memoAllOk W = true) :
    ∀ (j : Nat) (q : MRow), W.memo[j]? = some q → q.kind = 3 → Sem W 3 q.src q.env q.cut q.dst := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro q hq hk
    exact sem_bvok hA hk (memoAllOk_row hM hq) (fun p hp q' hq' hk' => ih p hp q' hq' hk')

omit hA hT in
theorem absCovered_at (hC : absCovered W = true) {h bty body ty : Nat}
    (hv : viewAt W.ar h = .abs bty body ty) :
    ∃ q, q ∈ W.memo ∧ q.kind = 3 ∧ q.src = body ∧ q.env = bty ∧ q.cut = 0 := by
  unfold absCovered at hC
  rw [List.all_eq_true] at hC
  have := hC h (List.mem_range.mpr (viewAt_lt (viewAt_ne_bad_of hv (by simp))))
  rw [hv] at this
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := this
  exact ⟨q, hq, h1, h2, h3, h4⟩

/-- Every term row has a typing derivation in any context that covers its loose bound
variables with their types. -/
theorem wt_row (hM : memoAllOk W = true) (hC : absCovered W = true) :
    ∀ h, (viewAt W.ar h).isTm = true → ∀ Γ : List HolType, rngAt W.ar h ≤ Γ.length →
      (∀ i b, Γ[i]? = some b → bvOkT i b (decTm W.ar W.tb h)) →
      Nonempty (Wt Γ (decTm W.ar W.tb h) (decTy W.ar W.tb (tyAt W.ar h))) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro htm Γ hrng hbv
    have hr := rowOk_of_view hA (h := h)
      (by intro hb; rw [hb] at htm; simp [View.isTm] at htm)
    match hv : viewAt W.ar h with
    | .const n ty =>
      have : tyAt W.ar h = ty := by simp [tyAt, hv, View.ty]
      rw [this, decTm_const hv]
      exact ⟨Wt.const Γ _ _ _ 0⟩
    | .fvar n ty =>
      have : tyAt W.ar h = ty := by simp [tyAt, hv, View.ty]
      rw [this, decTm_fvar hv]
      exact ⟨Wt.fvar Γ _ _ 0⟩
    | .bvar i ty =>
      have : tyAt W.ar h = ty := by simp [tyAt, hv, View.ty]
      rw [this]
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      have hi : i < Γ.length := by omega
      have hg : Γ[i]? = some Γ[i] := List.getElem?_eq_getElem hi
      have hb := hbv i Γ[i] hg
      rw [decTm_bvar hv] at hb ⊢
      have hty : decTy W.ar W.tb ty = Γ[i] := hb rfl
      exact ⟨Wt.bvar Γ i _ 0 (by rw [hty]; exact hg)⟩
    | .app f x ty =>
      have : tyAt W.ar h = ty := by simp [tyAt, hv, View.ty]
      rw [this]
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨hf, hx⟩, _⟩, hfm⟩, hxm⟩, _⟩, harr⟩, hrg⟩ := hr
      have hbv' := fun i b hg => (decTm_app_ok hA hv ▸ hbv i b hg :
        bvOkT i b (Term.mk 0 (.app (decTm W.ar W.tb f) (decTm W.ar W.tb x) (decTy W.ar W.tb ty))))
      obtain ⟨wf⟩ := ih f hf hfm Γ (by omega) (fun i b hg => (hbv' i b hg).1)
      obtain ⟨wx⟩ := ih x hx hxm Γ (by omega) (fun i b hg => (hbv' i b hg).2)
      rw [decTy_arrow hA hT harr] at wf
      rw [decTm_app_ok hA hv]
      exact ⟨Wt.app Γ _ _ _ _ 0 0 wf wx⟩
    | .abs bty body ty =>
      have : tyAt W.ar h = ty := by simp [tyAt, hv, View.ty]
      rw [this]
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, hbm⟩, _⟩, harr⟩, hrg⟩ := hr
      have hbv' := fun i b hg => (decTm_abs_ok hA hv ▸ hbv i b hg :
        bvOkT i b (Term.mk 0 (.abs (decTy W.ar W.tb bty) (decTm W.ar W.tb body)
          (decTy W.ar W.tb ty))))
      obtain ⟨q, hq, hk, hs, he, hc⟩ := absCovered_at hC hv
      obtain ⟨jq, hjq⟩ := List.getElem?_of_mem hq
      have h0 := bvok_sound hA hM jq q hjq hk
      rw [hs, he, hc] at h0
      obtain ⟨wb⟩ := ih body hb hbm (decTy W.ar W.tb bty :: Γ) (by simp; omega) (by
        intro i b hg
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          rw [← hg]; exact h0
        | succ i =>
          simp only [List.getElem?_cons_succ] at hg
          exact hbv' i b hg)
      rw [decTy_arrow hA hT harr, decTm_abs_ok hA hv, decTy_arrow hA hT harr]
      exact ⟨Wt.abs Γ _ _ _ 0 0 wb⟩
    | .tyvar _ | .tyop0 _ | .tyop1 _ _ | .tyop2 _ _ _ | .hnil | .hcons _ _ | .bad =>
      first | (rw [hv] at htm; simp [View.isTm] at htm) | simp [View.isTm] at htm

/-- A closed term row of type `bool` denotes a boolean term. -/
theorem isBool_row (hM : memoAllOk W = true) (hC : absCovered W = true) {h : Nat}
    (htm : (viewAt W.ar h).isTm = true) (hb : viewAt W.ar (tyAt W.ar h) = .tyop0 NAME_BOOL)
    (hr : rngAt W.ar h = 0) : IsBool (decTm W.ar W.tb h) := by
  have w := wt_row hA hT hM hC h htm [] (by simp [hr]) (fun i b hg => by simp at hg)
  rw [decTy_bool hT hb] at w
  exact w

/-- Every member of a hypothesis list is a closed boolean term. -/
theorem decL_isBool (hM : memoAllOk W = true) (hC : absCovered W = true) :
    ∀ h y, y ∈ decL W.ar W.tb h → IsBool y := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro y hy
    cases hv : viewAt W.ar h with
    | hcons hd tl =>
      have hr := rowOk_at hA hv (by simp)
      simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      obtain ⟨⟨⟨⟨⟨_, htl⟩, hdm⟩, _⟩, hbool⟩, hrg⟩ := hr
      rw [decL_hcons hv htl] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact isBool_row hA hT hM hC hdm hbool hrg
      · exact ih tl htl y hy
    | hnil =>
      rw [decL_hnil hv] at hy
      simp at hy
    | _ =>
      rw [decL_other (by rw [hv]; rfl)] at hy
      simp at hy

open Classical in
theorem sem_fsub (hE : envsOk W = true) (hM : memoAllOk W = true) (hC : absCovered W = true)
    {j : Nat} {m : MRow} (hk : m.kind = 6) (hok : memoOk W j m = true)
    (ih : KIH W j 6) : Sem W 6 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  show decTm W.ar W.tb m.dst = fvSubst (thetaOf W m.env) (decTm W.ar W.tb m.src)
  split at hok
  · next n ty hv =>
    rw [decTm_fvar hv]
    have hsr := rowOk_at hA hv (by simp)
    simp only [rowOk, hv, Bool.and_eq_true, decide_eq_true_eq] at hsr
    have hEf : ∀ p, p ∈ fvEnvAt W m.env → ∃ kn kty, viewAt W.ar p.1 = .fvar kn kty ∧
        (viewAt W.ar p.2).isTm = true ∧ tyAt W.ar p.2 = kty ∧ rngAt W.ar p.2 = 0 := by
      intro p hp
      unfold envsOk at hE
      simp only [Bool.and_eq_true, List.all_eq_true] at hE
      unfold fvEnvAt at hp
      cases he : W.fvEnvs[m.env]? with
      | none => rw [he] at hp; simp at hp
      | some env =>
        rw [he] at hp
        have := hE.2 env (List.mem_of_getElem? he) p hp
        split at this
        · next kn kty hk =>
          simp only [Bool.and_eq_true, beq_iff_eq] at this
          exact ⟨kn, kty, hk, this.1.1, this.1.2, this.2⟩
        · simp at this
    have hc : (fvEnvAt W m.env).find? (fun p =>
          decide (decTm W.ar W.tb p.1 = .mk 0 (.fvar (nameAt W.tb n) (decTy W.ar W.tb ty)))) =
        lookFv W m.env n ty := by
      unfold lookFv
      apply find?_congr
      intro p hp
      obtain ⟨kn, kty, hkv, _, _, _⟩ := hEf p hp
      rw [decTm_fvar hkv]
      by_cases h : kn = n ∧ kty = ty
      · obtain ⟨rfl, rfl⟩ := h
        simp [hkv]
      · have hne := fvar_fields_ne hA hT hkv hv h
        have : viewAt W.ar p.1 ≠ .fvar n ty := by
          rw [hkv]; intro he; injection he with e1 e2; exact h ⟨e1, e2⟩
        simp only [Term.mk.injEq, TKind.fvar.injEq, true_and]
        simp [hne, this]
    simp only [fvSubst, thetaOf]
    rw [hc]
    split at hok
    · next p hp =>
      have hpm : p ∈ fvEnvAt W m.env := List.mem_of_find?_eq_some hp
      have hkey := List.find?_some hp
      simp only [beq_iff_eq] at hkey
      obtain ⟨kn, kty, hkv, hvtm, hvty, hvr⟩ := hEf p hpm
      rw [hkey] at hkv
      injection hkv with _ e2
      have w := wt_row hA hT hM hC p.2 hvtm [] (by simp [hvr]) (fun i b hg => by simp at hg)
      rw [hvty, ← e2] at w
      rw [dite_eq_left w, beq_iff_eq.mp hok]
    · next hp =>
      rw [beq_iff_eq.mp hok, decTm_fvar hv]
  · next n ty hv =>
    rw [beq_iff_eq] at hok
    rw [hok, decTm_const hv]; rfl
  · next i ty hv =>
    rw [beq_iff_eq] at hok
    rw [hok, decTm_bvar hv]; rfl
  · next f x ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨h1, h2⟩, hd⟩ := hok
    have s1 := ptr_sem h1 ih
    have s2 := ptr_sem h2 ih
    simp only [Sem] at s1 s2
    rw [decTm_app_ok hA hd, decTm_app_ok hA hv, s1, s2]; rfl
  · next bty body ty hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨h1, hd⟩ := hok
    have s1 := ptr_sem h1 ih
    simp only [Sem] at s1
    rw [decTm_abs_ok hA hd, decTm_abs_ok hA hv, s1]; rfl
  · simp at hok

omit hT in
theorem sem_mem {j : Nat} {m : MRow} (hk : m.kind = 7) (hok : memoOk W j m = true)
    (ih : KIH W j 7) : Sem W 7 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  show decTm W.ar W.tb m.env ∈ decL W.ar W.tb m.src
  split at hok
  · next hd tl hv =>
    rw [decL_hcons_ok hA hv]
    simp only [Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ptr_sem h ih)
  · simp at hok

omit hT in
theorem sem_sub {j : Nat} {m : MRow} (hk : m.kind = 8) (hok : memoOk W j m = true)
    (ih7 : KIH W j 7) (ih8 : KIH W j 8) : Sem W 8 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  show ∀ y, y ∈ decL W.ar W.tb m.src →
    (m.cut ≠ 0 ∧ y = decTm W.ar W.tb (m.cut - 1)) ∨ y ∈ decL W.ar W.tb m.env
  split at hok
  · next hv => intro y hy; rw [decL_hnil hv] at hy; simp at hy
  · next hd tl hv =>
    intro y hy
    rw [decL_hcons_ok hA hv] at hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
    obtain ⟨hh, ht⟩ := hok
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hh with ⟨hc, he⟩ | hp
      · exact Or.inl ⟨hc, by rw [he]⟩
      · exact Or.inr (ptr_sem hp ih7)
    · exact ptr_sem ht ih8 y hy
  · simp at hok

omit hT in
theorem sem_nfreel {j : Nat} {m : MRow} (hk : m.kind = 9) (hok : memoOk W j m = true)
    (ih2 : KIH W j 2) (ih9 : KIH W j 9) : Sem W 9 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  intro vn vty hve
  show ∀ y, y ∈ decL W.ar W.tb m.src → fvFree (nameAt W.tb vn) (decTy W.ar W.tb vty) y
  split at hok
  · next hv => intro y hy; rw [decL_hnil hv] at hy; simp at hy
  · next hd tl hv =>
    intro y hy
    rw [decL_hcons_ok hA hv] at hy
    simp only [Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ptr_sem hok.1 ih2 vn vty hve
    · exact ptr_sem hok.2 ih9 vn vty hve y hy
  · simp at hok

omit hT in
theorem sem_mapsub {j : Nat} {m : MRow} (hk : m.kind = 10) (hok : memoOk W j m = true)
    (ih5 : KIH W j 5) (ih6 : KIH W j 6) (ih7 : KIH W j 7) (ih10 : KIH W j 10) :
    Sem W 10 m.src m.env m.cut m.dst := by
  simp only [memoOk, hk] at hok
  show ∀ y, y ∈ decL W.ar W.tb m.src → mapMode W m.cut m.env y ∈ decL W.ar W.tb m.dst
  split at hok
  · next hv => intro y hy; rw [decL_hnil hv] at hy; simp at hy
  · next hd tl hv =>
    intro y hy
    rw [decL_hcons_ok hA hv] at hy
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hd3⟩ := hok
    rcases List.mem_cons.mp hy with rfl | hy
    · have s2 := ptr_sem h2 ih7
      simp only [Sem] at s2
      have hs1 : decTm W.ar W.tb (dstAt W m.m1) = mapMode W m.cut m.env (decTm W.ar W.tb hd) := by
        unfold mapMode
        by_cases hc : m.cut = 0
        · rw [ite_eq_left hc] at h1 ⊢
          exact ptr_sem h1 ih6
        · rw [ite_eq_right hc] at h1 ⊢
          exact ptr_sem h1 ih5
      rw [← hs1]
      exact s2
    · have s3 := ptr_sem h3 ih10
      simp only [Sem] at s3
      rw [hd3] at s3
      exact s3 y hy
  · simp at hok

/-- **Memo soundness.** Every row of a locally checked memo table states a true fact about the
decoded arena. -/
theorem memo_sound (hE : envsOk W = true) (hM : memoAllOk W = true) (hC : absCovered W = true) :
    ∀ (j : Nat) (q : MRow), W.memo[j]? = some q → Sem W q.kind q.src q.env q.cut q.dst := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro q hq
    have hok := memoAllOk_row hM hq
    have k := kih_of ih
    match hk : q.kind with
    | 0 => exact sem_tsub hA hk hok (k 0)
    | 1 => exact sem_close hA hT hk hok (k 1)
    | 2 => exact sem_nfree hA hT hk hok (k 2)
    | 3 => exact sem_bvok hA hk hok (k 3)
    | 4 => exact sem_tyinst hA hT hE hk hok (k 4)
    | 5 => exact sem_tminst hA hk hok (k 4) (k 5)
    | 6 => exact sem_fsub hA hT hE hM hC hk hok (k 6)
    | 7 => exact sem_mem hA hk hok (k 7)
    | 8 => exact sem_sub hA hk hok (k 7) (k 8)
    | 9 => exact sem_nfreel hA hk hok (k 2) (k 9)
    | 10 => exact sem_mapsub hA hk hok (k 5) (k 6) (k 7) (k 10)
    | n + 11 =>
      simp only [memoOk, hk] at hok
      exact absurd hok (by simp)

/-- A memo row the step checker points to states its fact. -/
theorem memo_at (hE : envsOk W = true) (hM : memoAllOk W = true) (hC : absCovered W = true)
    {p K s e c d : Nat} (hp : ∃ q, W.memo[p]? = some q ∧ q.kind = K ∧ q.src = s ∧ q.env = e ∧
      q.cut = c ∧ q.dst = d) : Sem W K s e c d := by
  obtain ⟨q, hq, h1, h2, h3, h4, h5⟩ := hp
  have := memo_sound hA hT hE hM hC p q hq
  rw [h1, h2, h3, h4, h5] at this
  exact this

/-- Two memo rows with the same key state the same result: the table is functional. -/
theorem memo_functional_tsub (hE : envsOk W = true) (hM : memoAllOk W = true)
    (hC : absCovered W = true) {p p' : Nat} {q q' : MRow} (hq : W.memo[p]? = some q)
    (hq' : W.memo[p']? = some q') (hk : q.kind = 0) (hk' : q'.kind = 0) (hs : q.src = q'.src)
    (he : q.env = q'.env) (hc : q.cut = q'.cut) :
    decTm W.ar W.tb q.dst = decTm W.ar W.tb q'.dst := by
  have s := memo_sound hA hT hE hM hC p q hq
  have s' := memo_sound hA hT hE hM hC p' q' hq'
  rw [hk] at s; rw [hk'] at s'
  simp only [Sem] at s s'
  rw [s, s', hs, he, hc]

end

end PanZk.ZkHol

import PanZk.ZkLean.ZkLeanExprTable
import PanZk.ZkLean.CertScaffolding

/-!
# `PanZk.ZkLean.ZkLeanRegionsReflect`: `R_15` (`reflect_goal`)

The header names a constant, a number `n` of arguments and one hash for each. The region walks the goal's application
spine down `n` steps to that constant at no universe levels, and reads of each argument only its certified row: that the
normal-form bit is set with nothing above it, and that the stored hash is the header's. The root region then checks the same
goal. `reflect_sound` states this of the expressions the table denotes: the goal is `former a₁ … aₙ`, each `aᵢ` a closed
constructor normal form of the environment with the hash named for it, whatever its size.

A receiver need not see the header. `reflGoalHash` computes the goal's hash from the constant and the arguments' hashes, and
`spine_of_goalHash` says that a goal with this hash is that constant applied to arguments with those hashes.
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
set_option maxHeartbeats 1600000

/-! ## The header -/

section Header
variable (mem : Heap) (ref : BitVec 64)

/-- The bundle of the certificate that the reflection header at `ref` names. -/
abbrev reflBundle : BitVec 64 := (mem ((mem ref).1 + 2#64 ^^^ 1#64)).2

/-- The number of arguments. -/
abbrev reflArity : Nat := (mem ref).2.toNat

/-- The constant at the head of the goal. -/
abbrev reflFormer : Nat := (mem (ref ^^^ 1#64)).2.toNat

/-- The hash at position `j` of the header, the last argument's first. -/
abbrev reflSlot (j : Nat) : Hash256 := readHash4 mem (ref + BitVec.ofNat 64 (2 * j + 2))

/-- The hash the header names for argument `i`. -/
abbrev reflArg (i : Nat) : Hash256 := reflSlot mem ref (reflArity mem ref - 1 - i)

end Header

section Spec
variable (CallOk : SRec → Prop) (mem : Heap) (ref : BitVec 64)

/-- Handle `i` opened to an application of handles `f` and `x`. -/
def AppAt (i f x : BitVec 64) : Prop :=
  ∃ p, Called CallOk 12#64 i (reflBundle mem ref) p ∧ eTag (mem p).1 = 4#64 ∧
    f = lo32 (mem (p ^^^ 1#64)).1 ∧ x = hi32 (mem (p ^^^ 1#64)).1

/-- Handle `i` opened to a row marked as a closed constructor normal form, with stored hash `h`. -/
def NormalAt (i : BitVec 64) (h : Hash256) : Prop :=
  ∃ p, Called CallOk 12#64 i (reflBundle mem ref) p ∧ (mem p).1 >>> 10 = 1#64 ∧ readHash4 mem (p + 2#64) = h

/-- Handle `i` opened to the constant `c` at no universe levels. -/
def ConstAt (i c : BitVec 64) : Prop :=
  ∃ p l, Called CallOk 12#64 i (reflBundle mem ref) p ∧ eTag (mem p).1 = 3#64 ∧ (mem p).2 = c ∧
    Called CallOk 12#64 (lvlArg (hi32 (mem (p ^^^ 1#64)).2)) (reflBundle mem ref) l ∧ recTag mem l = 5#64

/-- What `R_15` checks. `c j` is the handle left after `j` arguments are taken off the goal, `x j` the argument taken then. -/
structure ReflectSpec (ret : BitVec 64) : Prop where
  arity : 0 < reflArity mem ref ∧ reflArity mem ref ≤ reflectMax
  spine : ∃ c x : Nat → BitVec 64, c 0 = (mem (ref ^^^ 1#64)).1 ∧
    (∀ j, j < reflArity mem ref → AppAt CallOk mem ref (c j) (c (j + 1)) (x j) ∧
      NormalAt CallOk mem ref (x j) (reflSlot mem ref j)) ∧
    ConstAt CallOk mem ref (c (reflArity mem ref)) (mem (ref ^^^ 1#64)).2
  goal : ∃ g, Called CallOk 12#64 (mem (ref ^^^ 1#64)).1 (reflBundle mem ref) g ∧
    readHash4 mem (g + 2#64) = readHash4 mem ((mem ref).1 + 4#64)
  root : Called CallOk 0#64 (mem ref).1 1#64 ret

end Spec

/-! ## The region -/

/-- The first child word of the row that position `j` opened, or zero when the position is past the arity. -/
abbrev kidsOf (mem : Heap) (n : Nat) (v : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j < n then (mem (v j ^^^ 1#64)).1 else 0#64

/-- The handle after `j` positions, from the rows `v` they opened. -/
def spineAt (mem : Heap) (n : Nat) (g : BitVec 64) (v : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => g
  | j + 1 => if j < n then lo32 (kidsOf mem n v j) else spineAt mem n g v j

theorem spineAt_stable (mem : Heap) (n : Nat) (g : BitVec 64) (v : Nat → BitVec 64) :
    ∀ k, spineAt mem n g v (n + k) = spineAt mem n g v n
  | 0 => rfl
  | k + 1 => by
    show (if n + k < n then _ else spineAt mem n g v (n + k)) = _
    simp only [show ¬ n + k < n by omega, ↓reduceIte, spineAt_stable mem n g v k]

/-- One position, from what its guarded checks say when it is within the arity. -/
theorem pos_ok {CallOk : SRec → Prop} {mem : Heap} {ref g cur w a : BitVec 64} {v : Nat → BitVec 64} {n j : Nat}
    {f f' e e' : BitVec 64} (hj : j < n)
    (h1 : j < n → CallOk ⟨12#64, cur, reflBundle mem ref, f, v j, f', 0#64, []⟩)
    (h2 : j < n → (if j < n then (mem (v j)).1 else 0#64) &&& 255#64 = 4#64)
    (h3 : j < n → CallOk ⟨12#64, kidsOf mem n v j >>> 32, reflBundle mem ref, e, w, e', 0#64, []⟩)
    (h4 : j < n → (if j < n then (mem w).1 else 0#64) >>> 10 = 1#64)
    (h5 : j < n →
      ((if j < n then (mem (w + 2#64)).1 else 0#64) = if j < n then (mem a).1 else 0#64) ∧
      ((if j < n then (mem (w + 2#64)).2 else 0#64) = if j < n then (mem a).2 else 0#64) ∧
      ((if j < n then (mem (w + 2#64 ^^^ 1#64)).1 else 0#64) = if j < n then (mem (a ^^^ 1#64)).1 else 0#64) ∧
      (if j < n then (mem (w + 2#64 ^^^ 1#64)).2 else 0#64) = if j < n then (mem (a ^^^ 1#64)).2 else 0#64)
    (hc : cur = spineAt mem n g v j) (ha : a = ref + BitVec.ofNat 64 (2 * j + 2)) :
    AppAt CallOk mem ref (spineAt mem n g v j) (spineAt mem n g v (j + 1)) (hi32 (kidsOf mem n v j)) ∧
      NormalAt CallOk mem ref (hi32 (kidsOf mem n v j)) (reflSlot mem ref j) := by
  have h1 := h1 hj
  have h2 := h2 hj
  have h3 := h3 hj
  have h4 := h4 hj
  have h5 := h5 hj
  subst hc ha
  simp only [kidsOf, hj, ↓reduceIte] at h2 h3 h4 h5
  obtain ⟨e0, e1, e2, e3⟩ := h5
  refine ⟨⟨v j, ⟨f, f', h1⟩, h2, ?_, ?_⟩, ⟨w, ⟨e, e', ?_⟩, h4, hash256_of_words e0 e1 e2 e3⟩⟩
  · show (if j < n then lo32 (kidsOf mem n v j) else _) = _
    simp only [kidsOf, hj, ↓reduceIte]
  · simp only [kidsOf, hj, ↓reduceIte]
  · simp only [kidsOf, hj, ↓reduceIte]; exact h3

theorem zlReflectSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop) (ref a1 fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlReflectSrc ref a1 fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlReflectSrc ref a1 fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    ReflectSpec CallOk mem ref (evalSrc zlReflectSrc ref a1 fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlReflectSrc (by decide +kernel) mem sponge CallOk ref a1 fuelIn rs
    (fun ret => ReflectSpec CallOk mem ref ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  have hn : 0 < reflArity mem ref ∧ reflArity mem ref ≤ 12 := by
    have h : ((mem ref).2 - 1#64).toNat < 12 := hn1
    rw [BitVec.toNat_sub] at h
    have := (mem ref).2.isLt
    change (2 ^ 64 - 1 + _) % 2 ^ 64 < 12 at h
    show 0 < (mem ref).2.toNat ∧ (mem ref).2.toNat ≤ 12
    omega
  let v : Nat → BitVec 64 := fun j => [v23, v68, v113, v158, v203, v248, v293, v338, v383, v428, v473, v518].getD j 0#64
  let g := (mem (ref ^^^ 1#64)).1
  refine ⟨hn, ⟨spineAt mem (reflArity mem ref) g v, fun j => hi32 (kidsOf mem (reflArity mem ref) v j), rfl, ?_, ?_⟩,
    ⟨v584, ⟨_, _, hcall492⟩, ?_⟩, ⟨_, _, hcall508⟩⟩
  · intro j hj
    have hj12 : j < 12 := Nat.lt_of_lt_of_le hj hn.2
    match j, hj with
    | 0, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 0) hj he2 hn4 he5 hn7 hn8 rfl rfl
    | 1, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 1) hj he9 hn11 he12 hn14 hn15 rfl rfl
    | 2, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 2) hj he16 hn18 he19 hn21 hn22 rfl rfl
    | 3, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 3) hj he23 hn25 he26 hn28 hn29 rfl rfl
    | 4, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 4) hj he30 hn32 he33 hn35 hn36 rfl rfl
    | 5, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 5) hj he37 hn39 he40 hn42 hn43 rfl rfl
    | 6, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 6) hj he44 hn46 he47 hn49 hn50 rfl rfl
    | 7, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 7) hj he51 hn53 he54 hn56 hn57 rfl rfl
    | 8, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 8) hj he58 hn60 he61 hn63 hn64 rfl rfl
    | 9, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 9) hj he65 hn67 he68 hn70 hn71 rfl rfl
    | 10, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 10) hj he72 hn74 he75 hn77 hn78 rfl rfl
    | 11, hj =>
      exact pos_ok (n := reflArity mem ref) (j := 11) hj he79 hn81 he82 hn84 hn85 rfl rfl
    | j + 12, _ => omega
  · have hs : spineAt mem (reflArity mem ref) g v 12 = spineAt mem (reflArity mem ref) g v (reflArity mem ref) := by
      have := spineAt_stable mem (reflArity mem ref) g v (12 - reflArity mem ref)
      rwa [show reflArity mem ref + (12 - reflArity mem ref) = 12 by omega] at this
    rw [← hs]
    exact ⟨v561, v577, ⟨_, _, hcall470⟩, hn86, hn87, ⟨_, _, hcall485⟩, hn88⟩
  · obtain ⟨e0, e1, e2, e3⟩ := hn89
    exact hash256_of_words e0 e1 e2 e3

/-! ## What it says of the expressions -/

/-- **The goal the root checks is `former a₁ … aₙ`**, over the bundle's certified tables: the head is the constant the
header names at no universe levels, and each argument is a closed constructor normal form of the environment with the hash the
header names for its position. `hGoal` is what the root region establishes of the goal hash; it rules out a goal handle into the
level table. -/
theorem reflect_sound {H : Sponge64} {Q : Block64 → Prop} {env : Env} {opq : Hash256 → Expr} {Leaf : Block64 → Prop}
    {CallOk : SRec → Prop} {mem : Heap} {ref ret : BitVec 64} (hH : SpongeInjOn H Q)
    (hEnv : EnvLeafSound H Q env opq Leaf) (hL : LvlTableOk H Q mem (reflBundle mem ref))
    (hE : ExprTableOk H Q Leaf mem (reflBundle mem ref))
    (hOpen : ∀ a0 b p, Called CallOk 12#64 a0 b p → OpenEntrySpec mem a0 b p)
    (hGoal : ∃ e, HashOf H Q e (readHash4 mem ((mem ref).1 + 4#64)))
    (h : ReflectSpec CallOk mem ref ret) :
    ∃ args : List Expr, args.length = reflArity mem ref ∧
      HashOf H Q (Expr.mkApps (.const (reflFormer mem ref) []) args) (readHash4 mem ((mem ref).1 + 4#64)) ∧
      (∀ i (hi : i < args.length), isCtorNF env args[i] = true ∧ HashOf H Q args[i] (reflArg mem ref i)) ∧
      Called CallOk 0#64 (mem ref).1 1#64 ret := by
  obtain ⟨_, ⟨c, x, hc0, hpos, ⟨hd, hl, oh, th, ch, ol, tl⟩⟩, ⟨g, og, hgh⟩, hroot⟩ := h
  -- halves of a word are handles without the level flag
  have hiLo : ∀ w : BitVec 64, hi32 (lo32 w) = 0#64 := fun w => by
    apply BitVec.eq_of_toNat_eq
    show ((lo32 w) >>> 32).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (lo32_bound w)
  have hiHi : ∀ w : BitVec 64, hi32 (hi32 w) = 0#64 := fun w => by
    apply BitVec.eq_of_toNat_eq
    show ((hi32 w) >>> 32).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (hi32_bound w)
  have app : ∀ {i f y : BitVec 64}, hi32 i = 0#64 → AppAt CallOk mem ref i f y →
      hi32 f = 0#64 ∧ hi32 y = 0#64 ∧ exprAt opq mem (reflBundle mem ref) i.toNat =
        .app (exprAt opq mem (reflBundle mem ref) f.toNat) (exprAt opq mem (reflBundle mem ref) y.toNat) := by
    rintro i f y h0 ⟨p, hc, ht, rfl, rfl⟩
    obtain ⟨hi, hD, _, _⟩ := openExpr hEnv hL hE (hOpen _ _ _ hc) h0
    have hT : exprT mem (reflBundle mem ref) i.toNat = 4 := by
      simp only [exprT, hD]; exact congrArg BitVec.toNat ht
    obtain ⟨c1, c2⟩ := (exprTable_children hE hi).1 (Or.inl hT)
    refine ⟨hiLo _, hiHi _, ?_⟩
    rw [exprAt_app hT c1 c2]; simp only [exprC1, exprC2, hD]; rfl
  have normal : ∀ {i : BitVec 64} {h : Hash256}, hi32 i = 0#64 → NormalAt CallOk mem ref i h →
      isCtorNF env (exprAt opq mem (reflBundle mem ref) i.toNat) = true ∧
        HashOf H Q (exprAt opq mem (reflBundle mem ref) i.toNat) h := by
    rintro i h h0 ⟨p, hc, hnf, rfl⟩
    obtain ⟨_, _, _, hd⟩ := openExpr hEnv hL hE (hOpen _ _ _ hc) h0
    exact ⟨hd.nf (by simp only [eNf, hnf]; decide), hd.hash⟩
  -- the goal handle is an expression handle: a level's hash is not an expression's
  have hgoal0 : hi32 (c 0) = 0#64 := by
    rw [hc0]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨hlt, hp⟩ := (hOpen _ _ _ og).2.2 hne
    have hrow := hL _ hlt
    rw [bv64_ofNat_toNat, ← hp] at hrow
    obtain ⟨e', he'⟩ := hGoal
    rw [← hgh] at he'
    obtain ⟨w, w2, w3, w4, w5, w6, w7, _, hq, hh⟩ := he'.node
    have bad : ∀ {t : BitVec 64} {y : Hash256}, LvlNode H Q t y (readHash4 mem (g + 2#64)) → False := by
      intro t y hy
      have hdom : domExprNode = domLvlNode := (block64_eq (hH _ _ hq hy.1 (hh.symm.trans hy.2))).1
      exact absurd hdom (by decide)
    cases hrow with
    | zero _ _ _ node => exact bad node
    | succ _ _ _ _ _ _ _ node => exact bad node
    | bin _ _ _ _ _ _ _ _ _ _ _ _ _ node => exact bad node
    | param _ _ node => exact bad node
    | nil _ _ _ node => exact bad node
    | cons _ _ _ _ _ _ _ _ _ _ _ _ node => exact bad node
  have hc32 : ∀ j, j ≤ reflArity mem ref → hi32 (c j) = 0#64
    | 0, _ => hgoal0
    | j + 1, hj => by obtain ⟨_, _, _, hf, _⟩ := (hpos j hj).1; rw [hf]; exact hiLo _
  -- the constant under the arguments
  have hh0 := hc32 _ (Nat.le_refl _)
  obtain ⟨_, hhD, _, _⟩ := openExpr hEnv hL hE (hOpen _ _ _ oh) hh0
  have hhead : exprAt opq mem (reflBundle mem ref) (c (reflArity mem ref)).toNat = .const (reflFormer mem ref) [] := by
    have hT : exprT mem (reflBundle mem ref) (c (reflArity mem ref)).toNat = 3 := by
      simp only [exprT, hhD]; exact congrArg BitVec.toNat th
    rw [exprAt_const hT]
    simp only [exprX, hhD]
    obtain ⟨_, hlp⟩ := openLvl (hOpen _ _ _ ol) (hi32_bound _)
    have : lvlsAt mem (reflBundle mem ref) (hi32 (mem (hd ^^^ 1#64)).2).toNat = [] := by
      apply lvlsAt_nil
      simp only [lvlTag', bv64_ofNat_toNat, ← hlp, tl]; rfl
    show Expr.const (mem hd).2.toNat (lvlsAt mem (reflBundle mem ref) (hi32 (mem (hd ^^^ 1#64)).2).toNat) = _
    rw [this, ch]
  -- the arguments under each position, from the constant outwards
  have spine : ∀ m j, j + m = reflArity mem ref → ∃ args : List Expr, args.length = m ∧
      exprAt opq mem (reflBundle mem ref) (c j).toNat = Expr.mkApps (.const (reflFormer mem ref) []) args ∧
      ∀ i (hi : i < args.length), isCtorNF env args[i] = true ∧ HashOf H Q args[i] (reflArg mem ref i) := by
    intro m
    induction m with
    | zero => intro j hj; obtain rfl : j = _ := hj; exact ⟨[], rfl, hhead, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro j hj
      obtain ⟨args, hlen, heq, hargs⟩ := ih (j + 1) (by omega)
      obtain ⟨happ, hnorm⟩ := hpos j (by omega)
      obtain ⟨_, hx0, e⟩ := app (hc32 j (by omega)) happ
      refine ⟨args ++ [exprAt opq mem (reflBundle mem ref) (x j).toNat], by simp [hlen], by rw [e, heq, mkApps_append]; rfl,
        fun i hi => ?_⟩
      by_cases h : i < args.length
      · rw [List.getElem_append_left h]; exact hargs i h
      · have hi' : i = m := by simp at hi; omega
        subst hi'
        rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
        show _ ∧ HashOf H Q _ (reflSlot mem ref (reflArity mem ref - 1 - i))
        rw [show reflArity mem ref - 1 - i = j by omega]
        exact normal hx0 hnorm
  obtain ⟨args, hlen, heq, hargs⟩ := spine _ 0 (Nat.zero_add _)
  obtain ⟨_, _, _, hgd⟩ := openExpr hEnv hL hE (hOpen _ _ _ og) (hc0 ▸ hgoal0)
  refine ⟨args, hlen, ?_, hargs, hroot⟩
  have := hgd.hash
  rwa [← hc0, heq, hgh] at this

/-! ## What cannot stand in an argument -/

/-- `s` is `e` or occurs in it. -/
inductive PartOf : Expr → Expr → Prop
  | refl (e : Expr) : PartOf e e
  | fn {s f : Expr} (a : Expr) : PartOf s f → PartOf s (.app f a)
  | arg {s a : Expr} (f : Expr) : PartOf s a → PartOf s (.app f a)
  | lamTy {s t : Expr} (b : Expr) : PartOf s t → PartOf s (.lam t b)
  | lamBody {s b : Expr} (t : Expr) : PartOf s b → PartOf s (.lam t b)
  | piTy {s t : Expr} (b : Expr) : PartOf s t → PartOf s (.forallE t b)
  | piBody {s b : Expr} (t : Expr) : PartOf s b → PartOf s (.forallE t b)
  | letTy {s t : Expr} (v b : Expr) : PartOf s t → PartOf s (.letE t v b)
  | letVal {s v : Expr} (t b : Expr) : PartOf s v → PartOf s (.letE t v b)
  | letBody {s b : Expr} (t v : Expr) : PartOf s b → PartOf s (.letE t v b)
  | proj {s e : Expr} (n i : Nat) : PartOf s e → PartOf s (.proj n i e)

theorem isCtorNF_part {env : Env} {s e : Expr} (h : PartOf s e) : isCtorNF env e = true → isCtorNF env s = true := by
  induction h with
  | refl => exact id
  | fn _ _ ih => intro h; simp only [isCtorNF, Bool.and_eq_true] at h; exact ih h.1
  | arg _ _ ih => intro h; simp only [isCtorNF, Bool.and_eq_true] at h; exact ih h.2
  | _ => intro h; simp [isCtorNF] at h

/-- **A closed constructor normal form has nothing to compute in it.** No part of it is a `β`-redex, a function, a `let`, a
variable, a projection, or a constant that is not a constructor of the environment, such as a definition. -/
theorem isCtorNF_parts {env : Env} {e s : Expr} (h : isCtorNF env e = true) (hs : PartOf s e) :
    (∀ t b a, s ≠ .app (.lam t b) a) ∧ (∀ t b, s ≠ .lam t b) ∧ (∀ t v b, s ≠ .letE t v b) ∧ (∀ i, s ≠ .bvar i) ∧
      (∀ i, s ≠ .fvar i) ∧ (∀ n i x, s ≠ .proj n i x) ∧
      (∀ c us, s = .const c us → us = [] ∧ ∃ d ind i np nf, env.find? c = some d ∧ d.kind = .ctor ind i np nf) := by
  have hn := isCtorNF_part hs h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t b a rfl; simp [isCtorNF] at hn
  · rintro t b rfl; simp [isCtorNF] at hn
  · rintro t v b rfl; simp [isCtorNF] at hn
  · rintro i rfl; simp [isCtorNF] at hn
  · rintro i rfl; simp [isCtorNF] at hn
  · rintro n i x rfl; simp [isCtorNF] at hn
  · rintro c us rfl
    cases us with
    | cons u us => simp [isCtorNF] at hn
    | nil =>
      refine ⟨rfl, ?_⟩
      simp only [isCtorNF, isCtorConst] at hn
      split at hn
      · rename_i hf; exact ⟨_, _, _, _, _, hf, rfl⟩
      · cases hn

/-! ## The goal's hash from the arguments' -/

/-- The block of the head constant `c` at no universe levels, when it is not a constructor. -/
def formerBlock (H : Sponge64) (c : Nat) : Block64 :=
  let l := lvlListHash H []
  (domExprNode, 3#64, BitVec.ofNat 64 c, 0#64, l.1, l.2.1, l.2.2.1, l.2.2.2)

/-- The block of an application whose children's hashes pair to `p`. -/
def appBlock (p : Hash256) : Block64 := (domExprNode, 4#64, p.1, p.2.1, p.2.2.1, p.2.2.2, 0#64, 0#64)

/-- The hash of an application spine from the hash of its head and those of its arguments. -/
def spineHash (H : Sponge64) : Hash256 → List Hash256 → Hash256
  | h, [] => h
  | h, a :: as => spineHash H (H (appBlock (hashPair H h a))) as

def spineBlocks (H : Sponge64) : Hash256 → List Hash256 → List Block64
  | _, [] => []
  | h, a :: as => hashPairBlock h a :: appBlock (hashPair H h a) :: spineBlocks H (H (appBlock (hashPair H h a))) as

/-- The hash of `former a₁ … aₙ` from the hashes of the arguments. -/
def reflGoalHash (H : Sponge64) (former : Nat) (args : List Hash256) : Hash256 :=
  spineHash H (H (formerBlock H former)) args

/-- The blocks hashed in computing `reflGoalHash`. -/
def reflGoalBlocks (H : Sponge64) (former : Nat) (args : List Hash256) : List Block64 :=
  lvlListHashBlocks H [] ++ formerBlock H former :: spineBlocks H (H (formerBlock H former)) args

/-- An expression with the hash of a spine is a spine. -/
theorem spine_of_spineHash {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) :
    ∀ (ds : List Hash256) (h : Hash256) (e : Expr), (∀ b ∈ spineBlocks H h ds, Q b) → HashOf H Q e (spineHash H h ds) →
      ∃ (f : Expr) (as : List Expr), e = Expr.mkApps f as ∧ HashOf H Q f h ∧ as.length = ds.length ∧
        ∀ i (hi : i < as.length) (hd : i < ds.length), HashOf H Q as[i] ds[i]
  | [], _, e, _, he => ⟨e, [], rfl, he, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | d :: ds, h, e, hq, he => by
    obtain ⟨f, as, rfl, hf, hlen, has⟩ := spine_of_spineHash hH ds _ e
      (fun b hb => hq b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) he
    have hnode : ExprNode H Q 4 4#64 (hashPair H h d).1 (hashPair H h d).2.1 (hashPair H h d).2.2.1 (hashPair H h d).2.2.2
        0#64 0#64 (H (appBlock (hashPair H h d))) :=
      ⟨by decide, hq _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    have ht : exprTag f = 4 := by
      obtain ⟨_, _, _, _, _, _, _, n⟩ := hf.node
      exact (n.inj hH hnode).1
    cases f <;> try (simp [exprTag] at ht; done)
    rename_i f a
    obtain ⟨_, _, _, h1, h2, hp, n⟩ := hf
    obtain ⟨_, c0, c1, c2, c3, _, _⟩ := n.inj hH hnode
    obtain ⟨rfl, rfl⟩ := hH.hashPair_inj hp (hq _ List.mem_cons_self) (hash256_of_words c0 c1 c2 c3)
    refine ⟨f, a :: as, rfl, h1, by simp [hlen], fun i hi hd => ?_⟩
    cases i with
    | zero => exact h2
    | succ i => exact has i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hd)

/-- **A goal `f b₁ … bₘ` with the hash computed from `former` and `ds` is `former` applied to as many arguments, with those
hashes**, where `H` is injective on `Q`. -/
theorem spine_of_goalHash {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {former : Nat} (hf : former < 2 ^ 64)
    {ds : List Hash256} (hq : ∀ b ∈ reflGoalBlocks H former ds, Q b) {f : Nat} {args : List Expr}
    (he : HashOf H Q (Expr.mkApps (.const f []) args) (reflGoalHash H former ds)) :
    f = former ∧ args.length = ds.length ∧
      ∀ i (hi : i < args.length) (hd : i < ds.length), HashOf H Q args[i] ds[i] := by
  obtain ⟨g, as, e, hg, hlen, has⟩ := spine_of_spineHash hH ds _ _
    (fun b hb => hq b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))) he
  have hc : HashOf H Q (.const former []) (H (formerBlock H former)) :=
    ⟨hf, 3#64, 0#64, lvlListHash H [], ⟨rfl, fun x hx => hq x (List.mem_append_left _ hx), fun _ h => nomatch h⟩,
      by decide, hq _ (List.mem_append_right _ List.mem_cons_self), rfl⟩
  obtain rfl := hg.inj hH hc
  have e := congrArg Expr.getAppFnArgs e
  rw [ProofCompiler.getAppFnArgs_mkApps_const, ProofCompiler.getAppFnArgs_mkApps_const] at e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  exact ⟨(Expr.const.inj e1).1, hlen, has⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlReflectSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.reflect_sound
  PanZk.ZkLean.SemVmBookSound.isCtorNF_parts
  PanZk.ZkLean.SemVmBookSound.spine_of_goalHash

import PanZk.ZkLean.ZkLeanExprTable

/-!
# `PanZk.ZkLean.ZkLeanRegionsReflect`: `R_15` (`reflect_upgrade`)

The region applies the command to four action codes, reads four constructor constants for them, and
checks that the expression table holds the application of a fifth constructor to those four, that the
certified goal is `floor` applied to it, and that the root region accepts that goal.
`reflect_sound` states this of the expressions the table denotes: the goal is
`floor (mk aS aE aN aX)`, with `mk aS aE aN aX` a closed constructor normal form of the environment.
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
set_option maxHeartbeats 800000

/-- The action codes the command selects, `(aS, aE, aN, aX)`: under mode `1` the third code `4` becomes
`3` and the fourth is `0`; under mode `0` they are the command's bytes. -/
def upgradeActs (cmd : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  ((cmd >>> 8) &&& 0xFF#64, (cmd >>> 16) &&& 0xFF#64,
    if cmd &&& 0xFF#64 = 1#64 then (if (cmd >>> 24) &&& 0xFF#64 = 4#64 then 3#64 else (cmd >>> 24) &&& 0xFF#64)
      else (cmd >>> 24) &&& 0xFF#64,
    if cmd &&& 0xFF#64 = 1#64 then 0#64 else (cmd >>> 32) &&& 0xFF#64)

/-- The constructor constant of an action code, from the header's table at `ref + 2`. -/
def actCtor (mem : Heap) (ref act : BitVec 64) : BitVec 64 :=
  if act = 0#64 then (mem (ref + 2#64)).2
  else if act = 1#64 then (mem (ref + 2#64 ^^^ 1#64)).1
  else if act = 2#64 then (mem (ref + 2#64 ^^^ 1#64)).2
  else if act = 3#64 then (mem (ref + 4#64)).1 else (mem (ref + 4#64)).2

/-- The bundle of the certificate that the reflection header at `ref` names. -/
abbrev reflBundle (mem : Heap) (ref : BitVec 64) : BitVec 64 := (mem ((mem ref).1 + 2#64 ^^^ 1#64)).2

section Spec
variable (CallOk : SRec → Prop) (mem : Heap) (ref : BitVec 64)

/-- Handle `i` opened to an application of handles `f` and `x`. -/
def AppAt (i f x : BitVec 64) : Prop :=
  ∃ p, Called CallOk 12#64 i (reflBundle mem ref) p ∧ eTag (mem p).1 = 4#64 ∧
    f = lo32 (mem (p ^^^ 1#64)).1 ∧ x = hi32 (mem (p ^^^ 1#64)).1

/-- Handle `i` opened to the constant `c`, marked as a constructor normal form. -/
def CtorAt (i c : BitVec 64) : Prop :=
  ∃ p, Called CallOk 12#64 i (reflBundle mem ref) p ∧ eTag (mem p).1 = 3#64 ∧ eNf (mem p).1 = 1#64 ∧ (mem p).2 = c

/-- What `R_15` checks. -/
def ReflectSpec (cmd ret : BitVec 64) : Prop :=
  let acts := upgradeActs cmd
  (cmd &&& 0xFF#64 = 0#64 ∨ cmd &&& 0xFF#64 = 1#64) ∧
  (acts.1.toNat < 5 ∧ acts.2.1.toNat < 5 ∧ acts.2.2.1.toNat < 5 ∧ acts.2.2.2.toNat < 5) ∧
  (∃ a3 a2 a1 mk s e n x : BitVec 64,
    AppAt CallOk mem ref (mem ref).2 a3 x ∧ AppAt CallOk mem ref a3 a2 n ∧ AppAt CallOk mem ref a2 a1 e ∧
    AppAt CallOk mem ref a1 mk s ∧ CtorAt CallOk mem ref mk (mem (ref + 2#64)).1 ∧
    CtorAt CallOk mem ref s (actCtor mem ref acts.1) ∧ CtorAt CallOk mem ref e (actCtor mem ref acts.2.1) ∧
    CtorAt CallOk mem ref n (actCtor mem ref acts.2.2.1) ∧ CtorAt CallOk mem ref x (actCtor mem ref acts.2.2.2)) ∧
  (∃ g h hl, Called CallOk 12#64 (mem (ref ^^^ 1#64)).1 (reflBundle mem ref) g ∧ eTag (mem g).1 = 4#64 ∧
    hi32 (mem (g ^^^ 1#64)).1 = (mem ref).2 ∧
    Called CallOk 12#64 (lo32 (mem (g ^^^ 1#64)).1) (reflBundle mem ref) h ∧ eTag (mem h).1 = 3#64 ∧
    (mem h).2 = (mem (ref ^^^ 1#64)).2 ∧
    Called CallOk 12#64 (lvlArg (hi32 (mem (h ^^^ 1#64)).2)) (reflBundle mem ref) hl ∧ recTag mem hl = 5#64 ∧
    readHash4 mem (g + 2#64) = readHash4 mem ((mem ref).1 + 4#64)) ∧
  Called CallOk 0#64 (mem ref).1 1#64 ret

end Spec

theorem zlReflectUpgradeSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop) (ref cmd fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlReflectUpgradeSrc ref cmd fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlReflectUpgradeSrc ref cmd fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    ReflectSpec CallOk mem ref cmd (evalSrc zlReflectUpgradeSrc ref cmd fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlReflectUpgradeSrc (by decide +kernel) mem sponge CallOk ref cmd fuelIn rs
    (fun ret => ReflectSpec CallOk mem ref cmd ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  refine ⟨hn1, ⟨hn2, hn3, hn4, hn5⟩, ⟨_, _, _, _, _, _, _, _,
    ⟨v118, ⟨_, _, hcall109⟩, hn6, rfl, rfl⟩, ⟨v137, ⟨_, _, hcall128⟩, hn9, rfl, rfl⟩,
    ⟨v149, ⟨_, _, hcall138⟩, hn10, rfl, rfl⟩, ⟨v161, ⟨_, _, hcall148⟩, hn11, rfl, rfl⟩,
    ⟨v173, ⟨_, _, hcall158⟩, hn12, hn13, hn14⟩, ⟨v188, ⟨_, _, hcall173⟩, hn15, hn16, hn17⟩,
    ⟨v203, ⟨_, _, hcall188⟩, hn18, hn19, hn20⟩, ⟨v218, ⟨_, _, hcall203⟩, hn21, hn22, hn23⟩,
    ⟨v233, ⟨_, _, hcall218⟩, hn24, hn25, hn26⟩⟩,
    ⟨v248, v262, v278, ⟨_, _, hcall233⟩, hn27, hn28, ⟨_, _, hcall246⟩, hn29, hn30, ⟨_, _, hcall261⟩, hn31, ?_⟩,
    ⟨_, _, hcall283⟩⟩
  obtain ⟨e0, e1, e2, e3⟩ := hn32
  exact hash256_of_words e0 e1 e2 e3

/-! ## What it says of the expressions -/

/-- `Code.mk aS aE aN aX` as the table spells it. -/
def codeTerm (mk s e n x : Nat) : Expr :=
  .app (.app (.app (.app (.const mk []) (.const s [])) (.const e [])) (.const n [])) (.const x [])

/-- **The goal the root checks is `floor (mk aS aE aN aX)`**, over the bundle's certified tables: the
command's action codes determine the four argument constructors, and the code term is a closed
constructor normal form of the environment. `hGoal` is what the root region establishes of the
goal hash; it rules out a goal handle into the level table. -/
theorem reflect_sound {H : Sponge64} {Q : Block64 → Prop} {env : Env} {opq : Hash256 → Expr} {Leaf : Block64 → Prop}
    {CallOk : SRec → Prop} {mem : Heap} {ref cmd ret : BitVec 64} (hH : SpongeInjOn H Q)
    (hEnv : EnvLeafSound H Q env opq Leaf) (hL : LvlTableOk H Q mem (reflBundle mem ref))
    (hE : ExprTableOk H Q Leaf mem (reflBundle mem ref))
    (hOpen : ∀ a0 b p, Called CallOk 12#64 a0 b p → OpenEntrySpec mem a0 b p)
    (hGoal : ∃ e, HashOf H Q e (readHash4 mem ((mem ref).1 + 4#64)))
    (h : ReflectSpec CallOk mem ref cmd ret) :
    let acts := upgradeActs cmd
    let code := codeTerm (mem (ref + 2#64)).1.toNat (actCtor mem ref acts.1).toNat (actCtor mem ref acts.2.1).toNat
      (actCtor mem ref acts.2.2.1).toNat (actCtor mem ref acts.2.2.2).toNat
    HashOf H Q (.app (.const (mem (ref ^^^ 1#64)).2.toNat []) code) (readHash4 mem ((mem ref).1 + 4#64)) ∧
    isCtorNF env code = true ∧ Called CallOk 0#64 (mem ref).1 1#64 ret := by
  intro acts code
  obtain ⟨_, _, ⟨a3, a2, a1, mk, s, e, n, x, h3, h2, h1, h0, hmk, hs, he, hn, hx⟩,
    ⟨g, hd, hl, og, tg, gk, oh, th, ch, ol, tl, hgh⟩, hroot⟩ := h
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
  have leaf : ∀ {i c : BitVec 64}, hi32 i = 0#64 → CtorAt CallOk mem ref i c →
      exprAt opq mem (reflBundle mem ref) i.toNat = .const c.toNat [] ∧ isCtorNF env (.const c.toNat []) = true := by
    rintro i c h0 ⟨p, hc, ht, hnf, rfl⟩
    obtain ⟨hi, hD, _, hd⟩ := openExpr hEnv hL hE (hOpen _ _ _ hc) h0
    have hT : exprT mem (reflBundle mem ref) i.toNat = 3 := by
      simp only [exprT, hD]; exact congrArg BitVec.toNat ht
    have hN := hd.nf (by rw [hnf]; decide)
    rw [exprAt_const hT] at hN ⊢
    cases hus : lvlsAt mem (reflBundle mem ref) (exprX mem (reflBundle mem ref) i.toNat) with
    | nil => rw [hus] at hN; simp only [exprD, hD] at hN ⊢; exact ⟨rfl, hN⟩
    | cons u us => rw [hus] at hN; simp [isCtorNF] at hN
  have hcode0 : hi32 (mem ref).2 = 0#64 := by rw [← gk]; exact hiHi _
  obtain ⟨z3, zx, e3⟩ := app hcode0 h3
  obtain ⟨z2, zn, e2⟩ := app z3 h2
  obtain ⟨z1, ze, e1⟩ := app z2 h1
  obtain ⟨zm, zs, e0⟩ := app z1 h0
  obtain ⟨m1, m2⟩ := leaf zm hmk
  obtain ⟨s1, s2⟩ := leaf zs hs
  obtain ⟨t1, t2⟩ := leaf ze he
  obtain ⟨n1, n2⟩ := leaf zn hn
  obtain ⟨x1, x2⟩ := leaf zx hx
  have hcode : exprAt opq mem (reflBundle mem ref) (mem ref).2.toNat = code := by
    rw [e3, e2, e1, e0, m1, s1, t1, n1, x1]; rfl
  -- the goal handle is an expression handle: a level's hash is not an expression's
  have hgoal0 : hi32 (mem (ref ^^^ 1#64)).1 = 0#64 := by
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
  obtain ⟨hgi, hgD, _, hgd⟩ := openExpr hEnv hL hE (hOpen _ _ _ og) hgoal0
  obtain ⟨_, _, eg⟩ := app hgoal0 ⟨g, og, tg, rfl, rfl⟩
  obtain ⟨hhi, hhD, _, _⟩ := openExpr hEnv hL hE (hOpen _ _ _ oh) (hiLo _)
  have hT : exprT mem (reflBundle mem ref) (lo32 (mem (g ^^^ 1#64)).1).toNat = 3 := by
    simp only [exprT, hhD]; exact congrArg BitVec.toNat th
  have hhead : exprAt opq mem (reflBundle mem ref) (lo32 (mem (g ^^^ 1#64)).1).toNat =
      .const (mem (ref ^^^ 1#64)).2.toNat [] := by
    rw [exprAt_const hT]
    simp only [exprX, hhD]
    obtain ⟨_, hlp⟩ := openLvl (hOpen _ _ _ ol) (hi32_bound _)
    have : lvlsAt mem (reflBundle mem ref) (hi32 (mem (hd ^^^ 1#64)).2).toNat = [] := by
      apply lvlsAt_nil
      simp only [lvlTag', bv64_ofNat_toNat, ← hlp, tl]; rfl
    show Expr.const (mem hd).2.toNat (lvlsAt mem (reflBundle mem ref) (hi32 (mem (hd ^^^ 1#64)).2).toNat) = _
    rw [this, ch]
  refine ⟨?_, ?_, hroot⟩
  · have := hgd.hash
    rw [eg, hhead, gk, hcode, hgh] at this
    exact this
  · simp only [code, codeTerm, isCtorNF, Bool.and_eq_true]
    exact ⟨⟨⟨⟨m2, s2⟩, t2⟩, n2⟩, x2⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlReflectUpgradeSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.reflect_sound

import PanZk.ZkLean.ZkLeanRegionsExpr

/-!
# `PanZk.ZkLean.ZkLeanRegionsCite`: `R_8` (`check_cite_and_ctx`)

Eight rows. Three cite the environment (the type of a constant, the unfolding of a definition, a
recursor rule; only the first at a universe list other than the constant's own), one imports a hypothesis from a bus port, two build a local context and two look a
variable up in one. `CiteCtxRow` says, row by row, what an accepting run checked; the record the
region returns is the row's own claim.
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

/-- `R_2` opened the port root of the bundle at the hash of `leaf`. -/
def PortLeaf (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (b : BitVec 64)
    (leaf : Block64) : Prop :=
  Q leaf ∧ ∃ elPtr reqPtr idx path ret : BitVec 64, readHash4 mem elPtr = H leaf ∧
    readHash4 mem reqPtr = (((mem (b + 10#64)).1 >>> 32) &&& 0xFF#64 ||| idx <<< 16, path, b + 8#64, 0#64) ∧
    Called CallOk 2#64 elPtr reqPtr ret

/-- The hash of an entry record. -/
abbrev entHash (mem : Heap) (p : BitVec 64) : Hash256 := readHash4 mem (p + 2#64)

section Rows
variable (H : Sponge64) (Q : Block64 → Prop) (CallOk : SRec → Prop) (mem : Heap) (adv b : BitVec 64)

/-- The universe list a citation is authenticated at: the constant's own, or a closed list that
`R_16` related to it. -/
def CiteLevels (ul eff : BitVec 64) : Prop :=
  ((mem adv).1 >>> 16 = 0#64 ∧ eff = ul) ∨
  ((mem adv).1 >>> 16 ≠ 0#64 ∧ eff = (mem adv).1 >>> 16 - 1#64 ∧ hi32 eff = 0#64 ∧
    ∃ q, Called CallOk 16#64 (packW ul eff) b q)

/-- The hash `rh` that the environment leaf must carry for the cited body at `eb`: its own hash, its
hash paired with that of the universe list, or that of a source which an instantiation fact takes
to it. -/
def CiteBody (ul el eb : BitVec 64) (rh : Hash256) : Prop :=
  ((mem (adv + 2#64)).2 = 0#64 ∧ recVal mem el = 0#64 ∧ rh = entHash mem eb) ∨
  ((mem (adv + 2#64)).2 = 0#64 ∧ recVal mem el ≠ 0#64 ∧
    Q (hashPairBlock (entHash mem el) (entHash mem eb)) ∧ rh = hashPair H (entHash mem el) (entHash mem eb)) ∨
  ((mem (adv + 2#64)).2 ≠ 0#64 ∧ (mem adv).1 >>> 16 = 0#64 ∧
    ∃ p ps, PremAt mem CallOk adv b (mem (adv + 2#64)).2 p ∧ IsOp (readHash4 mem p) 3#64 0#64 ∧
      factC (readHash4 mem p) = ul ∧ factB (readHash4 mem p) = factB (rowFact mem adv) ∧
      OpenAt CallOk b (factA (readHash4 mem p)) ps ∧ entHash mem ps = rh)

/-- What the three citation rows share: `a = const c us` with closed `us` of fewer than 256 levels, the
cited body, and the leaf's hash. -/
structure CiteCommon (ea el eb : BitVec 64) (rh : Hash256) : Prop where
  openA : OpenAt CallOk b (factA (rowFact mem adv)) ea
  isConst : entTag (readHash4 mem ea) = 3#64
  levels : ∃ eff, CiteLevels CallOk mem adv b (entD2 (readHash4 mem ea)) eff ∧ OpenLvlAt CallOk b eff el
  closed : recHp mem el = 0#64
  few : (recVal mem el).toNat < 256
  openB : OpenAt CallOk b (factB (rowFact mem adv)) eb
  body : CiteBody H Q CallOk mem adv b (entD2 (readHash4 mem ea)) el eb rh

/-- The rows of `R_8`. -/
inductive CiteCtxRow : Prop where
  /-- `0`: the type of a constant. -/
  | typing (ea el eb : BitVec 64) (rh : Hash256) (cls : factCls (rowFact mem adv) = 8#64)
      (g : factG (rowFact mem adv) = emptyCtxSentinel) (common : CiteCommon H Q CallOk mem adv b ea el eb rh)
      (leaf : EnvLeaf H Q CallOk mem b (domEnvLeaf, 0#64, (mem ea).2,
        recVal mem el ||| (((mem adv).1 >>> 8) &&& 0xFF#64) <<< 8, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2))
  /-- `1`: the unfolding of a definition. -/
  | delta (ea el eb : BitVec 64) (rh : Hash256) (cls : factCls (rowFact mem adv) = 7#64)
      (own : (mem adv).1 >>> 16 = 0#64)
      (g : factG (rowFact mem adv) = emptyCtxSentinel) (common : CiteCommon H Q CallOk mem adv b ea el eb rh)
      (leaf : EnvLeaf H Q CallOk mem b (domEnvLeaf, 1#64, (mem ea).2,
        recVal mem el ||| (((mem adv).1 >>> 8) &&& 0xFF#64) <<< 8, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2))
  /-- `2`: a recursor rule; the leaf also fixes the constructor and the four arities. -/
  | schema (ea el eb ec : BitVec 64) (rh sch : Hash256) (cls : factCls (rowFact mem adv) = 6#64)
      (own : (mem adv).1 >>> 16 = 0#64)
      (common : CiteCommon H Q CallOk mem adv b ea el eb rh)
      (openC : OpenAt CallOk b (factC (rowFact mem adv)) ec) (ctor : entTag (readHash4 mem ec) = 3#64)
      (schQ : Q ((rowFact mem adv).2.2.2, factN3 (rowFact mem adv), (mem ec).2, recVal mem el,
        rh.1, rh.2.1, rh.2.2.1, rh.2.2.2))
      (schH : sch = H ((rowFact mem adv).2.2.2, factN3 (rowFact mem adv), (mem ec).2, recVal mem el,
        rh.1, rh.2.1, rh.2.2.1, rh.2.2.2))
      (leaf : EnvLeaf H Q CallOk mem b (domEnvLeaf, 2#64, (mem ea).2, (mem ec).2,
        sch.1, sch.2.1, sch.2.2.1, sch.2.2.2))
  /-- `3`: a hypothesis imported from port `slot`: the port's own variable, at the port's proposition. -/
  | imported (ea eb : BitVec 64) (schema slot : BitVec 64) (cls : factCls (rowFact mem adv) = 1#64)
      (g : factG (rowFact mem adv) = emptyCtxSentinel)
      (openA : OpenAt CallOk b (factA (rowFact mem adv)) ea) (isFVar : entTag (readHash4 mem ea) = 1#64)
      (var : (mem ea).2 = importFVarBase + slot) (openB : OpenAt CallOk b (factB (rowFact mem adv)) eb)
      (leaf : PortLeaf H Q CallOk mem b (domDrgLinkB, 1#64 ||| slot <<< 1, schema,
        (entHash mem eb).1, (entHash mem eb).2.1, (entHash mem eb).2.2.1, (entHash mem eb).2.2.2, 0#64))
  /-- `4`: the empty context. -/
  | ctxNil (cls : factCls (rowFact mem adv) = 2#64) (n3 : factN3 (rowFact mem adv) = 0#64)
      (bound : factHi (rowFact mem adv) = 0#64)
  /-- `5`: a context extended by a variable above every variable in it. -/
  | ctxDecl (p : BitVec 64) (cls : factCls (rowFact mem adv) = 2#64)
      (n3 : factN3 (rowFact mem adv) = 1#64 ∨ factN3 (rowFact mem adv) = 2#64)
      (prem : PremAt mem CallOk adv b (mem (adv + 2#64)).2 p) (pcls : factCls (readHash4 mem p) = 2#64)
      (g : factG (rowFact mem adv) = factC (readHash4 mem p))
      (above : (factHi (readHash4 mem p)).toNat ≤ (factLo (rowFact mem adv)).toNat)
      (local' : (factLo (rowFact mem adv)).toNat < importFVarBase.toNat)
      (bound : factHi (rowFact mem adv) = factLo (rowFact mem adv) + 1#64)
  /-- `6`: the newest variable of a context. -/
  | memHere (p : BitVec 64) (cls : factCls (rowFact mem adv) = 3#64)
      (prem : PremAt mem CallOk adv b (mem (adv + 2#64)).2 p) (pcls : factCls (readHash4 mem p) = 2#64)
      (g : factG (rowFact mem adv) = factC (readHash4 mem p)) (pn3 : factN3 (readHash4 mem p) ≠ 0#64)
      (x : factLo (rowFact mem adv) = factLo (readHash4 mem p))
      (kind : factHi (rowFact mem adv) = factN3 (readHash4 mem p))
      (a : factA (rowFact mem adv) = factA (readHash4 mem p)) (b' : factB (rowFact mem adv) = factB (readHash4 mem p))
  /-- `7`: an older variable of a context. -/
  | memThere (p q : BitVec 64) (cls : factCls (rowFact mem adv) = 3#64)
      (prem : PremAt mem CallOk adv b (mem (adv + 2#64)).2 p) (pcls : factCls (readHash4 mem p) = 2#64)
      (g : factG (rowFact mem adv) = factC (readHash4 mem p)) (pn3 : factN3 (readHash4 mem p) ≠ 0#64)
      (x : factLo (rowFact mem adv) ≠ factLo (readHash4 mem p))
      (prem2 : PremAt mem CallOk adv b (mem (adv + 2#64 ^^^ 1#64)).1 q) (qcls : factCls (readHash4 mem q) = 3#64)
      (qg : factG (readHash4 mem q) = factG (readHash4 mem p))
      (ab : (rowFact mem adv).2.2.1 = (readHash4 mem q).2.2.1) (xk : (rowFact mem adv).2.2.2 = (readHash4 mem q).2.2.2)

end Rows

set_option hygiene false in
/-- The common part of the three citation rows, from the word facts of the region's evaluation. -/
local macro "cite_common" : tactic => `(tactic|
  (have hCommon : CiteCommon H Q CallOk mem adv b v88 v118 v131 (readHash4 mem (mem (adv + 4#64 ^^^ 1#64)).1) := by
    refine ⟨⟨_, _, he4⟩, hn6, ?_, hn16, hn17, ⟨_, _, he12⟩, ?_⟩
    · by_cases hz : (mem adv).1 >>> 16 = 0#64
      · zl_fire [hz] at he10
        exact ⟨_, Or.inl ⟨hz, rfl⟩, ⟨_, _, he10⟩⟩
      · zl_fire [hz] at he10
        exact ⟨_, Or.inr ⟨hz, rfl, hn7 hz, v114, ⟨_, _, he8 hz⟩⟩, ⟨_, _, he10⟩⟩
    · by_cases hp : (mem (adv + 2#64)).2 = 0#64
      · by_cases hn : (mem v118).1 >>> 16 = 0#64
        · zl_fire [hp, hn] at hn20
          exact Or.inl ⟨hp, hn, (hash256_of_words (u := entHash mem v131) (v := readHash4 mem (mem (adv + 4#64 ^^^ 1#64)).1)
            hn20.1 hn20.2.1 hn20.2.2.1 hn20.2.2.2).symm⟩
        · zl_fire [hp, hn] at hn20 he18
          obtain ⟨hq, hh⟩ := pair_block (a := entHash mem v118) (b := entHash mem v131) he18
          exact Or.inr (Or.inl ⟨hp, hn, hq, (hash256_of_words (u := (v163, v164, v165, v166))
            (v := readHash4 mem (mem (adv + 4#64 ^^^ 1#64)).1) hn20.1 hn20.2.1 hn20.2.2.1 hn20.2.2.2).symm.trans hh⟩)
      · zl_fire [hp] at hn14 he21 hn23 hn24 hn25 hn26 hn27 he28 hn30
        exact Or.inr (Or.inr ⟨hp, hn14, v180, v213, ⟨_, _, he21⟩, ⟨hn23, hn24, hn25⟩, hn26, hn27, ⟨_, _, he28⟩,
          hash256_of_words hn30.1 hn30.2.1 hn30.2.2.1 hn30.2.2.2⟩)))

/-- **`R_8` returns the row's claim, and one of its eight rows holds.** -/
theorem zlCheckCiteAndCtxSrc_eval_sound (H : Sponge64) (Q : Block64 → Prop)
    (mem : Heap) (CallOk : SRec → Prop) (adv b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckCiteAndCtxSrc adv b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCiteAndCtxSrc adv b fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    readHash4 mem (evalSrc zlCheckCiteAndCtxSrc adv b fuelIn [] rs).ret = rowFact mem adv ∧
    CiteCtxRow H Q CallOk mem adv b := by
  apply evalSrc_of_opsBWP0 zlCheckCiteAndCtxSrc (by decide +kernel) mem (ScopedSemSponge H Q) CallOk
    adv b fuelIn rs (fun ret => readHash4 mem ret = rowFact mem adv ∧ CiteCtxRow H Q CallOk mem adv b) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  refine ⟨by obtain ⟨h0, h1⟩ := ‹mem _ = ((mem adv).2, _) ∧ _›; exact readHash4_of_alloc h0 h1, ?_⟩
  generalize hT : (mem adv).1 &&& 255#64 = T at *
  rcases hn1 with (((h | h) | h) | h) | (h | h) | h | h
  all_goals
    subst h
    zl_fire [true_and] at *
  · cite_common
    exact .typing _ _ _ _ hn2 hn3 hCommon ⟨he36.1, v260, v269, (mem (adv + 4#64)).1, (mem (adv + 4#64)).2, v270,
      (readHash4_of_alloc he38.1 he38.2).trans he36.2, readHash4_of_alloc he40.1 he40.2, ⟨_, _, he42⟩⟩
  · cite_common
    exact .delta _ _ _ _ hn2 hn15 hn3 hCommon ⟨he36.1, v260, v269, (mem (adv + 4#64)).1, (mem (adv + 4#64)).2, v270,
      (readHash4_of_alloc he38.1 he38.2).trans he36.2, readHash4_of_alloc he40.1 he40.2, ⟨_, _, he42⟩⟩
  · cite_common
    exact .schema _ _ _ v229 _ (v243, v244, v245, v246) hn2 hn15 hCommon ⟨_, _, he31⟩ hn33 he34.1 he34.2
      ⟨he36.1, v260, v269, (mem (adv + 4#64)).1, (mem (adv + 4#64)).2, v270,
        (readHash4_of_alloc he38.1 he38.2).trans he36.2, readHash4_of_alloc he40.1 he40.2, ⟨_, _, he42⟩⟩
  · exact .imported v88 v131 _ (mem (adv + 4#64)).1 hn44 hn45 ⟨_, _, he4⟩ hn46 hn47 ⟨_, _, he12⟩
      ⟨he48.1, v297, v302, (mem (adv + 4#64)).1, (mem (adv + 4#64)).2, v303,
        (readHash4_of_alloc he50.1 he50.2).trans he48.2, readHash4_of_alloc he52.1 he52.2, ⟨_, _, he54⟩⟩
  · exact .ctxNil hn56 hn57 hn58
  · exact .ctxDecl v316 hn61 hn62 ⟨_, _, he59⟩ hn63 hn64 hn65 hn66 hn67
  · exact .memHere v316 hn68 ⟨_, _, he59⟩ hn69 hn70 hn71 hn72 hn73 hn74 hn75
  · exact .memThere v316 v408 hn76 ⟨_, _, he59⟩ hn77 hn78 hn79 hn80 ⟨_, _, he81⟩ hn83 hn84 hn85 hn86

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckCiteAndCtxSrc_eval_sound

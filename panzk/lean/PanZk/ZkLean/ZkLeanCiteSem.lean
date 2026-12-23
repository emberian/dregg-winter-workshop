import PanZk.ZkLean.ZkLeanTablesOk
import PanZk.ZkLean.ZkLeanContext

/-!
# `PanZk.ZkLean.ZkLeanCiteSem`: what the citation rows of `R_8` say of the environment

`RunFacts` collects what an accepted root and the absence of the three hash events give: the two
certified tables, and that every leaf the run opened is a true entry of the environment. Over it, the
type a `CiteTyping` row claims is the type of the constant in the calculus, a `CiteDelta` row is the
unfolding of a definition at the constant's own levels, and a `CiteRecSchema` row is a rule of the
recursor. The import row is impossible in a run without ports: it would open a zero root.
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

/-- What the assembly knows of a run over the bundle `b`. -/
structure RunFacts (H : Sponge64) (Q : Block64 → Prop) (env : Env) (entries : List EnvEntry) (mem : Heap) (b : BitVec 64) : Prop where
  inj : SpongeInjOn H Q
  noNode : ¬ NodeWordPreimageAmong H Q
  noZero : ¬ ZeroPreimageAmong H Q
  lvls : LvlTableOk H Q mem b
  exprs : ExprTableOk H Q (EnvLeaf H Q (Ran H Q mem) mem b) mem b
  ok : ∀ en ∈ entries, en.Ok H Q env
  leaf : ∀ x, EnvLeaf H Q (Ran H Q mem) mem b x → ∃ en ∈ entries, en.block H = some x
  noPorts : readHash4 mem (b + 8#64) = zeroHash256

section Sem
variable {H : Sponge64} {Q : Block64 → Prop} {env : Env} {entries : List EnvEntry} {mem : Heap} {b : BitVec 64}

/-- The expression at a handle. -/
noncomputable abbrev exprOf (entries : List EnvEntry) (mem : Heap) (b : BitVec 64) (i : Nat) : Expr :=
  exprAt (subAt entries) mem b i

theorem RunFacts.envLeaf (F : RunFacts H Q env entries mem b) :
    EnvLeafSound H Q env (subAt entries) (EnvLeaf H Q (Ran H Q mem) mem b) :=
  envLeafSound_of_tree F.ok F.leaf

/-- An opened expression handle: its slot, its record, and what that says of the expression. -/
theorem RunFacts.expr (F : RunFacts H Q env entries mem b) {i p : BitVec 64} (hi : i.toNat < 2 ^ 32)
    (h : Called (Ran H Q mem) 12#64 i b p) :
    i.toNat < nExpr mem b ∧ exprD mem b i.toNat = readHash4 mem p ∧ exprH mem b i.toNat = readHash4 mem (p + 2#64) ∧
      ExprDenotes H Q env mem p (exprOf entries mem b i.toNat) :=
  openExpr F.envLeaf F.lvls F.exprs (ran_openEntry h) (hi32_of_lt hi)

/-- A level-list record of the table, and the list it denotes. -/
theorem RunFacts.list (F : RunFacts H Q env entries mem b) {i p : BitVec 64} (hi : i.toNat < 2 ^ 32)
    (h : Called (Ran H Q mem) 12#64 (lvlArg i) b p) (ht : recTag mem p = 5#64 ∨ recTag mem p = 6#64) :
    LvlsDenotes H Q mem p (lvlsAt mem b i.toNat) := by
  obtain ⟨hlt, rfl⟩ := openLvl (ran_openEntry h) hi
  have := (lvlTable_sound F.lvls i.toNat hlt).2 (by
    simp only [lvlTag', bv64_ofNat_toNat]
    rcases ht with ht | ht <;> rw [ht] <;> decide)
  rwa [bv64_ofNat_toNat] at this

/-- The universe-list handle of a `const` row of the table opens to a list record. -/
theorem constRow_list (F : RunFacts H Q env entries mem b) {i : Nat} (hi : i < nExpr mem b) (ht : exprT mem b i = 3) :
    recTag mem (lvlPtr mem b (hi32 (exprD mem b i).2.2.2)) = 5#64 ∨ recTag mem (lvlPtr mem b (hi32 (exprD mem b i).2.2.2)) = 6#64 := by
  have no : ∀ t : BitVec 64, eTag (exprD mem b i).1 = t → t.toNat = 3 := fun _ h => (congrArg BitVec.toNat h).symm.trans ht
  cases F.exprs i hi with
  | const p tag op lst => rw [← op.2]; exact lst
  | bvar tag => exact absurd (no _ tag) (by decide)
  | fvar tag => exact absurd (no _ tag) (by decide)
  | sort _ tag => exact absurd (no _ tag) (by decide)
  | lit tag => exact absurd (no _ tag) (by decide)
  | closedLeaf tag => exact absurd (no _ tag) (by decide)
  | app _ _ tag => exact absurd (no _ tag) (by decide)
  | binder pi _ _ tag => exact absurd (no _ tag) (by cases pi <;> decide)
  | letE _ _ _ tag => exact absurd (no _ tag) (by decide)
  | proj _ tag => exact absurd (no _ tag) (by decide)

/-- What an instantiation premise says: its source has the same instance at any levels. This is the
class-4 fact with tag `3`, as the rows that produce it establish it. -/
def InstPremise (entries : List EnvEntry) (mem : Heap) (b : BitVec 64) (r : Hash256) : Prop :=
  ∀ ps vs, (exprOf entries mem b (factA r).toNat).instLevels ps vs = exprOf entries mem b (factB r).toNat

/-- **What the three citation rows share**: the subject is `const c us₀`, the authenticated list `us` is
related to `us₀` and closed, and the cited expression is a `CitedBody` at `us`. -/
theorem citeCommon_sem (F : RunFacts H Q env entries mem b) {adv ea el eb : BitVec 64} {rh : Hash256}
    (hP : ∀ p, PremAt mem (Ran H Q mem) adv b (mem (adv + 2#64)).2 p → IsOp (readHash4 mem p) 3#64 0#64 →
      InstPremise entries mem b (readHash4 mem p))
    (h : CiteCommon H Q (Ran H Q mem) mem adv b ea el eb rh) :
    ∃ us₀ us, exprOf entries mem b (factA (rowFact mem adv)).toNat = .const (mem ea).2.toNat us₀ ∧
      ListsRelated us₀ us ∧ ((mem adv).1 >>> 16 = 0#64 → us = us₀) ∧ (∀ u ∈ us, Level.params u = []) ∧
      us.length = (recVal mem el).toNat ∧
      CitedBody H Q us (exprOf entries mem b (factB (rowFact mem adv)).toNat) rh := by
  obtain ⟨hi, hD, _, _⟩ := F.expr (lo32_bound _) h.openA
  have hT : exprT mem b (factA (rowFact mem adv)).toNat = 3 := by
    simp only [exprT, hD]; exact congrArg BitVec.toNat h.isConst
  obtain ⟨eff, hlv, hel⟩ := h.levels
  have hc : exprOf entries mem b (factA (rowFact mem adv)).toNat =
      .const (mem ea).2.toNat (lvlsAt mem b (hi32 (mem (ea ^^^ 1#64)).2).toNat) := by
    rw [exprOf, exprAt_const hT]; simp only [exprX, hD]; rfl
  have hul := constRow_list F hi hT
  rw [hD] at hul
  -- the authenticated list, its record, and its relation to the constant's own
  have hrel : ListsRelated (lvlsAt mem b (hi32 (mem (ea ^^^ 1#64)).2).toNat) (lvlsAt mem b eff.toNat) ∧
      ((mem adv).1 >>> 16 = 0#64 → eff = hi32 (mem (ea ^^^ 1#64)).2) ∧ LvlsDenotes H Q mem el (lvlsAt mem b eff.toNat) := by
    rcases hlv with ⟨h0, rfl⟩ | ⟨h0, _, hz, q, hq⟩
    · refine ⟨listsRelated_refl _, fun _ => rfl, F.list (hi32_bound _) hel ?_⟩
      obtain ⟨_, hp⟩ := openLvl (ran_openEntry hel) (hi32_bound _)
      rw [hp]; exact hul
    · have hlt : eff.toNat < 2 ^ 32 := by
        have := congrArg BitVec.toNat hz
        change (eff >>> 32).toNat = 0 at this
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
        omega
      have u1 : lo32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff) = hi32 (mem (ea ^^^ 1#64)).2 :=
        (pack32_unpack _ _).1.trans (lo32_of_lt (hi32_bound _))
      have u2 : hi32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff) = eff := (pack32_unpack _ _).2.trans (lo32_of_lt hlt)
      have hr := ran_lvlList F.lvls _ rfl hq
      have hs := ran_region (k := 16) rfl (by decide) (Spec := fun a0 b _ => LvlListEqSpec mem (Ran H Q mem) a0 b)
        (zlCheckLvlListEqSrc_eval_sound mem _ _) hq
      change ListsRelated (lvlsAt mem b (lo32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff)).toNat) (lvlsAt mem b (hi32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff)).toNat) at hr
      rw [u1, u2] at hr
      refine ⟨hr, fun h' => absurd h' h0, F.list hlt hel ?_⟩
      obtain ⟨_, hp⟩ := openLvl (ran_openEntry hel) hlt
      rcases hs with hs | ⟨pL, pR, _, oR, htag, hs⟩
      · change lo32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff) = hi32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff) at hs
        rw [u1, u2] at hs
        rw [hp, ← hs]; exact hul
      · change Called _ _ (lvlArg (hi32 (packW (hi32 (mem (ea ^^^ 1#64)).2) eff))) b pR at oR
        rw [u2] at oR
        obtain ⟨_, hpR⟩ := openLvl (ran_openEntry oR) hlt
        rw [hp, ← hpR]
        rcases hs with h5 | ⟨h6, _⟩
        · exact Or.inl (htag.symm.trans h5)
        · exact Or.inr (htag.symm.trans h6)
  obtain ⟨hr, hown, hls⟩ := hrel
  obtain ⟨_, _, _, hdb⟩ := F.expr (hi32_bound _) h.openB
  refine ⟨_, _, hc, hr, fun h0 => by rw [hown h0], hls.closed h.closed, hls.length, ?_⟩
  rcases h.body with ⟨_, hz, rfl⟩ | ⟨_, hnz, hq, rfl⟩ | ⟨_, _, p, ps, hp, hop, _, hfb, hps, rfl⟩
  · exact .mono (List.eq_nil_of_length_eq_zero (by rw [hls.length, hz]; rfl)) hdb.hash
  · refine .closed (fun h0 => hnz (BitVec.eq_of_toNat_eq ?_)) _ _ ⟨hls.hash, hls.blocks, hls.bounded⟩ hdb.hash hq rfl
    rw [← hls.length, h0]; rfl
  · obtain ⟨_, _, _, hds⟩ := F.expr (lo32_bound _) hps
    refine .poly _ hds.hash fun ps' vs => ?_
    have := hP p hp hop ps' vs
    rw [hfb] at this
    exact this

theorem paramsIn_of_closed {us : List Level} (h : ∀ u ∈ us, Level.params u = []) : us.all (Level.paramsIn []) = true := by
  rw [List.all_eq_true]
  intro u hu
  simp [Level.paramsIn, h u hu]

/-- Two leaf words that agree make the two meta words, hashes and arities agree. -/
theorem declLeaf_inj {el k k' : BitVec 64} {n : Nat} (hn : n < 256) (hel : (recVal mem el).toNat < 256)
    (h : declMeta n k' = recVal mem el ||| (k &&& 0xFF#64) <<< 8) : (recVal mem el).toNat = n := by
  have := (meta_inj (by rw [arity_toNat hn]; exact hn) hel h).1
  rw [← this, arity_toNat hn]

/-- **Row `0`: the claimed type is the constant's type**, in every context. -/
theorem citeTyping_sem (F : RunFacts H Q env entries mem b) {adv ea el eb : BitVec 64} {rh : Hash256}
    (hP : ∀ p, PremAt mem (Ran H Q mem) adv b (mem (adv + 2#64)).2 p → IsOp (readHash4 mem p) 3#64 0#64 →
      InstPremise entries mem b (readHash4 mem p))
    (h : CiteCommon H Q (Ran H Q mem) mem adv b ea el eb rh) {k : BitVec 64}
    (leaf : EnvLeaf H Q (Ran H Q mem) mem b (domEnvLeaf, 0#64, (mem ea).2,
        recVal mem el ||| (k &&& 0xFF#64) <<< 8, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2)) (Γ : LCtx) :
    LowTyped ⟨env, []⟩ Γ (exprOf entries mem b (factA (rowFact mem adv)).toNat)
      (exprOf entries mem b (factB (rowFact mem adv)).toNat) := by
  obtain ⟨us₀, us, hc, hr, _, hcl, hlen, hbody⟩ := citeCommon_sem F hP h
  obtain ⟨en, hmem, hb⟩ := F.leaf _ leaf
  have hok := (F.ok en hmem).1
  cases en with
  | typing c kind ci bd =>
    simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨_, _, hcid, hm, h0, h1, h2, h3⟩ := hb
    obtain ⟨hc64, hfind, hbd, _⟩ := hok
    have har := declLeaf_inj hbd.2.1 h.few hm
    have hcn : (mem ea).2.toNat = c := by rw [← hcid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
    rcases citedBody_sound F.inj hbd hbody (hlen.trans har)
      (hash256_of_words h0 h1 h2 h3).symm with hbad | ⟨hl, he⟩
    · exact absurd hbad F.noNode
    · rw [hc, he, hcn]
      have ht : LowTyped ⟨env, []⟩ Γ (.const c us) (ci.type.instLevels ci.lparams us) :=
        .const hfind hl (paramsIn_of_closed hcl)
      exact .ofDefEq (.constLevels (equivList_symm hr.1) (paramsIn_of_closed (hr.2 hcl)) ht)
  | pad => simp [EnvEntry.block] at hb
  | delta => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | schema => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | nat => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | sub => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)

/-- **Row `1`: the claimed equation unfolds a definition** at the constant's own levels. -/
theorem citeDelta_sem (F : RunFacts H Q env entries mem b) {adv ea el eb : BitVec 64} {rh : Hash256}
    (hP : ∀ p, PremAt mem (Ran H Q mem) adv b (mem (adv + 2#64)).2 p → IsOp (readHash4 mem p) 3#64 0#64 →
      InstPremise entries mem b (readHash4 mem p))
    (h : CiteCommon H Q (Ran H Q mem) mem adv b ea el eb rh) (own : (mem adv).1 >>> 16 = 0#64) {k : BitVec 64}
    (leaf : EnvLeaf H Q (Ran H Q mem) mem b (domEnvLeaf, 1#64, (mem ea).2,
        recVal mem el ||| (k &&& 0xFF#64) <<< 8, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2)) :
    ∃ (c : Nat) (us : List Level) (lps : List Nat) (v : Expr),
      exprOf entries mem b (factA (rowFact mem adv)).toNat = .const c us ∧ env.defnVal? c = some (lps, v) ∧
      us.length = lps.length ∧ exprOf entries mem b (factB (rowFact mem adv)).toNat = v.instLevels lps us := by
  obtain ⟨us₀, us, hc, _, hown, _, hlen, hbody⟩ := citeCommon_sem F hP h
  obtain rfl := hown own
  obtain ⟨en, hmem, hb⟩ := F.leaf _ leaf
  have hok := (F.ok en hmem).1
  cases en with
  | delta c kind lps v bd =>
    simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨_, _, hcid, hm, h0, h1, h2, h3⟩ := hb
    obtain ⟨hc64, hfind, hbd⟩ := hok
    have har := declLeaf_inj hbd.2.1 h.few hm
    have hcn : (mem ea).2.toNat = c := by rw [← hcid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
    rcases citedBody_sound F.inj hbd hbody (hlen.trans har)
      (hash256_of_words h0 h1 h2 h3).symm with hbad | ⟨hl, he⟩
    · exact absurd hbad F.noNode
    · exact ⟨c, us, lps, v, by rw [hc, hcn], hfind, hl, he⟩
  | pad => simp [EnvEntry.block] at hb
  | typing => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | schema => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | nat => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | sub => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)

/-- **Row `2`: the claimed schema is a rule of the recursor**, with its four arities. -/
theorem citeSchema_sem (F : RunFacts H Q env entries mem b) {adv ea el eb ec : BitVec 64} {rh sch : Hash256}
    (hP : ∀ p, PremAt mem (Ran H Q mem) adv b (mem (adv + 2#64)).2 p → IsOp (readHash4 mem p) 3#64 0#64 →
      InstPremise entries mem b (readHash4 mem p))
    (h : CiteCommon H Q (Ran H Q mem) mem adv b ea el eb rh) (own : (mem adv).1 >>> 16 = 0#64)
    (openC : OpenAt (Ran H Q mem) b (factC (rowFact mem adv)) ec) (ctor : entTag (readHash4 mem ec) = 3#64)
    (schQ : Q ((rowFact mem adv).2.2.2, factN3 (rowFact mem adv), (mem ec).2, recVal mem el, rh.1, rh.2.1, rh.2.2.1, rh.2.2.2))
    (schH : sch = H ((rowFact mem adv).2.2.2, factN3 (rowFact mem adv), (mem ec).2, recVal mem el,
      rh.1, rh.2.1, rh.2.2.1, rh.2.2.2))
    (leaf : EnvLeaf H Q (Ran H Q mem) mem b (domEnvLeaf, 2#64, (mem ea).2, (mem ec).2, sch.1, sch.2.1, sch.2.2.1, sch.2.2.2)) :
    ∃ (rn kn : Nat) (us cus : List Level) (lps : List Nat) (ri : RecInfo) (rule : RecRule),
      exprOf entries mem b (factA (rowFact mem adv)).toNat = .const rn us ∧
      exprOf entries mem b (factC (rowFact mem adv)).toNat = .const kn cus ∧
      env.recInfo? rn = some (lps, ri) ∧ List.find? (fun rr => rr.ctor == kn) ri.rules = some rule ∧
      us.length = lps.length ∧
      ((rowFact mem adv).2.2.2 &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
      (((rowFact mem adv).2.2.2 >>> 16) &&& 0xFFFF#64).toNat = ri.nparams + rule.nfields ∧
      (((rowFact mem adv).2.2.2 >>> 32) &&& 0xFFFF#64).toNat = ri.nparams + ri.nmotives + ri.nminors ∧
      ((rowFact mem adv).2.2.2 >>> 48).toNat = ri.nparams ∧
      exprOf entries mem b (factB (rowFact mem adv)).toNat = rule.rhs.instLevels lps us := by
  obtain ⟨us₀, us, hc, _, hown, _, hlen, hbody⟩ := citeCommon_sem F hP h
  obtain rfl := hown own
  obtain ⟨hic, hDc, _, _⟩ := F.expr (hi32_bound _) openC
  have hTc : exprT mem b (factC (rowFact mem adv)).toNat = 3 := by
    simp only [exprT, hDc]; exact congrArg BitVec.toNat ctor
  have hcc : exprOf entries mem b (factC (rowFact mem adv)).toNat =
      .const (mem ec).2.toNat (lvlsAt mem b (exprX mem b (factC (rowFact mem adv)).toNat)) := by
    rw [exprOf, exprAt_const hTc, hDc]; rfl
  obtain ⟨en, hmem, hb⟩ := F.leaf _ leaf
  have hok := (F.ok en hmem).1
  cases en with
  | schema r kn w lps ri rule bd =>
    simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨_, _, hcid, hkid, h0, h1, h2, h3⟩ := hb
    obtain ⟨hr64, hk64, hfind, hrule, hbd, w1, w2, w3, w4, hsq⟩ := hok
    have hsch : H (schemaBlock w kn bd.arity (bd.commit H)) = sch := hash256_of_words h0 h1 h2 h3
    have hblk := F.inj _ _ hsq schQ (hsch.trans schH)
    obtain ⟨e0, _, _, e3, e4, e5, e6, e7⟩ := block64_eq hblk
    dsimp only [schemaBlock] at e0 e3 e4 e5 e6 e7
    have har : (recVal mem el).toNat = bd.arity := by rw [← e3, arity_toNat hbd.2.1]
    have hrn : (mem ea).2.toNat = r := by rw [← hcid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]
    have hkn : (mem ec).2.toNat = kn := by rw [← hkid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    rcases citedBody_sound F.inj hbd hbody (hlen.trans har)
      (hash256_of_words e4 e5 e6 e7).symm with hbad | ⟨hl, he⟩
    · exact absurd hbad F.noNode
    · have e0' : w = (rowFact mem adv).2.2.2 := e0
      rw [← e0']
      exact ⟨r, kn, us, _, lps, ri, rule, by rw [hc, hrn], by rw [hcc, hkn], hfind, hrule, hl, w1, w2, w3, w4, he⟩
  | pad => simp [EnvEntry.block] at hb
  | typing => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | delta => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | nat => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  | sub => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)

/-- **Row `3` does not occur without ports**: the port root is zero, and a hash that climbs to it is a
block that hashes to zero. -/
theorem imported_false (F : RunFacts H Q env entries mem b) {leaf : Block64}
    (h : PortLeaf H Q (Ran H Q mem) mem b leaf) : False := by
  obtain ⟨hq, el, req, idx, path, ret, hel, hreq, hc⟩ := h
  obtain ⟨i, p, _, _, hbl, hr⟩ := ran_open hc
  have r2 : (mem (req ^^^ 1#64)).1 = b + 8#64 := congrArg (fun h : Hash256 => h.2.2.1) hreq
  rw [r2, F.noPorts, hel] at hr
  rw [hel] at hbl
  refine F.noZero ?_
  -- a climb that ends at zero hashed a block to zero
  have key : ∀ (path : List Hash256) (x : Block64) (i : Nat), Q x → (∀ y ∈ merkleClimbBlocks H (H x) i path, Q y) →
      merkleClimb H (H x) i path = zeroHash256 → ZeroPreimageAmong H Q := by
    intro path
    induction path with
    | nil => intro x i hx _ h0; exact ⟨x, hx, h0⟩
    | cons s rest ih =>
      intro x i hx hy h0
      simp only [merkleClimb, merkleClimbBlocks] at h0 hy
      by_cases hm : i % 2 = 0
      · simp only [hm, ↓reduceIte] at h0 hy
        exact ih (hashPairBlock (H x) s) (i / 2) (hy _ List.mem_cons_self) (fun y h => hy y (List.mem_cons_of_mem _ h)) h0
      · simp only [hm, ↓reduceIte] at h0 hy
        exact ih (hashPairBlock s (H x)) (i / 2) (hy _ List.mem_cons_self) (fun y h => hy y (List.mem_cons_of_mem _ h)) h0
  exact key p leaf i hq hbl hr

end Sem

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.citeTyping_sem
  PanZk.ZkLean.SemVmBookSound.citeDelta_sem
  PanZk.ZkLean.SemVmBookSound.citeSchema_sem
  PanZk.ZkLean.SemVmBookSound.imported_false

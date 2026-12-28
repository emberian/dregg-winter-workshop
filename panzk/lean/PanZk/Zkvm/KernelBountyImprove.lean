-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyImproveFrame

/-!
# The term walker of the kernel improvement book

The four uses of region 3 share a cursor. The second cursor in remap mode
advances by the same number of bytes, including the four extra RSM bytes.
All addresses in this contract have the machine's arithmetic. The conversion
to ordinary list offsets is a separate step.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open SemVmRegionsEmit SemVmRefine SemDsl SemBookWP SemVmState
open SolanaSquared.Book
open SolanaSquared.MosaicLeg (Wire)
open ProofFission.Book (Below)
open MlDsaBook (vs wordByte bwp_loopW)

set_option autoImplicit false

/-- Two unaligned words, as read by the actual shift network. -/
def Reads (mem : Heap) (p x y : Word) : Prop :=
  ∀ j, j < 2 → ∀ i, i < 8 → wordByte (if j = 0 then x else y) i =
    byteOf (wordFrom mem (p >>> 3)) (p.toNat % 8 + (8 * j + i))

theorem readPair_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : Wire} (z : Wire) (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readWords p 2) (fun o m _ =>
      n ≤ m ∧ (o[0]?.getD z).id < m ∧ (o[1]?.getD z).id < m ∧
      (gVal = true → Reads mem (V p.id) (V (o[0]?.getD z).id) (V (o[1]?.getD z).id))) := by
  refine (readWords_bwp 2 hp).weaken ?_
  intro o m _ _ ⟨l, b, len, h⟩
  match o, len with
  | [x,y], _ =>
    refine ⟨l, b x (by simp), b y (by simp), fun on j hj i hi => ?_⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> exact h on _ hj _ hi

def idxOf (x : Word) := x &&& 0xffffffff#64
def tagOf (x : Word) := (x >>> 32) &&& 0xff#64
def argOf (x : Word) := (x >>> 32 >>> 8) &&& 0xff#64
def widthOf (x : Word) : Word := if tagOf x = 128#64 then 10#64 else 6#64
def infoAt (mem : Heap) (base u offset : Word) := wordFrom mem (base + (u <<< 2) + offset) 0

def Matches (mem : Heap) (base x y u v : Word) : Prop :=
  infoAt mem base (idxOf x) 0#64 = 1#64 ∧
  infoAt mem base (idxOf x) 1#64 = idxOf u ∧
  infoAt mem base (idxOf x) 3#64 = 0#64 ∧
  (u >>> 32) &&& 0xffff#64 = (x >>> 32) &&& 0xffff#64 ∧
  (tagOf x = 128#64 → u >>> 32 >>> 16 = x >>> 32 >>> 16 ∧ v &&& 0xffff#64 = y &&& 0xffff#64)

/-- The two ends and all per-term comparisons, including the live and private flags. -/
inductive Remapped (mem : Heap) (base : Word) : Word → Word → Nat → Word → Word → Prop
  | nil (p q) : Remapped mem base p q 0 p q
  | cons {p q x y u v n a b} (old : Reads mem p x y) (new : Reads mem q u v)
      (check : Matches mem base x y u v)
      (tail : Remapped mem base (p + widthOf x) (q + widthOf x) n a b) :
      Remapped mem base p q (n+1) a b

def ScanOk (bound x y : Word) : Prop :=
  (idxOf x).toNat < bound.toNat ∧
  (tagOf x = 128#64 ∨ (tagOf x).toNat < 8 ∧ (tagOf x ≠ 0#64 ∨ argOf x = 0#64)) ∧
  (tagOf x ≠ 128#64 ∨
    ((argOf x).toNat < 64 ∧ ((x >>> 32 >>> 16) &&& 255#64).toNat < 64) ∧
    (x >>> 32 >>> 24).toNat < 7 ∧ (y &&& 255#64).toNat < 64 ∧ ((y >>> 8) &&& 255#64).toNat < 64)

inductive Scanned (mem : Heap) (bound : Word) : Word → Nat → Word → Word → Word → Prop
  | nil (p s) : Scanned mem bound p 0 s p s
  | cons {p x y n s a b} (old : Reads mem p x y) (check : ScanOk bound x y)
      (tail : Scanned mem bound (p + widthOf x) n (s + if tagOf x = 0#64 then 0#64 else 1#64) a b) :
      Scanned mem bound p (n+1) s a b

def tagArg (x : Word) : Word := tagOf x <<< 8 ^^^ argOf x

/-- A non-target word is either available by this step (mode 1), or
live or of strictly greater deletion rank (mode 2). -/
def Dependency (mem : Heap) (birth dead : Bool) (base bound target x : Word) : Prop :=
  idxOf x ≠ target →
    (birth = true → (wordFrom mem (base + (idxOf x <<< 1)) 0).toNat ≤ bound.toNat) ∧
    (dead = true → infoAt mem base (idxOf x) 0#64 = 1#64 ∨ bound.toNat < (infoAt mem base (idxOf x) 2#64).toNat)

def hits (target x : Word) : Bool := decide (idxOf x = target)
def hitId (target x : Word) := hits target x && decide (tagArg x = 0#64)
def hitSll (target x : Word) := hits target x && decide (tagArg x = 257#64)
def hitOther (target x : Word) := hits target x && !(hitId target x || hitSll target x)
def incBy (b : Bool) : Word := if b then 1#64 else 0#64

/-- The three counts and the previous and last word/op pairs. -/
inductive Inspected (mem : Heap) (mode target base bound : Word) :
    Word → Nat → Word → Word → Word → Word → Word → Word → Word → List Word → Prop
  | nil (p i s o a b c d) : Inspected mem mode target base bound p 0 i s o a b c d [p,i,s,o,a,b,c,d]
  | cons {p x y n i s o a b c d out} (old : Reads mem p x y)
      (dep : Dependency mem (decide (mode = 1#64)) (decide (mode = 2#64)) base bound target x)
      (tail : Inspected mem mode target base bound (p + widthOf x) n
        (i + incBy (hitId target x)) (s + incBy (hitSll target x)) (o + incBy (hitOther target x))
        c d (idxOf x) (tagArg x) out) :
      Inspected mem mode target base bound p (n+1) i s o a b c d out

def walkC : RegionContract := fun mem p left cs ret =>
  (cs.getD 0 0#64 = 3#64 →
    Remapped mem (cs.getD 2 0#64) p (cs.getD 1 0#64) left.toNat (spineWord mem ret 0) (spineWord mem ret 1)) ∧
  (cs.getD 0 0#64 = 0#64 →
    Scanned mem (cs.getD 1 0#64) p left.toNat (cs.getD 4 0#64) (spineWord mem ret 0) (spineWord mem ret 1)) ∧
  (cs.getD 0 0#64 = 1#64 ∨ cs.getD 0 0#64 = 2#64 →
    Inspected mem (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64) (cs.getD 3 0#64) p left.toNat
      (cs.getD 4 0#64) (cs.getD 5 0#64) (cs.getD 6 0#64) (cs.getD 7 0#64)
      (cs.getD 8 0#64) (cs.getD 9 0#64) (cs.getD 10 0#64) ((List.range 8).map (spineWord mem ret)))

private theorem guardedPack {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g cond : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {xs : List Wire} (hc : cond.id < n) (hw : Below xs n) :
    SemBWP mem sponge CallOk V g gVal n es (withGuard cond (pack xs)) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ (gVal = true → (V cond.id).getLsbD 0 = true →
      ∀ j, j < xs.length → spineWord mem (V o.id) j = (vs V xs).getD j 0#64)) := by
  refine bwp_withGuard_tail hc fun _ _ _ h _ => ?_
  refine (pack_bwp (xs := xs) fun i hi => Nat.lt_trans (hw i hi) h).weaken ?_
  intro o m _ le ⟨_, bo, ho⟩
  exact ⟨by omega, bo, fun t a => ho (by rw [t,a]; rfl)⟩

/- A region has many intermediate SSA bounds. Follow the successive sizes
as in GeneralVenueSound.venue_lt, also crossing strict guard steps. -/
open Lean Meta Elab Tactic in
elab "walk_lt" : tactic => withMainContext do
  let goal ← getMainGoal
  let args := (← instantiateMVars (← goal.getType)).getAppArgs
  let needle := args[args.size-2]!.consumeMData
  let mut stop := args.back!
  let mut path : Array Expr := #[]
  let mut start_ : Option Expr := none
  for id in (← getLCtx).getFVarIds.reverse do
    let d ← id.getDecl
    let tp := (← instantiateMVars d.type).consumeMData
    unless tp.isAppOf ``LT.lt || tp.isAppOf ``LE.le do continue
    let xs := tp.getAppArgs
    if xs.back! != stop then continue
    let lhs := xs[xs.size-2]!.consumeMData
    if tp.isAppOf ``LT.lt && (← isDefEq lhs needle) then
      start_ := some d.toExpr
      break
    if tp.isAppOf ``LE.le || lhs.isFVar then
      let le ← if tp.isAppOf ``LE.le then pure d.toExpr else mkAppM ``Nat.le_of_lt #[d.toExpr]
      path := path.push le
      stop := lhs
  let mut proof ← match start_ with
    | some pf => pure pf
    | none => do
      let base ← mkAppM ``LT.lt #[needle,stop]
      if base.hasFVar then throwError "no wire bound for {base}, depth {path.size}, target {← goal.getType}"
      mkDecideProof base
  for h in path.reverse do
    proof ← mkAppM ``Nat.lt_of_lt_of_le #[proof,h]
  goal.assign proof
  replaceMainGoal []

open Lean Meta Elab Tactic in
elab "walkStep " o:ident h:ident : tactic => withMainContext do
  let tgt := (← getMainTarget).consumeMData
  let m := (tgt.getAppArgs)[9]!.consumeMData.headBeta
  unless m.isAppOfArity ``Bind.bind 6 do throwError "expected another instruction"
  let some f := (m.getAppArgs)[4]!.consumeMData.getAppFn.constName? | throwError "expected an instruction"
  let name := mkIdent ((``wp_addW).getPrefix.str ("wp_" ++ f.getString!))
  let rule ← if f == ``constW then `(wp_constW _)
    else if [``notW, ``shrW, ``shlW, ``addKW, ``requireW].contains f then `($name:ident (by walk_lt))
    else if f == ``muxW then `(wp_muxW (by walk_lt) (by walk_lt) (by walk_lt))
    else `($name:ident (by walk_lt) (by walk_lt))
  evalTactic (← `(tactic| refine (SemBWP.of_semWP $rule).step ?_))
  if [``requireEqW, ``requireLeW, ``requireLtW, ``requireW].contains f then
    evalTactic (← `(tactic| intro _ _ _ _ ⟨_, _, $h⟩))
  else
    evalTactic (← `(tactic| intro $o _ _ _ ⟨_, _, _, $h⟩))

local macro "guardStep" : tactic =>
  `(tactic| refine bwp_withGuard_bind (by walk_lt) fun _ _ _ _ _ => ?_)
local macro "loadStep " o:ident h:ident : tactic =>
  `(tactic| (refine (load_bwp (by walk_lt)).step ?_; intro $o _ _ _ ⟨_, _, $h⟩))

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {on : Bool} {n : Nat} {es : ESt}

/- The three fragments below are definitionally the bodies of the guards
in termWalk. Each rule is applied to the original program in termWalk_region. -/
private def scanPart (w a0 z one tag arg hi32 w1 : Wire) (isRsm : W .mask) : SemM Wire := do
  requireLtW w a0
  let isPlain ← notW isRsm
  let isId ← tag === z
  requireW (← orW isRsm (← andW (← tag <w (← lit 8)) (← orW (← notW isId) (← arg === z))))
  let ash ← andW (← shrW hi32 16) (← lit 0xff)
  let kk ← shrW hi32 24
  let start ← andW w1 (← lit 0xff)
  let lenm1 ← andW (← shrW w1 8) (← lit 0xff)
  let rsmOk ← andW (← andW (← arg <w (← lit 64)) (← ash <w (← lit 64)))
    (← andW (← kk <w (← lit 7)) (← andW (← start <w (← lit 64)) (← lenm1 <w (← lit 64))))
  requireW (← orW isPlain rsmOk)
  muxW isId z one

private theorem scanPart_bwp {w a0 z one tag arg hi w1 : Wire} {ext : W .mask}
    (bw : w.id < n) (ba : a0.id < n) (bz : z.id < n) (bo : one.id < n)
    (bt : tag.id < n) (br : arg.id < n) (bh : hi.id < n) (b1 : w1.id < n) (be : ext.id < n)
    {X : Word} (ew : V w.id = idxOf X) (et : V tag.id = tagOf X) (ea : V arg.id = argOf X)
    (hhi : V hi.id = X >>> 32) (ex : (V ext.id).getLsbD 0 = decide (tagOf X = 128#64))
    (hz : V z.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g on n es (scanPart w a0 z one tag arg hi w1 ext)
      (fun d m _ => d.id < m ∧ (on = true → ScanOk (V a0.id) X (V w1.id) ∧
        V d.id = if tagOf X = 0#64 then 0#64 else 1#64)) := by
  unfold scanPart lit
  walkStep _u bounded
  walkStep plain hplain
  walkStep id0 hid0
  walkStep eight he
  walkStep lt hlt
  walkStep nonId hnon
  walkStep argZ haz
  walkStep idOk hidOk
  walkStep std hstd
  walkStep op hop
  walkStep _u opOk
  walkStep sh hsh
  walkStep f3 hf3
  walkStep ash hash
  walkStep kk hkk
  walkStep f4 hf4
  walkStep start hstart
  walkStep sh2 hsh2
  walkStep f5 hf5
  walkStep lm hlm
  walkStep v0 hv0
  walkStep r0 hr0
  walkStep v1 hv1
  walkStep r1 hr1
  walkStep r01 hr01
  walkStep v2 hv2
  walkStep r2 hr2
  walkStep v3 hv3
  walkStep r3 hr3
  walkStep v4 hv4
  walkStep r4 hr4
  walkStep r34 hr34
  walkStep r234 hr234
  walkStep rsm hrsm
  walkStep valid hvalid
  walkStep _u validOk
  refine (SemBWP.of_semWP (wp_muxW (by walk_lt) (by walk_lt) (by walk_lt))).weaken ?_
  intro delta _ _ _ ⟨_, _, _, hd⟩
  refine ⟨by walk_lt, fun active => ?_⟩
  have s := bounded active
  rw [ew] at s
  have a := opOk active
  have b := validOk active
  simp only [hop, hstd, hidOk, hnon, hid0, hlt, haz, hvalid, hplain, hrsm, hr01, hr234, hr34,
    hr0, hr1, hr2, hr3, hr4, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    maskOf_getLsbD_zero, ex, ea, et, hz, he, hv0, hv1, hv2, hv3, hv4, hash, hsh, hhi, hkk,
    hstart, hlm, hsh2, hf3, hf4, hf5, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, show decide (0 < 64) = true by decide, Bool.true_and] at a b
  refine ⟨⟨s, a, b⟩, ?_⟩
  simp only [hd, hid0, maskOf_getLsbD_zero, et, hz, h1, decide_eq_true_eq]

private def inspectPart (w a0 a1 a2 tag arg z one : Wire) (isBirth isDead : W .mask) :
    SemM (Wire × Wire × Wire × Wire) := do
  let ta ← (← shlW tag 8) ^w arg
  let isT ← w === a0
  let isId ← andW isT (← ta === z)
  let isSll1 ← andW isT (← ta === (← lit 0x0101))
  let isOth ← andW isT (← notW (← orW isId isSll1))
  let notT ← notW isT
  let _ ← withGuard (← andW notT isBirth) do
    let b ← load (← addW a1 (← shlW w 1))
    requireLeW b a2
    pure z
  let _ ← withGuard (← andW notT isDead) do
    let base ← addW a1 (← shlW w 2)
    let lv ← load base
    let dr ← load (← plus base 2)
    requireW (← orW (← lv === one) (← a2 <w dr))
    pure z
  pure (← muxW isId one z, ← muxW isSll1 one z, ← muxW isOth one z, ta)

private theorem inspectPart_bwp {w a0 a1 a2 tag arg z one : Wire} {birth dead : W .mask}
    (bw : w.id < n) (ba : a0.id < n) (bb : a1.id < n) (bc : a2.id < n)
    (bt : tag.id < n) (br : arg.id < n) (bz : z.id < n) (bo : one.id < n)
    (bbir : birth.id < n) (bdead : dead.id < n)
    {X : Word} (ew : V w.id = idxOf X) (et : V tag.id = tagOf X) (ea : V arg.id = argOf X)
    (hz : V z.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g on n es (inspectPart w a0 a1 a2 tag arg z one birth dead)
      (fun d m _ => d.1.id < m ∧ d.2.1.id < m ∧ d.2.2.1.id < m ∧ d.2.2.2.id < m ∧
        (on = true → Dependency mem (V birth.id |>.getLsbD 0) (V dead.id |>.getLsbD 0)
          (V a1.id) (V a2.id) (V a0.id) X ∧
        V d.1.id = incBy (hitId (V a0.id) X) ∧ V d.2.1.id = incBy (hitSll (V a0.id) X) ∧
        V d.2.2.1.id = incBy (hitOther (V a0.id) X) ∧ V d.2.2.2.id = tagArg X)) := by
  unfold inspectPart
  dsimp only [lit, plus]
  walkStep sta hsta
  walkStep ta hta
  walkStep hit hhit
  walkStep tZ htz
  walkStep isId hid
  walkStep sll hsll
  walkStep tS hts
  walkStep isSll his
  walkStep either heither
  walkStep neither hneither
  walkStep other hother
  walkStep miss hmiss
  walkStep checkBirth hcb
  guardStep
  walkStep twice htwice
  walkStep baddr hbaddr
  loadStep byear hbyear
  walkStep _u born
  refine .pure fun _ _ _ => ?_
  walkStep checkDead hcd
  guardStep
  walkStep four hfour
  walkStep table ht
  loadStep live hlive
  walkStep raddr hra
  loadStep rank hrank
  walkStep l1 hl1
  walkStep after hafter
  walkStep pass hpass
  walkStep _u rankOk
  refine .pure fun _ _ _ => ?_
  walkStep di hdi
  walkStep ds hds
  walkStep do' ho'
  refine .pure fun _ _ _ => ?_
  dsimp only
  refine ⟨by walk_lt, by walk_lt, by walk_lt, by walk_lt, fun active => ?_⟩
  have tt : V ta.id = tagArg X := by rw [hta, hsta, et, ea]; rfl
  have htarg : (V hit.id).getLsbD 0 = hits (V a0.id) X := by rw [hhit, maskOf_getLsbD_zero, ew]; rfl
  have i : (V isId.id).getLsbD 0 = hitId (V a0.id) X := by
    rw [hid, BitVec.getLsbD_and, htarg, htz, maskOf_getLsbD_zero, tt, hz]; rfl
  have j : (V isSll.id).getLsbD 0 = hitSll (V a0.id) X := by
    rw [his, BitVec.getLsbD_and, htarg, hts, maskOf_getLsbD_zero, tt, hsll]; rfl
  have k : (V other.id).getLsbD 0 = hitOther (V a0.id) X := by
    rw [hother, BitVec.getLsbD_and, htarg, hneither, BitVec.getLsbD_not, heither, BitVec.getLsbD_or, i, j]; rfl
  refine ⟨?_, by rw [hdi, i, h1, hz]; rfl, by rw [hds, j, h1, hz]; rfl, by rw [ho', k, h1, hz]; rfl, tt⟩
  intro ne
  have out : (V miss.id).getLsbD 0 = true := by
    rw [hmiss, BitVec.getLsbD_not, htarg, hits, decide_eq_false ne]; rfl
  constructor
  · intro b
    have yes : (on && (V checkBirth.id).getLsbD 0) = true := by
      rw [hcb, BitVec.getLsbD_and, active, out, b]; rfl
    have r := born yes
    rw [hbyear yes, hbaddr, htwice, ew] at r
    exact r
  · intro d
    have yes : (on && (V checkDead.id).getLsbD 0) = true := by
      rw [hcd, BitVec.getLsbD_and, active, out, d]; rfl
    have r := rankOk yes
    rw [hpass, BitVec.getLsbD_or, hl1, hafter, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
      Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hlive yes, hrank yes, hra, ht, hfour, ew, h1] at r
    rw [infoAt, BitVec.add_zero]
    exact r

private def remapPart (a0 a1 w z one hi32 w1 tlen : Wire) (isRsm : W .mask) : SemM Wire := do
  let nws ← readWords a0 2
  let nw0 := nws[0]?.getD z
  let nw1 := nws[1]?.getD z
  let v ← andW nw0 (← lit 0xffffffff)
  let base ← addW a1 (← shlW w 2)
  requireEqW (← load base) one
  requireEqW (← load (← plus base 1)) v
  requireEqW (← load (← plus base 3)) z
  let nhi32 ← shrW nw0 32
  requireEqW (← andW nhi32 (← lit 0xffff)) (← andW hi32 (← lit 0xffff))
  let _ ← withGuard isRsm do
    requireEqW (← shrW nhi32 16) (← shrW hi32 16)
    requireEqW (← andW nw1 (← lit 0xffff)) (← andW w1 (← lit 0xffff))
    pure z
  addW a0 tlen

private theorem remapPart_bwp {a0 a1 w z one hi w1 len : Wire} {ext : W .mask}
    (ba : a0.id < n) (bb : a1.id < n) (bw : w.id < n) (bz : z.id < n) (bo : one.id < n)
    (bh : hi.id < n) (b1 : w1.id < n) (bl : len.id < n) (be : ext.id < n)
    {X : Word} (ew : V w.id = idxOf X) (hhi : V hi.id = X >>> 32)
    (ex : (V ext.id).getLsbD 0 = decide (tagOf X = 128#64)) (hz : V z.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g on n es (remapPart a0 a1 w z one hi w1 len ext)
      (fun d m _ => d.id < m ∧ V d.id = V a0.id + V len.id ∧
        (on = true → ∃ u v, Reads mem (V a0.id) u v ∧ Matches mem (V a1.id) X (V w1.id) u v)) := by
  unfold remapPart
  dsimp only [lit, plus]
  refine (readPair_bwp z (by walk_lt)).step ?_
  intro nws _ _ _ ⟨_, _, _, new⟩
  try dsimp only
  walkStep m2 hm2
  walkStep v hv
  walkStep stride hstride
  walkStep base hbase
  loadStep lv hlv
  walkStep _u lve
  walkStep aRm harm
  loadStep rm hrm
  walkStep _u rme
  walkStep aPr hapr
  loadStep priv hpriv
  walkStep _u pre
  walkStep hi' hhi'
  walkStep m3 hm3
  walkStep op' hop'
  walkStep m4 hm4
  walkStep op0 hop0
  walkStep _u same
  guardStep
  walkStep ash' hash'
  walkStep ash0 hash0
  walkStep _u sameA
  walkStep m5 hm5
  walkStep lo' hlo'
  walkStep m6 hm6
  walkStep lo0 hlo0
  walkStep _u sameB
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_addW (by walk_lt) (by walk_lt))).weaken ?_
  intro nextNew _ _ _ ⟨_, _, _, hnew⟩
  refine ⟨by walk_lt, hnew, fun enabled => ⟨_, _, new enabled, ?_⟩⟩
  have b : V base.id = V a1.id + (idxOf X <<< 2) := by rw [hbase, hstride, ew]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [infoAt, BitVec.add_zero, ← b, ← hlv enabled, lve enabled, h1]
  · rw [infoAt, ← b, ← show V aRm.id = V base.id + 1#64 from harm, ← hrm enabled, rme enabled, hv, hm2]; rfl
  · rw [infoAt, ← b, ← show V aPr.id = V base.id + 3#64 from hapr, ← hpriv enabled, pre enabled, hz]
  · have s := same enabled
    rw [hop', hop0, hhi, hhi', hm3, hm4] at s
    exact s
  · intro rsmTag
    have on' : (on && (V ext.id).getLsbD 0) = true := by rw [Bool.and_eq_true]; exact ⟨enabled, ex.trans (decide_eq_true rsmTag)⟩
    have s := sameA on'
    have t := sameB on'
    rw [hash', hash0, hhi', hhi] at s
    rw [hlo', hlo0, hm5, hm6] at t
    exact ⟨s,t⟩

end

private theorem one_less (x : Word) (h : 0 < x.toNat) : x.toNat = (x - 1#64).toNat + 1 := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem termWalk_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₃ : K 3 = walkC) :
    RegionSatisfiesContract book sponge K (SemM.regionC 3 "term_walk" 1 11 termWalk) := by
  apply regionSatisfiesContract_of_bwp
  intro mem p0 left0 cs hcs V es e0 e1 hvc
  rw [h₃]
  unfold termWalk
  dsimp only [lit, plus]
  mstep p hp
  mstep left hl
  mstep mode hm
  mstep a0 ha
  mstep a1 hb
  mstep a2 hc
  mstep c0 hs
  mstep c1 hc1
  mstep c2 hc2
  mstep c3 hc3
  mstep c4 hc4
  mstep c5 hc5
  mstep c6 hc6
  walkStep z hz
  walkStep one h1
  walkStep two h2
  walkStep three h3
  walkStep more hmore
  walkStep scan hscan
  walkStep birth hbirth
  walkStep dead hdead
  walkStep insp hinsp
  walkStep remap hremap
  guardStep
  refine (readPair_bwp z (by walk_lt)).step ?_
  intro ws _ _ _ ⟨_, _, _, old⟩
  try dsimp only
  walkStep mask hmask
  walkStep w hw
  walkStep hi hhi
  walkStep ff hff
  walkStep tag htag
  walkStep tmp htmp
  walkStep ff2 hff2
  walkStep arg harg
  walkStep flag hflag
  walkStep ext hext
  walkStep ten hten
  walkStep six hsix
  walkStep len hlen
  walkStep next hn
  let X := V (ws[0]?.getD z).id

  have ew : V w.id = idxOf X := by rw [hw, hmask]; rfl
  have et : V tag.id = tagOf X := by rw [htag, hhi, hff]; rfl
  have ea : V arg.id = argOf X := by rw [harg, htmp, hhi, hff2]; rfl
  have ex : (V ext.id).getLsbD 0 = decide (tagOf X = 128#64) := by
    rw [hext, maskOf_getLsbD_zero, et, hflag]; rfl
  have el : V len.id = widthOf X := by simp only [hlen, ex, hten, hsix, decide_eq_true_eq]; rfl
  have ehi : V hi.id = X >>> 32 := hhi
  guardStep
  refine (scanPart_bwp (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt)
    (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) ew et ea ehi ex hz h1).weaken ?_
  intro delta _ _ _ ⟨_, hscanPart⟩
  guardStep
  refine (inspectPart_bwp (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt)
    (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) ew et ea hz h1).weaken ?_
  rintro ⟨di, ds, other, ta⟩ _ _ _ ⟨bdi, bds, bot, bta, inspect⟩
  dsimp only at bdi bds bot bta inspect ⊢
  guardStep
  refine (remapPart_bwp (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt)
    (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) ew ehi ex hz h1).weaken ?_
  intro nextNew _ _ _ ⟨_, hnew, hremapPart⟩
  walkStep a' ha'
  walkStep inc0 hi0
  walkStep inc hi'
  walkStep c0' hs'
  walkStep inc1 hi1
  walkStep c1' hc1'
  walkStep inc2 hi2
  walkStep c2' hc2'
  refine .pure fun _ _ _ => ?_
  try dsimp only
  walkStep done hdone
  walkStep cScan hcsn
  refine (guardedPack (by walk_lt) ?_).step ?_
  · intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e <;> subst i <;> walk_lt
  intro rs _ _ _ ⟨_, _, hrs⟩
  walkStep cInsp hci
  refine (guardedPack (by walk_lt) ?_).step ?_
  · intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e | e | e <;> subst i <;> walk_lt
  intro ri _ _ _ ⟨_, _, hri⟩
  walkStep cRemap hcr
  refine (guardedPack (by walk_lt) ?_).step ?_
  · intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e <;> subst i <;> walk_lt
  intro rr _ _ _ ⟨_, _, hrr⟩
  walkStep r0' hr0'
  walkStep ret hret
  refine (SemBWP.of_semWP (wp_subKW (by walk_lt))).step ?_
  intro rest _ _ _ ⟨_, _, _, hrest⟩
  refine (bwp_loopW (by walk_lt) (by walk_lt) (by walk_lt) (by walk_lt) ?_ rfl).weaken ?_
  · intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e | e | e | e | e | e <;> subst i <;> walk_lt
  intro o _ _ _ ⟨last, tail⟩
  rw [e0] at hp
  rw [e1] at hl
  rw [hvc 0 (by decide)] at hm
  rw [hvc 1 (by decide)] at ha
  rw [hvc 2 (by decide)] at hb
  rw [hvc 4 (by decide)] at hs
  rw [hvc 3 (by decide)] at hc
  rw [hvc 5 (by decide)] at hc1
  rw [hvc 6 (by decide)] at hc2
  rw [hvc 7 (by decide)] at hc3
  rw [hvc 8 (by decide)] at hc4
  rw [hvc 9 (by decide)] at hc5
  rw [hvc 10 (by decide)] at hc6
  have moreBit : (V more.id).getLsbD 0 = decide (0 < left0.toNat) := by
    rw [hmore, maskOf_getLsbD_zero, hz, hl]; rfl
  have doneBit : (V done.id).getLsbD 0 = !decide (0 < left0.toNat) := by
    rw [hdone, BitVec.getLsbD_not, moreBit]; rfl
  have scanBit : (V scan.id).getLsbD 0 = decide (cs.getD 0 0#64 = 0#64) := by
    rw [hscan, maskOf_getLsbD_zero, hm, hz]; rfl
  have remapBit : (V remap.id).getLsbD 0 = decide (cs.getD 0 0#64 = 3#64) := by
    rw [hremap, maskOf_getLsbD_zero, hm, h3]; rfl
  have inspBit : (V insp.id).getLsbD 0 = (decide (cs.getD 0 0#64 = 1#64) || decide (cs.getD 0 0#64 = 2#64)) := by
    rw [hinsp, BitVec.getLsbD_or, hbirth, hdead, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hm, h1, h2]; rfl
  unfold walkC
  by_cases pos : 0 < left0.toNat
  · have moreOn := moreBit.trans (decide_eq_true pos)
    obtain ⟨_, _, call⟩ := tail moreOn
    have call := call rfl
    dsimp only at call
    have step : walkC mem _ _ _ _ := h₃ ▸ call
    simp only [walkC, vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at step
    have restN : left0.toNat = (V rest.id).toNat + 1 := by
      rw [hrest, hl, ← one_less left0 pos]
    have read := old (by rw [moreOn]; rfl)
    rw [hp] at read
    rw [restN]
    refine ⟨?_, ?_, ?_⟩
    · intro mode3
      have rmOn := remapBit.trans (decide_eq_true mode3)
      have on : (true && (V more.id).getLsbD 0 && (V remap.id).getLsbD 0) = true := by rw [moreOn, rmOn]; rfl
      obtain ⟨_, _, nr, matched⟩ := hremapPart on
      rw [ha] at nr
      rw [hb] at matched
      refine Remapped.cons read nr matched ?_
      have s := step.1 (hm.trans mode3)
      rw [hn, hp, el, ha', rmOn, ite_eq_left rfl, hnew, ha, el, hb] at s
      exact s
    · intro mode0
      have scOn := scanBit.trans (decide_eq_true mode0)
      have on : (true && (V more.id).getLsbD 0 && (V scan.id).getLsbD 0) = true := by rw [moreOn, scOn]; rfl
      obtain ⟨ok, hd⟩ := hscanPart on
      rw [ha] at ok
      refine Scanned.cons read ok ?_
      have s := step.2.1 (hm.trans mode0)
      have no : (V remap.id).getLsbD 0 = false := by rw [remapBit, mode0]; rfl
      rw [hn, hp, el, ha', no, hs', hi', scOn, hd, hs, ha] at s
      exact s
    · intro which
      have inspOn : (V insp.id).getLsbD 0 = true := by
        rw [inspBit, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact which
      have scOff : (V scan.id).getLsbD 0 = false := by rw [scanBit]; rcases which with h|h <;> rw [h] <;> rfl
      have rmOff : (V remap.id).getLsbD 0 = false := by rw [remapBit]; rcases which with h|h <;> rw [h] <;> rfl
      obtain ⟨dep, vi, vs', vot, vta⟩ := inspect (by rw [moreOn, inspOn]; rfl)
      rw [hbirth, hdead, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hm, h1, h2, hb, hc, ha] at dep
      refine Inspected.cons read dep ?_
      have s := step.2.2 (hm.symm ▸ which)
      rw [hm, hn, hp, el, ha', rmOff, hs', hi', scOff, hi0, inspOn, hc1', hi1, inspOn, hc2', hi2, inspOn,
        vi, vs', vot, vta, ew, ha, hb, hc, hs, hc1, hc2, hc5, hc6] at s
      exact s
  · have last' := last (moreBit.trans (decide_eq_false pos))
    rw [Nat.eq_zero_of_not_pos pos]
    refine ⟨?_, ?_, ?_⟩
    · intro mode3
      have r := hrr rfl (by rw [hcr, BitVec.getLsbD_and, doneBit, remapBit, mode3, decide_eq_false pos]; rfl)
      rw [last', hret, hr0', scanBit, inspBit, mode3]
      have a : spineWord mem (V rr.id) 0 = p0 := (r 0 (by simp)).trans hp
      have b : spineWord mem (V rr.id) 1 = cs.getD 1 0#64 := (r 1 (by simp)).trans ha
      change Remapped _ _ _ _ 0 (spineWord mem (V rr.id) 0) (spineWord mem (V rr.id) 1)
      rw [a,b]
      exact .nil _ _
    · intro mode0
      have r := hrs rfl (by rw [hcsn, BitVec.getLsbD_and, doneBit, scanBit, mode0, decide_eq_false pos]; rfl)
      rw [last', hret, scanBit, mode0]
      have a : spineWord mem (V rs.id) 0 = p0 := (r 0 (by simp)).trans hp
      have b : spineWord mem (V rs.id) 1 = cs.getD 4 0#64 := (r 1 (by simp)).trans hs
      change Scanned _ _ _ 0 _ (spineWord mem (V rs.id) 0) (spineWord mem (V rs.id) 1)
      rw [a,b]
      exact .nil _ _

    · intro which
      have inspOn : (V insp.id).getLsbD 0 = true := by
        rw [inspBit, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact which
      have scOff : (V scan.id).getLsbD 0 = false := by rw [scanBit]; rcases which with h|h <;> rw [h] <;> rfl
      have r := hri rfl (by rw [hci, BitVec.getLsbD_and, doneBit, inspOn, decide_eq_false pos]; rfl)
      have ends : (List.range 8).map (spineWord mem (V ri.id)) = vs V [p,c0,c1,c2,c3,c4,c5,c6] := by
        apply List.ext_getElem (by simp [vs])
        intro i hi hj
        rw [List.getElem_map, List.getElem_range, r i (by simpa using hi), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj, Option.getD_some]
      simp only [vs, List.map_cons, List.map_nil, hp, hs, hc1, hc2, hc3, hc4, hc5, hc6] at ends
      rw [last', hret, hr0', scOff, inspOn]
      simp only [Bool.false_eq_true, ↓reduceIte, ends]
      exact .nil ..

/-- The interface used three times per retained AND row, four per product.
The constant, count, both pointers and table all come from this invocation. -/
def FormRemap (mem : Heap) (p q base a b : Word) : Prop :=
  ∃ k x y, Reads mem p k x ∧ Reads mem q k y ∧ idxOf y = idxOf x ∧
    Remapped mem base (p + 12#64) (q + 12#64) (idxOf x).toNat a b

theorem checkRemapForm_bwp {book : SemBook} {K : BookContracts book} (h₃ : K 3 = walkC)
    {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {on : Bool} {n : Nat} {es : ESt}
    {p q t : Wire} (bp : p.id < n) (bq : q.id < n) (bt : t.id < n) :
    SemBWP mem sponge (ContractCallOk K mem) V g on n es (checkRemapForm p q t) (fun o m _ =>
      n ≤ m ∧ o.1.id < m ∧ o.2.id < m ∧
      (on = true → FormRemap mem (V p.id) (V q.id) (V t.id) (V o.1.id) (V o.2.id))) := by
  unfold checkRemapForm
  dsimp only [lit, plus]
  mstep z hz
  refine (readPair_bwp z (by widx)).step ?_
  intro old _ _ _ ⟨_, _, _, hold⟩
  refine (readPair_bwp z (by widx)).step ?_
  intro new _ _ _ ⟨_, _, _, hnew⟩
  mstep _u constant
  mstep mask hm
  mstep count hc
  mstep mask' hm'
  mstep count' hc'
  mstep _u counts
  mstep id3 h3
  mstep a ha
  mstep m hm3
  mstep b hb
  refine (bwp_callW (by widx) (by widx) (by widx) ?_).step ?_
  · intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e|e|e|e|e|e|e|e|e|e|e <;> subst i <;> widx
  intro ptr _ _ _ ⟨_, bptr, hcall, _⟩
  refine (unpack_bwp 2 bptr).step ?_
  intro ws _ _ _ ⟨_, bw, len, hw⟩
  match ws, len with
  | [x,y], _ =>
    refine .pure fun _ _ _ => ⟨by omega, bw x (by simp), bw y (by simp), fun active => ?_⟩
    have same := counts active
    rw [hc, hc', hm, hm'] at same
    have read := hnew active
    rw [← constant active] at read
    refine ⟨_, _, _, hold active, read, same, ?_⟩
    have call := hcall active rfl
    rw [h3] at call
    have c : walkC mem _ _ _ _ := h₃ ▸ call
    have out := c.1 hm3
    have ox : V x.id = spineWord mem (V ptr.id) 0 := hw active 0 (by decide)
    have oy : V y.id = spineWord mem (V ptr.id) 1 := hw active 1 (by decide)
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, ha, hb, hc, hm, ← ox, ← oy] at out
    exact out

#assert_std_axioms termWalk_region checkRemapForm_bwp

end PanZk.Zkvm.KernelBountyLeg

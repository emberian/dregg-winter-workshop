-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAstBase
import PanZk.Zkvm.SolanaSquaredAgileAstShape

/-!
# Region 13 constructs the expression at its input pointer

Each enabled branch constructs a name from dictionary entries, numerals and the names of
children returned by actual calls. The cost field is outside this contract.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Ast

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked Flat flat_bits flat_index)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64 exprBounded64)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.VaultFloor (Bits bitsOf)
open PanZk.ZkLean.AgileVerifier (bitsVal)

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared.Contract (withG_bwp requireLeW_bwp appM_bwp bit_mask)
open PanZk.ZkLean.KernelPrelude (k)

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}
  {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

def AstC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem p _ _ ret =>
  Dict H Q mem → Checked H Q mem p (recAt mem (mem ret).1)

private theorem sub_bwp (ih : Gives mem CallOk astId (AstC H Q))
    {self q zero : W .u64} (hk : V self.id = BitVec.ofNat 64 astId)
    (sk : self.id < n) (sq : q.id < n) (sz : zero.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (do
      let res ← callW self q zero
      let (hp, st) ← consReadW res.toConsPtr
      let h ← readD hp
      pure (h, st)) (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧
        (gVal = true → Dict H Q mem → Checked H Q mem (V q.id) (o.1.v V))) := by
  bfrag call_bwp ih hk sk sq sz (by simp) with r hr
  bstep c hc
  bfrag readD_bwp (by wlt) with d hd
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t dictOk => ?_⟩
  rw [hd t, (hc t).1]
  exact hr t dictOk

/-- Discard only the output of a computation of the cost field. -/
private theorem unused_bwp {α : Type} {m : SemM α} :
    SemBWP mem sponge CallOk V g gVal n es m (fun _ _ _ => True) :=
  ⟨fun _ _ _ _ _ _ => trivial⟩

local macro "costStep" : tactic => `(tactic| (
  refine SemBWP.step unused_bwp ?_
  intro _ _ _ _ _
  try dsimp only))

private def Test (V : Nat → Word) (w : W .mask) (P : Prop) : Prop :=
  (V w.id).getLsbD 0 = true ↔ P

/-- Read the actual comparison result against the constant tag wire. -/
private theorem test_of_eq {tag code : W .u64} {w : W .mask} {x y : Word}
    (hx : V tag.id = x) (hy : V code.id = y)
    (cmp : V w.id = maskOf (decide (V tag.id = V code.id))) : Test V w (x = y) := by
  unfold Test
  rw [cmp, hx, hy, bit_mask, decide_eq_true_eq]

private theorem test_bwp {tag : W .u64} {x : Word} (hx : V tag.id = x)
    (i : Nat) (ht : tag.id < n) :
    SemBWP mem sponge CallOk V g gVal n es
      (do eqW tag (← constW (BitVec.ofNat 64 i)))
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ Test V o (x = BitVec.ofNat 64 i)) := by
  bstep k hk
  refine (SemBWP.of_semWP (wp_eqW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, he⟩
  exact ⟨by omega, ho, test_of_eq (tag := tag) (code := k) hx hk he⟩

private theorem any_cons (a : W .mask) (xs : List (W .mask)) (P : W .mask → Prop) :
    (∃ x ∈ a :: xs, P x) ↔ P a ∨ ∃ x ∈ xs, P x := by simp

private theorem any_nil (P : W .mask → Prop) : (∃ x ∈ ([] : List (W .mask)), P x) ↔ False := by simp

private theorem any_bwp (xs : List (W .mask)) {acc : W .mask}
    (ha : acc.id < n) (hx : ∀ x ∈ xs, x.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (orAllW acc xs)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ ((V o.id).getLsbD 0 = true ↔
        (V acc.id).getLsbD 0 = true ∨ ∃ x ∈ xs, (V x.id).getLsbD 0 = true)) := by
  induction xs generalizing acc n es with
  | nil =>
    exact SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, ha, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.1 hx
    unfold orAllW
    rw [List.foldlM_cons]
    bstep a he
    refine (ih (by wlt) (fun x h => Nat.lt_of_lt_of_le (hxs x h) (by omega))).weaken ?_
    intro o _ _ _ ⟨_, ho, e⟩
    refine ⟨by omega, ho, ?_⟩
    rw [e, he, BitVec.getLsbD_or, Bool.or_eq_true, or_assoc]
    simp [List.mem_cons]

private theorem choose {x y z : Dg} {w : W .mask} {P : Prop} (t : Test V w P)
    (e : z = if (V w.id).getLsbD 0 then x else y) (R : Dg → Prop)
    (l : P → R x) (r : ¬ P → R y) : R z := by
  rw [e]
  split
  · exact l (t.mp ‹_›)
  · rename_i no
    exact r (mt t.mpr no)

private theorem app_flat {a b : Expr} (x : Flat a = true) (y : Flat b = true) :
    Flat (.app a b) = true := by simp only [Flat, x, y, Bool.and_self]

private theorem single {a : Expr} (x : Flat a = true) (c : K) :
    Flat (.app c.term a) = true := app_flat (K.flat c) x

private theorem word_bits {x : W .u64} {z : W .u64} {d : Dg}
    (h : Nm H Q d (bitsE (bitsOf ((⟨x, z, z, z⟩ : DW).v V).nat))) (hz : V z.id = 0#64) :
    Nm H Q d (bitsE (bitsOf (V x.id).toNat)) := by
  simpa only [dwv, hz, nat_word] using h

private def Unary (tag : Word) : Prop :=
  tag = 13#64 ∨ tag = 14#64 ∨ tag = 16#64

private def Binary (tag : Word) : Prop :=
  tag = 2#64 ∨ tag = 3#64 ∨ tag = 4#64 ∨ tag = 5#64 ∨ tag = 10#64 ∨ tag = 11#64 ∨
  tag = 12#64 ∨ tag = 15#64 ∨ tag = 18#64 ∨ tag = 6#64 ∨ tag = 22#64

private abbrev child (self zero q : W .u64) : SemM (DW × W .u64) := do
  let res ← callW self q zero
  let (hp, st) ← consReadW res.toConsPtr
  let h ← readD hp
  pure (h, st)

set_option maxHeartbeats 1600000 in
private theorem unary_bwp (hs : IsComp (comp H) (asked Q) sponge)
    (ih : Gives mem CallOk astId (AstC H Q)) (bits : Gives mem CallOk bitsId (BitsC H Q))
    {p : Word} {p1 aux self zero one : W .u64} {isSet isAss isLoop : W .mask}
    {mul : W .u64 → W .u64 → SemM (W .u64 × W .u64)}
    (hp : V p1.id = p + 1#64) (ha : V aux.id = (mem p).2) (hk : V self.id = BitVec.ofNat 64 astId)
    (hz : V zero.id = 0#64) (ho : V one.id = 1#64)
    (ts : Test V isSet ((mem p).1 = 13#64)) (ta : Test V isAss ((mem p).1 = 14#64))
    (tl : Test V isLoop ((mem p).1 = 16#64))
    (bp : p1.id < n) (ba : aux.id < n) (bk : self.id < n) (bz : zero.id < n) (bo : one.id < n)
    (bs : isSet.id < n) (bt : isAss.id < n) (bl : isLoop.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (do
      let (c0, c1) ← consReadW p1.toConsPtr
      let (hc, sc) ← child self zero c0
      let hSet ← withGuard isSet (appM (← constK .codeSet) hc)
      let hAss ← withGuard isAss (appM (← constK .codeAssert) hc)
      let (hLp, sLp) ← withGuard isLoop (do
        let maxLoop ← constW 256#64
        requireLeW aux maxLoop
        let bn ← bitsHashM c1 one ⟨aux, zero, zero, zero⟩
        let h1 ← appM (← constK .codeLoop) bn
        let h ← appM h1 hc
        let m ← mul aux sc
        requireEqW m.2 zero
        requireEqW (← shrW m.1 stepBits) zero
        let st ← m.1 +w one
        pure (h, st))
      let s1 ← sc +w one
      let h0 ← muxD isSet hSet hAss
      let h ← muxD isLoop hLp h0
      let s ← muxW isLoop sLp s1
      pure (h, s))
      (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ (gVal = true → Dict H Q mem →
        Unary (mem p).1 → Checked H Q mem p (o.1.v V))) := by
  bstep c ec
  bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with ch hch
  bfrag constK_bwp (H := H) (Q := Q) .codeSet with setK kset
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => Dict H Q mem → Checked H Q mem p (o.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨l, ho', e⟩
    refine ⟨l, ho', fun t d => ?_⟩
    obtain ⟨on, yes⟩ := active t
    obtain ⟨f, s, hf⟩ := hch on d
    rw [(ec on).1, show p1.toConsPtr.id = p1.id from rfl, hp] at s
    exact ⟨_, .codeSet (ts.mp yes) s, e t _ _ (K.flat .codeSet) s.flat (kset on d) hf⟩
  intro st _ _ _ ⟨_, _, est⟩
  bfrag constK_bwp (H := H) (Q := Q) .codeAssert with assK kass
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => Dict H Q mem → Checked H Q mem p (o.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨l, ho', e⟩
    refine ⟨l, ho', fun t d => ?_⟩
    obtain ⟨on, yes⟩ := active t
    obtain ⟨f, s, hf⟩ := hch on d
    rw [(ec on).1, show p1.toConsPtr.id = p1.id from rfl, hp] at s
    exact ⟨_, .codeAssert (ta.mp yes) s, e t _ _ (K.flat .codeAssert) s.flat (kass on d) hf⟩
  intro ass _ _ _ ⟨_, _, eass⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem p (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep maxLoop emax
    bfrag requireLeW_bwp (by wlt) (by wlt) with u elim
    bfrag bitsHashM_bwp bits (by wlt) (by wlt) (by dlt) with bn en
    bfrag constK_bwp (H := H) (Q := Q) .codeLoop with loopK klp
    bfrag appM_bwp hs (by dlt) (by dlt) with h1 e1
    bfrag appM_bwp hs (by dlt) (by dlt) with h2 e2
    iterate 5 costStep
    refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t d => ?_⟩
    obtain ⟨on, yes⟩ := active t
    obtain ⟨f, s, hf⟩ := hch on d
    rw [(ec on).1, show p1.toConsPtr.id = p1.id from rfl, hp] at s
    have lim := elim t
    rw [ha, emax] at lim
    have num := word_bits (en t d ho) hz
    rw [ha] at num
    have name := e1 t _ _ (K.flat .codeLoop) (flat_bits _) (klp t d) num
    exact ⟨_, .codeLoop (tl.mp yes) lim s, e2 t _ _ (single (flat_bits _) .codeLoop) s.flat name hf⟩
  intro lp _ _ _ ⟨_, _, elp⟩
  costStep
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with h0 e0
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with out eout
  costStep
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t d which => ?_⟩
  refine choose tl eout (Checked H Q mem p) (fun h => elp t (tl.mpr h) d) fun nl => ?_
  refine choose ts e0 _ (fun h => est t (ts.mpr h) d) fun ns => ?_
  exact eass t (ta.mpr ((which.resolve_left ns).resolve_right nl)) d


set_option maxHeartbeats 4500000 in
private theorem binary_bwp (hs : IsComp (comp H) (asked Q) sponge)
    (ih : Gives mem CallOk astId (AstC H Q)) (bits : Gives mem CallOk bitsId (BitsC H Q))
    (nat : Gives mem CallOk natId (NatC H Q))
    {p : Word} {p1 aux self zero one : W .u64}
    {isRd isHash isAdd isMul isEq isAnd isOr isSeq isTmsC isOp isLblC : W .mask}
    (hp : V p1.id = p + 1#64) (ha : V aux.id = (mem p).2) (hk : V self.id = BitVec.ofNat 64 astId)
    (hz : V zero.id = 0#64) (ho : V one.id = 1#64)
    (tRd : Test V isRd ((mem p).1 = 2#64))
    (tHash : Test V isHash ((mem p).1 = 3#64))
    (tAdd : Test V isAdd ((mem p).1 = 4#64))
    (tMul : Test V isMul ((mem p).1 = 5#64))
    (tEq : Test V isEq ((mem p).1 = 10#64))
    (tAnd : Test V isAnd ((mem p).1 = 11#64))
    (tOr : Test V isOr ((mem p).1 = 12#64))
    (tSeq : Test V isSeq ((mem p).1 = 15#64))
    (tTmsC : Test V isTmsC ((mem p).1 = 18#64))
    (tOp : Test V isOp ((mem p).1 = 6#64))
    (tLblC : Test V isLblC ((mem p).1 = 22#64))
    (bp : p1.id < n) (ba : aux.id < n) (bk : self.id < n) (bz : zero.id < n) (bo : one.id < n)
    (bRd : isRd.id < n) (bHash : isHash.id < n) (bAdd : isAdd.id < n)
    (bMul : isMul.id < n) (bEq : isEq.id < n) (bAnd : isAnd.id < n)
    (bOr : isOr.id < n) (bSeq : isSeq.id < n) (bTmsC : isTmsC.id < n)
    (bOp : isOp.id < n) (bLblC : isLblC.id < n)
    : SemBWP mem sponge CallOk V g gVal n es (do
      let (ca, cb) ← consReadW p1.toConsPtr
      let (ha, sa) ← child self zero ca
      let (hb, sb) ← child self zero cb
      let sum ← sa +w sb
      let sum1 ← sum +w one
      let ctor ←
        muxD isRd (← constK .tmRd) (←
        muxD isHash (← constK .tmHash) (←
        muxD isAdd (← constK .tmAdd) (←
        muxD isMul (← constK .tmMul) (←
        muxD isEq (← constK .fmEq) (←
        muxD isAnd (← constK .fmAnd) (←
        muxD isOr (← constK .fmOr) (←
        muxD isSeq (← constK .codeSeq) (←
        muxD isTmsC (← constK .tmsCons) (← constK .tmRd)))))))))
      let isOpOrLbl ← isOp ||w isLblC
      let hStd ← withGuard (← ~w isOpOrLbl) (do appM (← appM ctor ha) hb)
      let hOp ← withGuard isOp (do
        let mask8 ← constW 255#64
        let o ← aux &&w mask8
        let bl ← shrW aux 8
        let bo ← bitsHashM bl one ⟨o, zero, zero, zero⟩
        let h1 ← appM (← constK .tmOp) bo
        appM (← appM h1 ha) hb)
      let hLbl ← withGuard isLblC (do
        let nn ← natHashM aux
        let h1 ← appM (← constK .lblsCons) nn
        appM (← appM h1 ha) hb)
      let h ← muxD isOp hOp (← muxD isLblC hLbl hStd)
      let isZeroStep ← isTmsC ||w isLblC
      let s ← muxW isZeroStep (← muxW isTmsC sum zero) sum1
      pure (h, s))
      (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ (gVal = true → Dict H Q mem →
        Binary (mem p).1 → Checked H Q mem p (o.1.v V))) := by
  bstep c ec
  bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with a ea
  bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with b eb
  costStep
  costStep
  bfrag constK_bwp (H := H) (Q := Q) .tmRd with kRd eRd
  bfrag constK_bwp (H := H) (Q := Q) .tmHash with kHash eHash
  bfrag constK_bwp (H := H) (Q := Q) .tmAdd with kAdd eAdd
  bfrag constK_bwp (H := H) (Q := Q) .tmMul with kMul eMul
  bfrag constK_bwp (H := H) (Q := Q) .fmEq with kEq eEq
  bfrag constK_bwp (H := H) (Q := Q) .fmAnd with kAnd eAnd
  bfrag constK_bwp (H := H) (Q := Q) .fmOr with kOr eOr
  bfrag constK_bwp (H := H) (Q := Q) .codeSeq with kSeq eSeq
  bfrag constK_bwp (H := H) (Q := Q) .tmsCons with kTmsC eTmsC
  bfrag constK_bwp (H := H) (Q := Q) .tmRd with kDefault eDefault
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mTmsC uTmsC
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mSeq uSeq
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mOr uOr
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mAnd uAnd
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mEq uEq
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mMul uMul
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mAdd uAdd
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mHash uHash
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mRd uRd

  bstep special esp
  bstep normal en
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => Dict H Q mem → Binary (mem p).1 → Checked H Q mem p (o.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bfrag appM_bwp hs (by dlt) (by dlt) with fst ef
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, esnd⟩
    refine ⟨by omega, hout, fun t d which => ?_⟩
    obtain ⟨on, yes⟩ := active t
    obtain ⟨x, sx, nx⟩ := ea on d
    obtain ⟨y, sy, ny⟩ := eb on d
    rw [(ec on).1, show p1.toConsPtr.id = p1.id from rfl, hp] at sx
    rw [(ec on).2, show p1.toConsPtr.id = p1.id from rfl, hp] at sy
    have build : ∀ ctor : K, Shape mem p (.app (.app ctor.term x) y) →
        Nm H Q (mRd.v V) ctor.term → Checked H Q mem p (o.v V) := by
      intro ctor shape name
      have h := ef t _ _ (K.flat ctor) sx.flat name nx
      exact ⟨_, shape, esnd t _ _ (single sx.flat ctor) sy.flat h ny⟩
    have off : ¬ ((mem p).1 = 6#64 ∨ (mem p).1 = 22#64) := by
      rw [en, esp, BitVec.getLsbD_not, BitVec.getLsbD_or] at yes
      simp only [show decide (0 < 64) = true by rfl, Bool.true_and, Bool.not_eq_true',
        Bool.or_eq_false_iff] at yes
      intro h
      rcases h with h | h
      · exact absurd (tOp.mpr h) (Bool.eq_false_iff.mp yes.1)
      · exact absurd (tLblC.mpr h) (Bool.eq_false_iff.mp yes.2)
    unfold Test at tRd tHash tAdd tMul tEq tAnd tOr tSeq tTmsC
    rcases which with h | h | h | h | h | h | h | h | h | h
    · refine build .tmRd (.tmRd h sx sy) ?_
      simp only [uRd, tRd, h, ↓reduceIte]
      exact eRd on d
    · refine build .tmHash (.tmHash h sx sy) ?_
      simp only [uRd, uHash,
        tRd, tHash, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eHash on d
    · refine build .tmAdd (.tmAdd h sx sy) ?_
      simp only [uRd, uHash, uAdd,
        tRd, tHash, tAdd, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eAdd on d
    · refine build .tmMul (.tmMul h sx sy) ?_
      simp only [uRd, uHash, uAdd, uMul,
        tRd, tHash, tAdd, tMul, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eMul on d
    · refine build .fmEq (.fmEq h sx sy) ?_
      simp only [uRd, uHash, uAdd, uMul, uEq,
        tRd, tHash, tAdd, tMul, tEq, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eEq on d
    · refine build .fmAnd (.fmAnd h sx sy) ?_
      simp only [uRd, uHash, uAdd, uMul, uEq, uAnd,
        tRd, tHash, tAdd, tMul, tEq, tAnd, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eAnd on d
    · refine build .fmOr (.fmOr h sx sy) ?_
      simp only [uRd, uHash, uAdd, uMul, uEq, uAnd, uOr,
        tRd, tHash, tAdd, tMul, tEq, tAnd, tOr, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eOr on d
    · refine build .codeSeq (.codeSeq h sx sy) ?_
      simp only [uRd, uHash, uAdd, uMul, uEq, uAnd, uOr, uSeq,
        tRd, tHash, tAdd, tMul, tEq, tAnd, tOr, tSeq, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eSeq on d
    · refine build .tmsCons (.tmsCons h sx sy) ?_
      simp only [uRd, uHash, uAdd, uMul, uEq, uAnd, uOr, uSeq, uTmsC,
        tRd, tHash, tAdd, tMul, tEq, tAnd, tOr, tSeq, tTmsC, h,
        BitVec.reduceEq, ↓reduceIte]
      exact eTmsC on d

    · exact False.elim (off h)
  intro std _ _ _ ⟨_, _, estd⟩
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => Dict H Q mem → Checked H Q mem p (o.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep mask emask
    bstep opcode eop
    bstep len elen
    bfrag bitsHashM_bwp bits (by wlt) (by wlt) (by dlt) with v ev
    bfrag constK_bwp (H := H) (Q := Q) .tmOp with opK kop
    bfrag appM_bwp hs (by dlt) (by dlt) with fst ef
    bfrag appM_bwp hs (by dlt) (by dlt) with snd esnd
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, ethird⟩
    refine ⟨by omega, hout, fun t d => ?_⟩
    obtain ⟨on, yes⟩ := active t
    obtain ⟨x, sx, nx⟩ := ea on d
    obtain ⟨y, sy, ny⟩ := eb on d
    rw [(ec on).1, show p1.toConsPtr.id = p1.id from rfl, hp] at sx
    rw [(ec on).2, show p1.toConsPtr.id = p1.id from rfl, hp] at sy
    have num := word_bits (ev t d ho) hz
    rw [eop, emask, ha] at num
    have f := ef t _ _ (K.flat .tmOp) (flat_bits _) (kop t d) num
    have s := esnd t _ _ (single (flat_bits _) .tmOp) sx.flat f nx
    exact ⟨_, .tmOp (tOp.mp yes) sx sy,
      ethird t _ _ (app_flat (single (flat_bits _) .tmOp) sx.flat) sy.flat s ny⟩
  intro op _ _ _ ⟨_, _, hop⟩
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => Dict H Q mem → Checked H Q mem p (o.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bfrag natHashM_bwp nat (by wlt) with v ev
    bfrag constK_bwp (H := H) (Q := Q) .lblsCons with labelK kl
    bfrag appM_bwp hs (by dlt) (by dlt) with fst ef
    bfrag appM_bwp hs (by dlt) (by dlt) with snd esnd
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, ethird⟩
    refine ⟨by omega, hout, fun t d => ?_⟩
    obtain ⟨on, yes⟩ := active t
    obtain ⟨x, sx, nx⟩ := ea on d
    obtain ⟨y, sy, ny⟩ := eb on d
    rw [(ec on).1, show p1.toConsPtr.id = p1.id from rfl, hp] at sx
    rw [(ec on).2, show p1.toConsPtr.id = p1.id from rfl, hp] at sy
    have num := ev t d
    rw [ha] at num
    have f := ef t _ _ (K.flat .lblsCons) (flat_index _) (kl t d) num
    have s := esnd t _ _ (single (flat_index _) .lblsCons) sx.flat f nx
    exact ⟨_, .lblsCons (tLblC.mp yes) sx sy,
      ethird t _ _ (app_flat (single (flat_index _) .lblsCons) sx.flat) sy.flat s ny⟩
  intro lbl _ _ _ ⟨_, _, hlbl⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m1 e1
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with out e2
  costStep
  costStep
  costStep
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t d which => ?_⟩
  refine choose tOp e2 (Checked H Q mem p) (fun h => hop t (tOp.mpr h) d) fun noOp => ?_
  refine choose tLblC e1 _ (fun h => hlbl t (tLblC.mpr h) d) fun noLbl => ?_
  apply estd t _ d which
  rw [en, esp, BitVec.getLsbD_not, BitVec.getLsbD_or]
  have a0 := mt tOp.mp noOp
  have b0 := mt tLblC.mp noLbl
  rw [Bool.eq_false_iff.mpr a0, Bool.eq_false_iff.mpr b0]
  rfl

private theorem mux_lt {c : W .mask} {a b : W .u64} :
    SemBWP mem sponge CallOk V g gVal n es (muxW c a b) (fun o n' _ => o.id < n') :=
  ⟨fun _ _ _ _ _ _ => Nat.lt_succ_self n⟩

private theorem default_tag (x : Word) (lt : x.toNat ≤ (22#64).toNat)
    (a : x ≠ 0#64) (b : x ≠ 1#64) (c : x ≠ 8#64) (u : ¬ Unary x) (d : ¬ Binary x)
    (e : x ≠ 7#64) (f : x ≠ 20#64) (g : x ≠ 9#64) (h : x ≠ 17#64) (i : x ≠ 19#64) :
    x = 21#64 := by
  unfold Unary at u
  unfold Binary at d
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  omega

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem ast_bwp (hs : IsComp (comp H) (asked Q) sponge)
    (ih : Gives mem CallOk astId (AstC H Q)) (bits : Gives mem CallOk bitsId (BitsC H Q))
    (nat : Gives mem CallOk natId (NatC H Q)) :
    SemBWP mem sponge CallOk V ⟨2⟩ true 3 es astProg
      (fun o _ _ => AstC H Q mem (V 0) (V 1) [] (V o.id)) := by
  unfold astProg
  bstep p ep
  bstep zero hz
  bstep one ho
  bstep self hk
  bstep pair eh
  bstep maxTag emax
  bfrag requireLeW_bwp (by wlt) (by wlt) with u elim
  bstep p1 e1
  bstep p2 e2
  have ht : V pair.1.id = (mem (V p.id)).1 := eh.1
  have ha : V pair.2.id = (mem (V p.id)).2 := eh.2
  bfrag test_bwp ht 0 (by wlt) with isLit tLit
  bfrag test_bwp ht 1 (by wlt) with isReg tReg
  bfrag test_bwp ht 2 (by wlt) with isRd tRd
  bfrag test_bwp ht 3 (by wlt) with isHash tHash
  bfrag test_bwp ht 4 (by wlt) with isAdd tAdd
  bfrag test_bwp ht 5 (by wlt) with isMul tMul
  bfrag test_bwp ht 6 (by wlt) with isOp tOp
  bfrag test_bwp ht 7 (by wlt) with isSig tSig
  bfrag test_bwp ht 8 (by wlt) with isExt tExt
  bfrag test_bwp ht 9 (by wlt) with isTt tTt
  bfrag test_bwp ht 10 (by wlt) with isEq tEq
  bfrag test_bwp ht 11 (by wlt) with isAnd tAnd
  bfrag test_bwp ht 12 (by wlt) with isOr tOr
  bfrag test_bwp ht 13 (by wlt) with isSet tSet
  bfrag test_bwp ht 14 (by wlt) with isAss tAss
  bfrag test_bwp ht 15 (by wlt) with isSeq tSeq
  bfrag test_bwp ht 16 (by wlt) with isLoop tLoop
  bfrag test_bwp ht 17 (by wlt) with isTmsN tTmsN
  bfrag test_bwp ht 18 (by wlt) with isTmsC tTmsC
  bfrag test_bwp ht 19 (by wlt) with isPrtN tPrtN
  bfrag test_bwp ht 20 (by wlt) with isPrtC tPrtC
  bfrag test_bwp ht 22 (by wlt) with isLblC tLblC
  bfrag any_bwp _ (by wlt) (by
    repeat first | exact fun _ h => absurd h List.not_mem_nil
                 | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩) with isBin eBin
  have tBin : Test V isBin (Binary (mem (V p.id)).1) := by
    unfold Test at tRd tHash tAdd tMul tEq tAnd tOr tSeq tTmsC tOp tLblC ⊢
    simpa only [any_cons, any_nil, or_false, Binary, tRd, tHash, tAdd, tMul, tEq, tAnd, tOr, tSeq, tTmsC, tOp, tLblC] using eBin
  bfrag any_bwp _ (by wlt) (by
    repeat first | exact fun _ h => absurd h List.not_mem_nil
                 | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩) with isUn eUn
  have tUn : Test V isUn (Unary (mem (V p.id)).1) := by
    unfold Test at tSet tAss tLoop ⊢
    simpa only [any_cons, any_nil, or_false, Unary, tSet, tAss, tLoop] using eUn
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bfrag readD_bwp (by wlt) with v ev
    bfrag bitsHashM_bwp bits (by wlt) (by wlt) (by dlt) with num en
    bfrag constK_bwp (H := H) (Q := Q) .tmLit with ctor ec
    bfrag appM_bwp hs (by dlt) (by dlt) with h e
    refine .pure fun _ _ _ => ⟨by omega, by dlt, fun tr d => ?_⟩
    have numH := en tr d ho
    rw [ev tr, e2] at numH
    exact ⟨_, .tmLit (tLit.mp (active tr).2),
      e tr _ _ (K.flat .tmLit) (flat_bits _) (ec tr d) numH⟩
  intro nodeLit _ _ _ ⟨_, _, hLit⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bfrag natHashM_bwp nat (by wlt) with num en
    bfrag constK_bwp (H := H) (Q := Q) .tmReg with ctor ec
    bfrag appM_bwp hs (by dlt) (by dlt) with h e
    refine .pure fun _ _ _ => ⟨by omega, by dlt, fun tr d => ?_⟩
    have numH := en tr d
    rw [ha] at numH
    exact ⟨_, .tmReg (tReg.mp (active tr).2),
      e tr _ _ (K.flat .tmReg) (flat_index _) (ec tr d) numH⟩
  intro nodeReg _ _ _ ⟨_, _, hReg⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bfrag natHashM_bwp nat (by wlt) with num en
    bfrag constK_bwp (H := H) (Q := Q) .tmExt with ctor ec
    bfrag appM_bwp hs (by dlt) (by dlt) with h e
    refine .pure fun _ _ _ => ⟨by omega, by dlt, fun tr d => ?_⟩
    have numH := en tr d
    rw [ha] at numH
    exact ⟨_, .tmExt (tExt.mp (active tr).2),
      e tr _ _ (K.flat .tmExt) (flat_index _) (ec tr d) numH⟩
  intro nodeExt _ _ _ ⟨_, _, hExt⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    refine (unary_bwp hs ih bits e1 ha hk hz ho
      tSet tAss tLoop
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
    intro _ _ _ _ ⟨l, ho', h⟩
    exact ⟨l, ho', fun tr d => h tr d (tUn.mp (active tr).2)⟩
  intro nodeUn _ _ _ ⟨_, _, hUn⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    refine (binary_bwp hs ih bits nat e1 ha hk hz ho
      tRd tHash tAdd tMul tEq tAnd tOr tSeq tTmsC tOp tLblC
      (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
    intro _ _ _ _ ⟨l, ho', h⟩
    exact ⟨l, ho', fun tr d => h tr d (tBin.mp (active tr).2)⟩
  intro nodeBin _ _ _ ⟨_, _, hBin⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n')
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.1.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep c1 ec1
    bstep c2 ec2
    bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with xa hax
    bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with xb hbx
    bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with xc hcx
    bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with xd hdx
    bfrag constK_bwp (H := H) (Q := Q) .tmSig with ctor ec
    bfrag appM_bwp hs (by dlt) (by dlt) with fa ea
    bfrag appM_bwp hs (by dlt) (by dlt) with fb eb
    bfrag appM_bwp hs (by dlt) (by dlt) with fc ec'
    bfrag appM_bwp hs (by dlt) (by dlt) with fd ed
    costStep
    costStep
    costStep
    costStep
    costStep
    refine .pure fun _ _ _ => ⟨by omega, by dlt, fun tr d => ?_⟩
    obtain ⟨ya, sa, na⟩ := hax tr d
    rw [(ec1 tr).1, show p1.toConsPtr.id = p1.id from rfl, e1] at sa
    obtain ⟨yb, sb, nb⟩ := hbx tr d
    rw [(ec1 tr).2, show p1.toConsPtr.id = p1.id from rfl, e1] at sb
    obtain ⟨yc, sc, nc⟩ := hcx tr d
    rw [(ec2 tr).1, show p2.toConsPtr.id = p2.id from rfl, e2] at sc
    obtain ⟨yd, sd, nd⟩ := hdx tr d
    rw [(ec2 tr).2, show p2.toConsPtr.id = p2.id from rfl, e2] at sd
    have f := ea tr _ _ (K.flat .tmSig) sa.flat (ec tr d) na
    have g := eb tr _ _ (single sa.flat .tmSig) sb.flat f nb
    have h := ec' tr _ _ (app_flat (single sa.flat .tmSig) sb.flat) sc.flat g nc
    exact ⟨_, .tmSig (tSig.mp (active tr).2) sa sb sc sd,
      ed tr _ _ (app_flat (app_flat (single sa.flat .tmSig) sb.flat) sc.flat) sd.flat h nd⟩
  intro nodeSig _ _ _ ⟨_, _, hSig⟩
  refine SemBWP.step (withG_bwp DW.Lt
    (fun o => Dict H Q mem → Checked H Q mem (V p.id) (o.v V)) (by wlt) ?_) ?_
  · intro _ _ _ _ _ active
    bstep c ec
    bfrag readD_bwp (by wlt) with v ev
    bfrag natHashM_bwp nat (by wlt) with kind ek
    bfrag bitsHashM_bwp bits (by wlt) (by wlt) (by dlt) with cap ecap
    bfrag sub_bwp ih hk (by wlt) (by wlt) (by wlt) with rest er
    bfrag constK_bwp (H := H) (Q := Q) .portsCons with ctor ect
    bfrag appM_bwp hs (by dlt) (by dlt) with f ef
    bfrag appM_bwp hs (by dlt) (by dlt) with g eg
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, eout⟩
    refine ⟨by omega, hout, fun tr d => ?_⟩
    obtain ⟨x, sx, nx⟩ := er tr d
    rw [(ec tr).2, show p1.toConsPtr.id = p1.id from rfl, e1] at sx
    have nk := ek tr d
    have ncap := ecap tr d ho
    rw [ha] at nk
    rw [ev tr, e2] at ncap
    have fnm := ef tr _ _ (K.flat .portsCons) (flat_index _) (ect tr d) nk
    have gnm := eg tr _ _ (single (flat_index _) .portsCons) (flat_bits _) fnm ncap
    exact ⟨_, .portsCons (tPrtC.mp (active tr).2) sx,
      eout tr _ _ (app_flat (single (flat_index _) .portsCons) (flat_bits _) ) sx.flat gnm nx⟩
  intro nodePrtC _ _ _ ⟨_, _, hPrtC⟩
  bfrag constK_bwp (H := H) (Q := Q) .fmTt with nodeTt hTt
  bfrag constK_bwp (H := H) (Q := Q) .tmsNil with nodeTmsN hTmsN
  bfrag constK_bwp (H := H) (Q := Q) .portsNil with nodePrtN hPrtN
  bfrag constK_bwp (H := H) (Q := Q) .lblsNil with nodeLblN hLblN
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mPrtN uPrtN
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mTmsN uTmsN
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mTt uTt
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mPrtC uPrtC
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mSig uSig
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mBin uBin
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mUn uUn
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mExt uExt
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mReg uReg
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mLit uLit
  costStep
  costStep
  costStep
  costStep
  costStep
  costStep
  refine SemBWP.step mux_lt ?_
  intro steps _ _ _ hsteps
  bstep sh _esh
  costStep
  bfrag allocD_bwp (by dlt) with hp ehp
  bstep ret eret
  refine .pure fun _ _ _ d => ?_
  change Checked H Q mem (V 0) (recAt mem (mem (V ret.id)).1)
  rw [eret, ← ep.2]
  change Checked H Q mem (V p.id) (recAt mem (V hp.id))
  rw [ehp]
  have lim := elim
  rw [ht, emax] at lim
  refine choose tLit uLit (Checked H Q mem (V p.id)) (fun h => hLit rfl (tLit.mpr h) d) fun nLit => ?_
  refine choose tReg uReg (Checked H Q mem (V p.id)) (fun h => hReg rfl (tReg.mpr h) d) fun nReg => ?_
  refine choose tExt uExt (Checked H Q mem (V p.id)) (fun h => hExt rfl (tExt.mpr h) d) fun nExt => ?_
  refine choose tUn uUn (Checked H Q mem (V p.id)) (fun h => hUn rfl (tUn.mpr h) d) fun nUn => ?_
  refine choose tBin uBin (Checked H Q mem (V p.id)) (fun h => hBin rfl (tBin.mpr h) d) fun nBin => ?_
  refine choose tSig uSig (Checked H Q mem (V p.id)) (fun h => hSig rfl (tSig.mpr h) d) fun nSig => ?_
  refine choose tPrtC uPrtC (Checked H Q mem (V p.id)) (fun h => hPrtC rfl (tPrtC.mpr h) d) fun nPrtC => ?_
  refine choose tTt uTt (Checked H Q mem (V p.id)) (fun h => ⟨_, .fmTt h, hTt d⟩) fun nTt => ?_
  refine choose tTmsN uTmsN (Checked H Q mem (V p.id)) (fun h => ⟨_, .tmsNil h, hTmsN d⟩) fun nTmsN => ?_
  refine choose tPrtN uPrtN (Checked H Q mem (V p.id)) (fun h => ⟨_, .portsNil h, hPrtN d⟩) fun nPrtN => ?_
  exact ⟨_, .lblsNil (default_tag _ lim nLit nReg nExt nUn nBin nSig nPrtC nTt nTmsN nPrtN), hLblN d⟩

#assert_std_axioms test_of_eq ast_bwp

end PanZk.Zkvm.SolanaSquared.Agile.Ast

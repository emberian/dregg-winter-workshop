-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCRound
import Dsig.Verifier.WhirCCmp

/-! # A last opening whose leaves are sent without their pivot values binds to the round's root

`cmpCheck` recovers each opened leaf from its sent values, the fold's weights and the final
polynomial's value at the fiber's point, pushes the fiber index beside the leaf hash of the recovered
leaf, and climbs to the round's root. At the model instance:

* `recoveredOf i j`: the leaf the verifier recovers for the `j`-th opened fiber (from the proof, the
  round's challenges and the final polynomial).
* `CmpBindsAt i q n`: as `OpenBindsAt`, with the leaf hashes of the recovered leaves as the opened
  digests.
* `cmpo_step`: one step of `cmpCheck`'s loop pushes the fiber index and the leaf hash of
  `recoveredOf`.
* `cmpCheck_binds`: `cmpCheck`, when it ends live on a token that holds the round's challenges and
  the final coefficients and whose fiber indices are the round's, gives `CmpBindsAt`.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)
variable (E : List F) (Wd : List UInt64)

/-- The leaf the verifier recovers for the `j`-th opened fiber of round `i`, when the leaves are
sent without their pivot values: the sent values, and at the pivot the value that makes the fold
the final polynomial's value at the fiber's point (`recover_folded_leaf`). -/
def recoveredOf (i j : Nat) : List F :=
  recoverL
    (foldWts (rsOf words E i)
      (LawfulField.inv (ringPow (genN W words claims pf (dN words i)) ((qsOf words Wd i).getD j 0)))
      (LawfulField.inv (ringPow (genN W words claims pf (dN words i)) (2 ^ (dN words i - kN words i)))))
    (fun s => pextM W pf 5 (UInt64.ofNat i) (UInt64.ofNat (j * (2 ^ kN words i - 1) + s)))
    (UniPoly.evalCoeffs (finOf W words pf)
      ((paramsW W words claims pf).fiberPoint i ((qsOf words Wd i).getD j 0)))

/-- **The recovered leaves of round `i` bind to its root**: as `OpenBindsAt`, for the leaf hashes
of the leaves the verifier recovers. -/
def CmpBindsAt (i : UInt64) (q : Nat → Nat) (n : Nat) : Prop :=
  ∀ tree : Nat → Dg,
    (∀ p, 1 ≤ p → p < 2 ^ (dN words i.toNat - kN words i.toNat) →
      tree p = W.node (tree (2 * p)) (tree (2 * p + 1))) →
    tree 1 = rootM W pf i →
    (∀ j, j < n → W.leaf (recoveredOf W words claims pf E Wd i.toNat j)
        = tree (2 ^ (dN words i.toNat - kN words i.toNat) + q j))
      ∨ Dsig.CollisionIn (fun p : Dg × Dg => W.node p.1 p.2)
          (treePairs tree (dN words i.toNat - kN words i.toNat)
            ++ openedPairs W.node (dN words i.toNat - kN words i.toNat)
              ((List.range n).map fun j => (q j, W.leaf (recoveredOf W words claims pf E Wd i.toNat j)))
              (mrkSibs W pf i))

/-- One step of `cmpCheck`'s loop at the fiber `j`. -/
def cmpoBody (fb i cb qb j : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  let k := kOf (V W words claims pf) i
  let w := (1 : UInt64) <<< k
  let zinv := Ops.finv (V W words claims pf) (gen (V W words claims pf) k)
  let q := Ops.getW (H := V W words claims pf) t (qb + j)
  let expected := hornerC (H := V W words claims pf) t fb (finalDim (V W words claims pf))
    (fiberPt (H := V W words claims pf) i q)
  let xinv := Ops.finv (V W words claims pf)
    (fpow (V W words claims pf) (gen (V W words claims pf) (dOf (V W words claims pf) i)) q)
  let src := Ops.len (H := V W words claims pf) t
  let t := wGo (H := V W words claims pf) cb xinv zinv 0 k src (Ops.push t (Ops.one : V W words claims pf))
  let fl := Ops.len (H := V W words claims pf) t
  let t := recoverLeaf (H := V W words claims pf) i (j * (w - 1)) (fl - w) w expected t
  Ops.pushD (H := V W words claims pf) t q (Ops.leafExt (H := V W words claims pf) t fl w)

theorem cmpo_unfold (fb i cb qb nq : UInt64) (t : Tok F Dg S) (hs : cmpShapeOk (V W words claims pf) i nq = true) :
    cmpCheck (H := V W words claims pf) fb i cb qb nq t
      = rootCheck (H := V W words claims pf) i (dOf (V W words claims pf) i - kOf (V W words claims pf) i)
          (UInt64.ofNat t.ws.length) nq
          (forN (fun j t => cmpoBody W words claims pf fb i cb qb j t) 0 nq t) := by
  unfold cmpCheck
  simp only [hs, ↓reduceIte]
  rfl

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
/-- **A loop of steps that push a word and a digest each and may grow the scratch list.** -/
theorem cmpo_forN (f : UInt64 → Tok F Dg S → Tok F Dg S) (a : Nat → UInt64) (b : Nat → Dg)
    (i n : UInt64) (t : Tok F Dg S)
    (hlv : ∀ j t', (f j t').err = 0 → t'.err = 0)
    (hf : ∀ j (t' : Tok F Dg S) xs ys zs, j < n.toNat → t'.s = t.s ++ xs → t'.ws = t.ws ++ ys →
      t'.ds = t.ds ++ zs → (f (i + UInt64.ofNat j) t').err = 0 →
      ∃ xs', (f (i + UInt64.ofNat j) t').s = t'.s ++ xs' ∧ (f (i + UInt64.ofNat j) t').ws = t'.ws ++ [a j]
        ∧ (f (i + UInt64.ofNat j) t').ds = t'.ds ++ [b j])
    (hl : (forN f i n t).err = 0) :
    ∃ xs, (forN f i n t).s = t.s ++ xs ∧ (forN f i n t).ws = t.ws ++ (List.range n.toNat).map a
      ∧ (forN f i n t).ds = t.ds ++ (List.range n.toNat).map b := by
  generalize hk : n.toNat = k at hf
  induction k generalizing n with
  | zero =>
    rw [forN_zero f i n t hk]
    exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    have hk2 : (UInt64.ofNat k).toNat = k :=
      UInt64.toNat_ofNat_of_lt' (by have := n.toNat_lt; simp [UInt64.size]; omega)
    rw [forN_snoc f i n t k hk] at hl ⊢
    obtain ⟨xs, h1, h2, h3⟩ := ih (UInt64.ofNat k) (hlv _ _ hl) hk2 (fun j t' xs ys zs hj => hf j t' xs ys zs (by omega))
    obtain ⟨xs', e1, e2, e3⟩ := hf k _ xs _ _ (by omega) h1 h2 h3 hl
    refine ⟨xs ++ xs', by rw [e1, h1, List.append_assoc], ?_, ?_⟩
    · rw [e2, h2, List.range_succ, List.map_append, List.append_assoc]; rfl
    · rw [e3, h3, List.range_succ, List.map_append, List.append_assoc]; rfl

theorem cmpo_sub_sub (d k : UInt64) (h : k.toNat ≤ d.toNat) : d - (d - k) = k := by
  apply UInt64.toNat_inj.1
  have h1 : (d - k).toNat = d.toNat - k.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1]; omega)), h1]
  omega

/-- **One step of `cmpCheck`'s loop.** On a token that extends `t`, where `t` holds the round's
challenges at `cb` and the final coefficients at `fb` and the `j`-th fiber index at `qb + j`: when
the step ends live, it grew the scratch list, pushed the fiber index and, beside it, the leaf hash of
the leaf the verifier recovers. -/
theorem cmpo_step (hW : EmbHom W) (hw : wordsOk (V W words claims pf) = true)
    (fb i cb qb : UInt64) (j : Nat) (t t' : Tok F Dg S) (xs : List F) (ys : List UInt64)
    (hi : i.toNat < nR words)
    (hcb : cb.toNat + kN words i.toNat ≤ t.s.length) (hrs : sl t.s cb.toNat (kN words i.toNat) = rsOf words E i.toNat)
    (hfb : fb.toNat + fD words ≤ t.s.length) (hfin : sl t.s fb.toNat (fD words) = finOf W words pf)
    (hqj : qb.toNat + j < t.ws.length) (hwcap : t.ws.length < cap) (hj : j ≤ 1048575)
    (hq : (t.ws.getD (qb.toNat + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0)
    (hs' : t'.s = t.s ++ xs) (hws' : t'.ws = t.ws ++ ys)
    (hl : (cmpoBody W words claims pf fb i cb qb (0 + UInt64.ofNat j) t').err = 0) :
    ∃ xs', (cmpoBody W words claims pf fb i cb qb (0 + UInt64.ofNat j) t').s = t'.s ++ xs'
      ∧ (cmpoBody W words claims pf fb i cb qb (0 + UInt64.ofNat j) t').ws = t'.ws ++ [t.ws.getD (qb.toNat + j) 0]
      ∧ (cmpoBody W words claims pf fb i cb qb (0 + UInt64.ofNat j) t').ds
          = t'.ds ++ [W.leaf (recoveredOf W words claims pf E Wd i.toNat j)] := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨k1, k2, k3, _, _⟩ := hk i.toNat hi
  have hi54 : i.toNat ≤ 54 := by omega
  have hkn := fib_kOf_nat W words claims pf i hi54
  have hdn := fib_dOf_nat W words claims pf i hi54
  have hw' := fib_shl (kOf (V W words claims pf) i) (by rw [hkn]; exact k1)
  rw [hkn] at hw'
  have hwp : 2 ^ kN words i.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) k1
  have hwpos := Nat.two_pow_pos (kN words i.toNat)
  have hj1 : (0 + UInt64.ofNat j).toNat = j := by rw [UInt64.zero_add]; exact mrk_ofNat_toNat _ (by omega)
  have hqv : (qb + (0 + UInt64.ofNat j)).toNat = qb.toNat + j := by
    rw [UInt64.zero_add, toNat_add_ofNat qb j (by omega)]
  unfold cmpoBody at hl ⊢
  dsimp only at hl ⊢
  -- the word read
  have hqw : Ops.getW (H := V W words claims pf) t' (qb + (0 + UInt64.ofNat j)) = t.ws.getD (qb.toNat + j) 0 := by
    show t'.ws.getD (qb + (0 + UInt64.ofNat j)).toNat 0 = _
    rw [hqv, hws', List.getD_eq_getElem?_getD, List.getElem?_append_left hqj, ← List.getD_eq_getElem?_getD]
  rw [hqw] at hl ⊢
  generalize hqd : t.ws.getD (qb.toNat + j) 0 = q at hl ⊢ hq
  -- the frames
  have hpd := pushDM_pushedWD hl
  have h2l := hpd.live
  obtain ⟨g2l, _⟩ := cmp_recoverLeaf_grew W words claims pf _ _ _ _ _ _ h2l
  obtain ⟨⟨xw, hpw⟩, h1l, _⟩ := cmp_wGo_grew W words claims pf _ _ _ _ _ _ _ g2l
  obtain ⟨hp1, h0l, hc1⟩ := pushM_pushed h1l
  have hc' : t'.s.length < cap := by have := hp1.s; rw [this] at hc1; simp at hc1; omega
  have hs'len : t'.s.length = t.s.length + xs.length := by rw [hs', List.length_append]
  have hsrc : (Ops.len (H := V W words claims pf) t').toNat = t'.s.length := mrk_ofNat_toNat _ (by omega)
  -- the weights
  have hpush : (Ops.push (H := V W words claims pf) t' (Ops.one : V W words claims pf)).s = t'.s ++ [one] := hp1.s
  have hpushw : (Ops.push (H := V W words claims pf) t' (Ops.one : V W words claims pf)).ws = t'.ws := hp1.ws
  have hpushd : (Ops.push (H := V W words claims pf) t' (Ops.one : V W words claims pf)).ds = t'.ds := hp1.ds
  have hwg := wGo_model W words claims pf hW cb _ _ 0 (kOf (V W words claims pf) i) (Ops.len (H := V W words claims pf) t')
    (Ops.push (H := V W words claims pf) t' (Ops.one : V W words claims pf))
    (by rw [hkn]; simp; omega) (by rw [hkn, hpush]; simp; omega) hc1
    (by rw [hsrc, hpush]; simp)
    (by
      rw [hsrc, hpush]
      show sl (t'.s ++ [one]) t'.s.length 1 = [one]
      exact sl_append_right t'.s [(one : F)]) g2l
  obtain ⟨_, _, hc1', hlen1, hwts⟩ := hwg
  simp only [Nat.add_zero, show (0 : UInt64).toNat = 0 from rfl] at hlen1 hwts
  rw [hkn] at hlen1 hwts
  generalize ht1 : wGo (H := V W words claims pf) cb
    (Ops.finv (V W words claims pf)
      (fpow (V W words claims pf) (gen (V W words claims pf) (dOf (V W words claims pf) i)) q))
    (Ops.finv (V W words claims pf) (gen (V W words claims pf) (kOf (V W words claims pf) i))) 0
    (kOf (V W words claims pf) i)
    (Ops.len (H := V W words claims pf) t') (Ops.push (H := V W words claims pf) t' (Ops.one : V W words claims pf))
    = t1 at hl h2l hwts hlen1 hc1' hpw hpd ⊢
  have hfl : (Ops.len (H := V W words claims pf) t1).toNat = t1.s.length := mrk_ofNat_toNat _ (by omega)
  have hwb : (Ops.len (H := V W words claims pf) t1 - (1 : UInt64) <<< kOf (V W words claims pf) i).toNat
      = t1.s.length - 2 ^ kN words i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hfl, hw']; omega)), hfl, hw']
  have hrbase : ((0 + UInt64.ofNat j) * ((1 : UInt64) <<< kOf (V W words claims pf) i - 1)).toNat
      = j * (2 ^ kN words i.toNat - 1) := by
    have hw1 : ((1 : UInt64) <<< kOf (V W words claims pf) i - 1).toNat = 2 ^ kN words i.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hw', toNat_one]; omega)), hw', toNat_one]
    have h2 := Nat.mul_le_mul hj (show 2 ^ kN words i.toNat - 1 ≤ 2 ^ 16 by omega)
    rw [fib_mul_nat _ _ (by rw [hj1, hw1]; omega), hj1, hw1]
  -- the recovered leaf
  obtain ⟨hpr, _⟩ := recoverLeaf_model W words claims pf i _ _ _ _ t1
    (by rw [hwb, hw']; omega) hc1' (by rw [hrbase, hw']; have h2 := Nat.mul_le_mul hj (show 2 ^ kN words i.toNat - 1 ≤ 2 ^ 16 by omega); omega) h2l
  rw [hwb, hw', hrbase] at hpr
  rw [hwts] at hpr
  -- what the pieces are
  have hsl1 : sl ((t.s ++ xs) ++ [one]) cb.toNat (kN words i.toNat) = rsOf words E i.toNat := by
    rw [List.append_assoc, sl_append_left _ _ _ _ hcb]; exact hrs
  have hxinv : W.emb (Ops.finv (V W words claims pf)
        (fpow (V W words claims pf) (gen (V W words claims pf) (dOf (V W words claims pf) i)) q))
      = LawfulField.inv (ringPow (genN W words claims pf (dN words i.toNat)) ((qsOf words Wd i.toNat).getD j 0)) := by
    show W.emb (W.finv _) = _
    rw [hW.inv, emb_fpow W words claims pf hW, hq]
    unfold genN
    rw [← hdn, fib_ofNat_toNat]
  have hzinv : W.emb (Ops.finv (V W words claims pf) (gen (V W words claims pf) (kOf (V W words claims pf) i)))
      = LawfulField.inv (ringPow (genN W words claims pf (dN words i.toNat)) (2 ^ (dN words i.toNat - kN words i.toNat))) := by
    show W.emb (W.finv _) = _
    rw [hW.inv]
    congr 1
    have hdk : (dOf (V W words claims pf) i - kOf (V W words claims pf) i).toNat = dN words i.toNat - kN words i.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hkn, hdn]; exact k2)), hkn, hdn]
    have hg := emb_gen_pow W words claims pf hW (dOf (V W words claims pf) i)
      (dOf (V W words claims pf) i - kOf (V W words claims pf) i) (by rw [hdk, hdn]; omega) (by rw [hdn]; exact k3)
    rw [hdk, cmpo_sub_sub _ _ (by rw [hkn, hdn]; exact k2)] at hg
    rw [← hg]
    unfold genN
    rw [← hdn, fib_ofNat_toNat]
  have hexp : toF (hornerC (H := V W words claims pf) t' fb (finalDim (V W words claims pf))
        (fiberPt (H := V W words claims pf) i q))
      = UniPoly.evalCoeffs (finOf W words pf)
          ((paramsW W words claims pf).fiberPoint i.toNat ((qsOf words Wd i.toNat).getD j 0)) := by
    have hfd : (finalDim (V W words claims pf)).toNat = fD words := rfl
    rw [hornerC_model W words claims pf t' fb _ _ (by rw [hfd, hs', List.length_append]; omega) hc', hfd, hs',
      sl_append_left _ _ _ _ hfb, hfin, rnd_fiberPt W words claims pf hW hw i q hi, hq]
  have hrec : recoverL
        (foldWts (sl (Ops.push (H := V W words claims pf) t' (Ops.one : V W words claims pf)).s cb.toNat
          (kN words i.toNat))
          (W.emb (Ops.finv (V W words claims pf)
            (fpow (V W words claims pf) (gen (V W words claims pf) (dOf (V W words claims pf) i)) q)))
          (W.emb (Ops.finv (V W words claims pf) (gen (V W words claims pf) (kOf (V W words claims pf) i)))))
        (fun s => pextM W pf 5 i (UInt64.ofNat (j * (2 ^ kN words i.toNat - 1) + s)))
        (toF (hornerC (H := V W words claims pf) t' fb (finalDim (V W words claims pf))
          (fiberPt (H := V W words claims pf) i q)))
      = recoveredOf W words claims pf E Wd i.toNat j := by
    rw [hpush, hs', hsl1, hxinv, hzinv, hexp]
    unfold recoveredOf
    rw [fib_ofNat_toNat]
  rw [hrec] at hpr
  -- the step's result
  have hRl : (recoveredOf W words claims pf E Wd i.toNat j).length = 2 ^ kN words i.toNat := by
    unfold recoveredOf; rw [recoverL_length, foldWts_length]; simp [rsOf]
  refine ⟨[one] ++ xw ++ recoveredOf W words claims pf E Wd i.toNat j, hpd.s.trans ?_, hpd.ws.trans ?_,
    hpd.ds.trans ?_⟩
  · rw [hpr.s, hpw.s, hpush]; simp only [List.append_assoc]
  · rw [hpr.ws, hpw.ws, hpushw]
  · rw [hpr.ds, hpw.ds, hpushd]
    congr 2
    show W.leaf _ = _
    congr 1
    rw [hpr.s, hfl, hw', List.drop_left, List.take_of_length_le (Nat.le_of_eq hRl)]

theorem cmpo_live (fb i cb qb j : UInt64) (t' : Tok F Dg S)
    (hl : (cmpoBody W words claims pf fb i cb qb j t').err = 0) : t'.err = 0 := by
  unfold cmpoBody at hl
  dsimp only at hl
  have h2 := (pushDM_live hl).1
  obtain ⟨g2l, _⟩ := cmp_recoverLeaf_grew W words claims pf _ _ _ _ _ _ h2
  obtain ⟨_, h1l, _⟩ := cmp_wGo_grew W words claims pf _ _ _ _ _ _ _ g2l
  exact (pushM_pushed h1l).2.1

/-- **A last opening of leaves without their pivot values binds to the round's root.** When
`cmpCheck` ends live on a token that holds the round's challenges at `cb`, the final coefficients
at `fb`, and the round's fiber indices at `qb`, with its digest list beside its word list, the leaf
hashes of the recovered leaves bind to the round's root at those indices (`CmpBindsAt`). -/
theorem cmpCheck_binds (hW : EmbHom W) (hw : wordsOk (V W words claims pf) = true)
    (fb i cb qb nq : UInt64) (t : Tok F Dg S) (hi : i.toNat < nR words)
    (hcb : cb.toNat + kN words i.toNat ≤ t.s.length) (hrs : sl t.s cb.toNat (kN words i.toNat) = rsOf words E i.toNat)
    (hfb : fb.toNat + fD words ≤ t.s.length) (hfin : sl t.s fb.toNat (fD words) = finOf W words pf)
    (hnqq : nq.toNat = (qsOf words Wd i.toNat).length) (hnq : nq.toNat ≤ 1048575)
    (hqb : qb.toNat + nq.toNat ≤ t.ws.length) (hwc : t.ws.length < cap) (hds : t.ds.length = t.ws.length)
    (hq : ∀ j, j < nq.toNat → (t.ws.getD (qb.toNat + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0)
    (hl : (cmpCheck (H := V W words claims pf) fb i cb qb nq t).err = 0) :
    CmpBindsAt W words claims pf E Wd i (fun j => (qsOf words Wd i.toNat).getD j 0) (qsOf words Wd i.toNat).length := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨_, hr, _, _, _, _, _, _, _, _, hk, _⟩ := wordsOk_nat W words claims pf hw
  obtain ⟨k1, k2, k3, _, _⟩ := hk i.toNat hi
  have hi54 : i.toNat ≤ 54 := by omega
  have hkn := fib_kOf_nat W words claims pf i hi54
  have hdn := fib_dOf_nat W words claims pf i hi54
  intro tree htree hroot
  obtain ⟨_, hs, _⟩ := cmpCheck_frame W words claims pf _ _ _ _ _ _ hl
  rw [cmpo_unfold W words claims pf fb i cb qb nq t hs] at hl
  obtain ⟨_, _, p3⟩ := rootCheck_frame W words claims pf _ _ _ _ _ hl
  obtain ⟨xs, hS, hWs, hDs⟩ := cmpo_forN (fun j t => cmpoBody W words claims pf fb i cb qb j t)
    (fun j => t.ws.getD (qb.toNat + j) 0) (fun j => W.leaf (recoveredOf W words claims pf E Wd i.toNat j)) 0 nq t
    (fun j t' h => cmpo_live W words claims pf fb i cb qb j t' h)
    (fun j t' xs ys zs hj hs' hws' _ hlj => cmpo_step W words claims pf E Wd hW hw fb i cb qb j t t' xs ys hi
      hcb hrs hfb hfin (by omega) hwc (by omega) (hq j hj) hs' hws' hlj) p3.live
  generalize ht2 : forN (fun j t => cmpoBody W words claims pf fb i cb qb j t) 0 nq t = t2 at hl hS hWs hDs
  have hh : (dOf (V W words claims pf) i - kOf (V W words claims pf) i).toNat = dN words i.toNat - kN words i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hkn, hdn]; exact k2)), hkn, hdn]
  have hlb : (UInt64.ofNat t.ws.length).toNat = t.ws.length := mrk_ofNat_toNat _ (by omega)
  have hmap : ((List.range nq.toNat).map fun j => (t.ws.getD (qb.toNat + j) 0).toNat) = qsOf words Wd i.toNat := by
    apply List.ext_getElem
    · simp [hnqq]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [hq n (by simpa using h1), getD_lt _ _ _ h2]
  have hsl : sl t2.ws t.ws.length nq.toNat = (List.range nq.toNat).map fun j => t.ws.getD (qb.toNat + j) 0 := by
    rw [hWs]
    have := sl_append_right t.ws ((List.range nq.toNat).map fun j => t.ws.getD (qb.toNat + j) 0)
    rwa [List.length_map, List.length_range] at this
  have hb := rootCheck_bind W words claims pf i _ _ nq t2 tree hl (by rw [hh]; omega)
    (by rw [hlb, hWs]; simp) (by rw [hWs, hDs]; simp [hds])
    (by rw [hlb, hsl, List.map_map]; exact hmap ▸ qsOf_strict words Wd _)
    (by
      rw [hlb, hsl, hh]
      intro w hw'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw'
      have hj' := List.mem_range.1 hj
      show (t.ws.getD (qb.toNat + j) 0).toNat < _
      rw [hq j hj', getD_lt _ _ _ (by omega)]
      exact qsOf_lt words Wd _ k2 k3 _ (List.getElem_mem _))
    (by rw [hh]; exact htree) hroot
  obtain ⟨_, _, hb⟩ := hb
  have hwj : ∀ j, j < nq.toNat → (t2.ws.getD (t.ws.length + j) 0).toNat = (qsOf words Wd i.toNat).getD j 0 :=
    fun j hj => by rw [hWs, opn_getD_app _ _ _ _ _ hj]; exact hq j hj
  have hdj : ∀ j, j < nq.toNat →
      t2.ds.getD (t.ws.length + j) W.noDg = W.leaf (recoveredOf W words claims pf E Wd i.toNat j) :=
    fun j hj => by rw [hDs, ← hds]; exact opn_getD_app _ _ _ _ _ hj
  rw [hlb, hh] at hb
  rcases hb with hall | hcoll
  · left
    intro j hj
    show W.leaf (recoveredOf W words claims pf E Wd i.toNat j)
      = tree (2 ^ (dN words i.toNat - kN words i.toNat) + (qsOf words Wd i.toNat).getD j 0)
    rw [← hdj j (by omega), ← hwj j (by omega)]
    exact hall j (by omega)
  · right
    have hleaves : ((List.range nq.toNat).map fun j =>
        ((t2.ws.getD (t.ws.length + j) 0).toNat, t2.ds.getD (t.ws.length + j) W.noDg))
        = (List.range (qsOf words Wd i.toNat).length).map fun j =>
          ((qsOf words Wd i.toNat).getD j 0, W.leaf (recoveredOf W words claims pf E Wd i.toNat j)) := by
      rw [← hnqq]
      apply List.map_congr_left
      intro j hj
      rw [hwj j (List.mem_range.1 hj), hdj j (List.mem_range.1 hj)]
    rw [hleaves] at hcoll
    exact hcoll

end model

#assert_std_axioms cmpCheck_binds cmpo_step

end Dsig.Verifier.WhirCModel

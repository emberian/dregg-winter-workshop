-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCFibers
import Dsig.Verifier.WhirCProto

/-! # An opening of whole leaves binds to the round's root

`openCheck` pushes a round's opened values, then a leaf digest beside each fiber index, then calls
`rootCheck`. At the model instance:

* `leafDig i j`: the digest of the `j`-th opened leaf of round `i`, from the proof alone (round
  `0`: `leaf0` of its salt, base values and mask value; later rounds: `leaf` of its `2^k` values).
* `OpenBindsAt i q n`: for every tree of height `d - k` whose root is the round's root and whose
  inner nodes are the hashes of their children, the `n` opened leaf digests are the tree's at the
  leaves `q j`, or the node hash collides among the tree's child pairs and the pairs the climb
  hashed.
* `openCheck_binds`: `openCheck`, when it ends live on strictly increasing fiber indices below
  `2^(d - k)`, gives `OpenBindsAt` for them.
* `qsOf_strict`, `qsOf_lt`: a round's fiber indices increase strictly and lie below `2^(d - k)`.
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

/-- **The digest of the `j`-th opened leaf of round `i`**, from the proof: in round `0` the leaf
hash of its salt (zero-knowledge mode), its `2^k` base values and its mask value (zero-knowledge
mode); later the leaf hash of its `2^k` extension values. -/
def leafDig (i : UInt64) (j : Nat) : Dg :=
  if i.toNat = 0 then
    W.leaf0 (if words.getD 1 0 = 1 then some ((pf.rd 0).salts.getD j []) else none)
      (((pf.rd 0).base.drop (j * 2 ^ kN words 0)).take (2 ^ kN words 0))
      (if words.getD 1 0 = 1 then some ((pf.rd 0).ext.getD j zero) else none)
  else
    W.leaf ((List.range (2 ^ kN words i.toNat)).map fun s =>
      pextM W pf 5 i (UInt64.ofNat (j * 2 ^ kN words i.toNat + s)))

/-- **The opened leaves of round `i` bind to its root**: for every tree of height `d - k` whose root
is the round's root and whose inner nodes are the hashes of their children, the `n` opened leaf
digests are the tree's at the leaves `2^(d - k) + q j`, or two different pairs among the tree's
child pairs and the pairs the climb from the opened leaves hashed have one hash. -/
def OpenBindsAt (i : UInt64) (q : Nat → Nat) (n : Nat) : Prop :=
  ∀ tree : Nat → Dg,
    (∀ p, 1 ≤ p → p < 2 ^ (dN words i.toNat - kN words i.toNat) →
      tree p = W.node (tree (2 * p)) (tree (2 * p + 1))) →
    tree 1 = rootM W pf i →
    (∀ j, j < n → leafDig W words pf i j = tree (2 ^ (dN words i.toNat - kN words i.toNat) + q j))
      ∨ Dsig.CollisionIn (fun p : Dg × Dg => W.node p.1 p.2)
          (treePairs tree (dN words i.toNat - kN words i.toNat)
            ++ openedPairs W.node (dN words i.toNat - kN words i.toNat)
              ((List.range n).map fun j => (q j, leafDig W words pf i j)) (mrkSibs W pf i))

/-! ## The fiber indices -/

theorem qsOf_strict (Wd : List UInt64) (i : Nat) : (qsOf words Wd i).Pairwise (· < ·) := sortDedup_strict _

theorem qsOf_lt (Wd : List UInt64) (i : Nat) (hkd : kN words i ≤ dN words i) (hd : dN words i ≤ 54) :
    ∀ x ∈ qsOf words Wd i, x < 2 ^ (dN words i - kN words i) := by
  intro x hx
  have hx' := (mem_sortDedup x _).1 hx
  unfold rawQs at hx'
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx'
  have hdk : (UInt64.ofNat (dN words i) - UInt64.ofNat (kN words i)).toNat = dN words i - kN words i := by
    have e1 : (UInt64.ofNat (dN words i)).toNat = dN words i := mrk_ofNat_toNat _ (by omega)
    have e2 : (UInt64.ofNat (kN words i)).toNat = kN words i := mrk_ofNat_toNat _ (by omega)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e1, e2]; omega)), e1, e2]
  have hpow : 2 ^ (dN words i - kN words i) ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos := Nat.two_pow_pos (dN words i - kN words i)
  have hshl : ((1 : UInt64) <<< (UInt64.ofNat (dN words i) - UInt64.ofNat (kN words i))).toNat
      = 2 ^ (dN words i - kN words i) := by
    rw [UInt64.toNat_shiftLeft, toNat_one, hdk, Nat.mod_eq_of_lt (show dN words i - kN words i < 64 by omega),
      Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (by omega)]
  have hm : (qmask words i).toNat = 2 ^ (dN words i - kN words i) - 1 := by
    unfold qmask
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hshl, toNat_one]; omega)), hshl, toNat_one]
  show (Wd.getD (wbN words 0 i + grindsN words + j) 0 &&& qmask words i).toNat < _
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ hpos

/-! ## The opening -/

/-- The opened values pushed (`openCheck`'s first loop). -/
def opnVals (i nq : UInt64) (t : Tok F Dg S) : Tok F Dg S :=
  forN (fun j t => Ops.push (H := V W words claims pf) t
    (Ops.pext (H := V W words claims pf) (if i == 0 then 6 else 5) i j)) 0
    (nq * ((1 : UInt64) <<< kOf (V W words claims pf) i)) t

/-- The leaves pushed, a fiber index and a leaf digest each (`openCheck`'s second loop). -/
def opnDigs (i qb nq : UInt64) (t0 t1 : Tok F Dg S) : Tok F Dg S :=
  forN (fun j t => Ops.pushD (H := V W words claims pf) t (Ops.getW (H := V W words claims pf) t (qb + j))
    (if i == 0 then
      Ops.leaf0 (H := V W words claims pf) j (j * ((1 : UInt64) <<< kOf (V W words claims pf) i))
        ((1 : UInt64) <<< kOf (V W words claims pf) i)
    else Ops.leafExt (H := V W words claims pf) t
      (Ops.len (H := V W words claims pf) t0 + j * ((1 : UInt64) <<< kOf (V W words claims pf) i))
      ((1 : UInt64) <<< kOf (V W words claims pf) i))) 0 nq t1

theorem opn_unfold (i cb qb nq : UInt64) (t : Tok F Dg S) (hnc : custom (V W words claims pf) i = false)
    (hs : openShapeOk (V W words claims pf) i nq = true) :
    openCheck (H := V W words claims pf) i cb qb nq t
      = rootCheck (H := V W words claims pf) i (dOf (V W words claims pf) i - kOf (V W words claims pf) i)
          (UInt64.ofNat (opnVals W words claims pf i nq t).ws.length) nq
          (opnDigs W words claims pf i qb nq t (opnVals W words claims pf i nq t)) := by
  unfold openCheck
  simp only [hnc, hs, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem opn_slice {α : Type} (g : Nat → α) (N a b : Nat) (h : a + b ≤ N) :
    (((List.range N).map g).drop a).take b = (List.range b).map fun s => g (a + s) := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp

theorem opn_getD_app {α : Type} (l : List α) (f : Nat → α) (n j : Nat) (z : α) (hj : j < n) :
    (l ++ (List.range n).map f).getD (l.length + j) z = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hj]

/-- **An opening of whole leaves binds to the round's root.** When `openCheck` ends live on a token
with room whose words at `qb` (the `nq` fiber indices) increase strictly and lie below `2^(d - k)`,
the opened leaf digests (`leafDig`) bind to the round's root at those indices (`OpenBindsAt`). -/
theorem openCheck_binds (i cb qb nq : UInt64) (t : Tok F Dg S)
    (hnc : custom (V W words claims pf) i = false) (hi : i.toNat ≤ 54) (hk : kN words i.toNat ≤ 16)
    (hkd : kN words i.toNat ≤ dN words i.toNat) (hd : dN words i.toNat ≤ 54)
    (hnq : nq.toNat ≤ 1048575) (hqb : qb.toNat + nq.toNat ≤ t.ws.length)
    (hwc : t.ws.length < cap) (hsc : t.s.length < cap) (hds : t.ds.length = t.ws.length)
    (hinc : ((List.range nq.toNat).map fun j => (t.ws.getD (qb.toNat + j) 0).toNat).Pairwise (· < ·))
    (hlt : ∀ j, j < nq.toNat → (t.ws.getD (qb.toNat + j) 0).toNat < 2 ^ (dN words i.toNat - kN words i.toNat))
    (hl : (openCheck (H := V W words claims pf) i cb qb nq t).err = 0) :
    OpenBindsAt W words pf i (fun j => (t.ws.getD (qb.toNat + j) 0).toNat) nq.toNat := by
  have hcap : cap < 2 ^ 33 := by decide
  intro tree htree hroot
  have hs : openShapeOk (V W words claims pf) i nq = true := by
    cases h : openShapeOk (V W words claims pf) i nq
    · unfold openCheck at hl
      simp only [hnc, h, Bool.false_eq_true, ↓reduceIte] at hl
      exact absurd hl (failM_dead _ _)
    · rfl
  rw [opn_unfold W words claims pf i cb qb nq t hnc hs] at hl
  have hkn := fib_kOf_nat W words claims pf i hi
  have hdn := fib_dOf_nat W words claims pf i hi
  have hw := fib_shl (kOf (V W words claims pf) i) (by rw [hkn]; exact hk)
  rw [hkn] at hw
  have hwp : 2 ^ kN words i.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
  have hN : (nq * (1 : UInt64) <<< kOf (V W words claims pf) i).toNat = nq.toNat * 2 ^ kN words i.toNat := by
    have h2 := Nat.mul_le_mul hnq hwp
    rw [fib_mul_nat _ _ (by rw [hw]; omega), hw]
  have hh : (dOf (V W words claims pf) i - kOf (V W words claims pf) i).toNat = dN words i.toNat - kN words i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hkn, hdn]; exact hkd)), hkn, hdn]
  -- the tokens
  obtain ⟨_, _, p3⟩ := rootCheck_frame W words claims pf _ _ _ _ _ hl
  obtain ⟨_, _, p2f⟩ := fib_forN_pushD (fun j t' => Ops.getW (H := V W words claims pf) t' (qb + j)) _ _
    (fun _ _ => rfl) _ _ _ p3.live
  have ht1l : (opnVals W words claims pf i nq t).err = 0 := p2f.live
  obtain ⟨hv0, _⟩ := forN_pushed (fun j => pextM W pf (if i == 0 then 6 else 5) i j) _ (fun _ _ => rfl) _ _ t ht1l
  have hvc0 := forN_push_cap (fun j => pextM W pf (if i == 0 then 6 else 5) i j) _ (fun _ _ => rfl) _ _ t ht1l hsc
  have hv : Pushed t (opnVals W words claims pf i nq t) ((List.range (nq.toNat * 2 ^ kN words i.toNat)).map
      fun j => pextM W pf (if i == 0 then 6 else 5) i (0 + UInt64.ofNat j)) := by
    have h := hv0
    rw [hN] at h
    exact h
  have hvc : (opnVals W words claims pf i nq t).s.length < cap := hvc0
  generalize ht1 : opnVals W words claims pf i nq t = t1 at hl p3 hv hvc
  have hob : (Ops.len (H := V W words claims pf) t).toNat = t.s.length := mrk_ofNat_toNat _ (by omega)
  -- the digest loop
  have p2 := mrk_forN_pwd _ (fun j => t.ws.getD (qb.toNat + j) 0) (fun j => leafDig W words pf i j) 0 nq t1
    (fun j t' h' => (pushDM_live h').1) (fun j t' ys zs hj hp hlj => by
      have e1 : (qb + (0 + UInt64.ofNat j)).toNat = qb.toNat + j := by
        rw [UInt64.zero_add, toNat_add_ofNat qb j (by omega)]
      have hj1 : (0 + UInt64.ofNat j).toNat = j := by
        rw [UInt64.zero_add]; exact mrk_ofNat_toNat _ (by omega)
      have hjw : ((0 + UInt64.ofNat j) * (1 : UInt64) <<< kOf (V W words claims pf) i).toNat
          = j * 2 ^ kN words i.toNat := by
        have h2 := Nat.mul_le_mul (show j ≤ 1048575 by omega) hwp
        rw [fib_mul_nat _ _ (by rw [hj1, hw]; omega), hj1, hw]
      have hwd : t'.ws.getD (qb.toNat + j) 0 = t.ws.getD (qb.toNat + j) 0 := by
        rw [hp.getW (by rw [hv.ws]; omega), hv.ws]
      have hdig : (if i == 0 then
            Ops.leaf0 (H := V W words claims pf) (0 + UInt64.ofNat j)
              ((0 + UInt64.ofNat j) * ((1 : UInt64) <<< kOf (V W words claims pf) i))
              ((1 : UInt64) <<< kOf (V W words claims pf) i)
          else Ops.leafExt (H := V W words claims pf) t'
            (Ops.len (H := V W words claims pf) t + (0 + UInt64.ofNat j) * ((1 : UInt64) <<< kOf (V W words claims pf) i))
            ((1 : UInt64) <<< kOf (V W words claims pf) i)) = leafDig W words pf i j := by
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (show ((0 : UInt64) == 0) = true from rfl)]
          show leaf0M W words pf _ _ _ = _
          unfold leaf0M leafDig
          rw [if_pos (show (0 : UInt64).toNat = 0 from rfl), hj1, hjw, hw]
          all_goals rfl
        · have hi0' : (i == 0) = false := by simpa using hi0
          have hin : i.toNat ≠ 0 := fun e => hi0 (UInt64.toNat_inj.1 e)
          rw [hi0']
          show W.leaf ((t'.s.drop (Ops.len (H := V W words claims pf) t
            + (0 + UInt64.ofNat j) * ((1 : UInt64) <<< kOf (V W words claims pf) i)).toNat).take
              ((1 : UInt64) <<< kOf (V W words claims pf) i).toNat) = _
          have h2 := Nat.mul_le_mul (show j ≤ 1048575 by omega) hwp
          rw [toNat_add_lt _ _ (by rw [hob, hjw]; omega), hob, hjw, hw, hp.s, hv.s, ← List.drop_drop,
            List.drop_left, opn_slice _ _ _ _ (by
              have : (j + 1) * 2 ^ kN words i.toNat ≤ nq.toNat * 2 ^ kN words i.toNat :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega)]
          unfold leafDig
          rw [if_neg hin]
          congr 1
          apply List.map_congr_left
          intro s _
          simp only [hi0', Bool.false_eq_true, ↓reduceIte, UInt64.zero_add]
      change (pushDM t' (t'.ws.getD (qb + (0 + UInt64.ofNat j)).toNat 0) _).err = 0 at hlj
      change PushedWD t' (pushDM t' (t'.ws.getD (qb + (0 + UInt64.ofNat j)).toNat 0) _) _ _
      rw [e1, hwd] at hlj ⊢
      rw [hdig] at hlj ⊢
      exact pushDM_pushedWD hlj) (p3.live : (opnDigs W words claims pf i qb nq t t1).err = 0)
  have p2' : PushedWD t1 (opnDigs W words claims pf i qb nq t t1)
      ((List.range nq.toNat).map fun j => t.ws.getD (qb.toNat + j) 0)
      ((List.range nq.toNat).map fun j => leafDig W words pf i j) := p2
  generalize ht2 : opnDigs W words claims pf i qb nq t t1 = t2 at p2' hl
  have p2 := p2'
  have hws2 : t2.ws = t.ws ++ (List.range nq.toNat).map fun j => t.ws.getD (qb.toNat + j) 0 := by
    rw [p2.ws, hv.ws]
  have hds2 : t2.ds = t.ds ++ (List.range nq.toNat).map fun j => leafDig W words pf i j := by
    rw [p2.ds, hv.ds]
  have hlb : (UInt64.ofNat t1.ws.length).toNat = t.ws.length := by
    rw [hv.ws]; exact mrk_ofNat_toNat _ (by omega)
  have hsl : sl t2.ws t.ws.length nq.toNat = (List.range nq.toNat).map fun j => t.ws.getD (qb.toNat + j) 0 := by
    rw [hws2]
    have := sl_append_right t.ws ((List.range nq.toNat).map fun j => t.ws.getD (qb.toNat + j) 0)
    rwa [List.length_map, List.length_range] at this
  have hb := rootCheck_bind W words claims pf i _ _ nq t2 tree hl (by rw [hh]; omega)
    (by rw [hlb, hws2]; simp) (by rw [hws2, hds2]; simp [hds])
    (by rw [hlb, hsl, List.map_map]; exact hinc)
    (by
      rw [hlb, hsl, hh]
      intro w hw'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw'
      exact hlt j (List.mem_range.1 hj))
    (by rw [hh]; exact htree) hroot
  obtain ⟨_, _, hb⟩ := hb
  have hwj : ∀ j, j < nq.toNat → t2.ws.getD (t.ws.length + j) 0 = t.ws.getD (qb.toNat + j) 0 := fun j hj => by
    rw [hws2]; exact opn_getD_app _ _ _ _ _ hj
  have hdj : ∀ j, j < nq.toNat → t2.ds.getD (t.ws.length + j) W.noDg = leafDig W words pf i j := fun j hj => by
    rw [hds2, ← hds]; exact opn_getD_app _ _ _ _ _ hj
  rw [hlb, hh] at hb
  rcases hb with hall | hcoll
  · left
    intro j hj
    show leafDig W words pf i j
      = tree (2 ^ (dN words i.toNat - kN words i.toNat) + (t.ws.getD (qb.toNat + j) 0).toNat)
    rw [← hdj j hj, ← hwj j hj]
    exact hall j hj
  · right
    have hleaves : ((List.range nq.toNat).map fun j =>
        ((t2.ws.getD (t.ws.length + j) 0).toNat, t2.ds.getD (t.ws.length + j) W.noDg))
        = (List.range nq.toNat).map fun j => ((t.ws.getD (qb.toNat + j) 0).toNat, leafDig W words pf i j) := by
      apply List.map_congr_left
      intro j hj
      rw [hwj j (List.mem_range.1 hj), hdj j (List.mem_range.1 hj)]
    rw [hleaves] at hcoll
    exact hcoll

/-- `OpenBindsAt` for indices that agree on the opened leaves. -/
theorem OpenBindsAt.congr {i : UInt64} {q q' : Nat → Nat} {n : Nat} (h : ∀ j, j < n → q j = q' j)
    (hb : OpenBindsAt W words pf i q n) : OpenBindsAt W words pf i q' n := by
  intro tree ht hr
  rcases hb tree ht hr with h1 | h1
  · left
    intro j hj
    rw [← h j hj]
    exact h1 j hj
  · right
    have e : ((List.range n).map fun j => (q j, leafDig W words pf i j))
        = (List.range n).map fun j => (q' j, leafDig W words pf i j) :=
      List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)]
    rw [← e]
    exact h1

end model

#assert_std_axioms openCheck_binds qsOf_lt

end Dsig.Verifier.WhirCModel

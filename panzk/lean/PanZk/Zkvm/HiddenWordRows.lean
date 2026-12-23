-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenFinals

/-! RaggedSimdWordAndCo::verify_in at a fixed list of flat systems.
Draw τ and α, run one cubic sum-check over the tallest system, receive
all triples and record their products, draw γ and check the outer value,
then reduce all regions by one quadratic sum-check over the widest system and
receive one segment value a region. No coin between the values. -/

namespace PanZk.Zkvm.HiddenWordRows
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open HiddenQuad HiddenRowAlgebra HiddenRagged HiddenFinals HiddenWordBits WordCompile
set_option autoImplicit false
variable {R : Type} [LawfulField R]

def wordRowsProg (node : Nat → R) (nv : Nat) (qs : List Region) : VProg R (List R) :=
  coins (height qs) fun τ => .coin fun α =>
    rounds node 3 (height qs) 0 (Lin.const zero) [] fun n r red =>
      finals qs n (tailProg nv τ r α red)

def wordCoins (qs : List Region) :=
  height qs + (1 + (height qs + (1 + width qs)))

def wordBound (qs : List Region) :=
  height qs + ((qs.length - 1) + (height qs * 3 + ((3 * qs.length - 1) + width qs * 2)))

variable [DecidableEq R]

/-- A bad gate in any lane, including a padding lane, suffices. The
numerator accounts for τ, the α batch, the shared cubic rounds, the γ
batch of three sides a region and the shared quadratic rounds. -/
theorem wordRowsProg_bound (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (nv : Nat) (qs : List Region) (W : Nat → Nat) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (q : Region) (hqmem : q ∈ qs) (u : Nat) (hu : u < 2^q.h.m)
    (a : WordAndRow) (ha : a ∈ q.rows) (bad : ¬ a.Sat (words nv q.h W u)) (msg : Nat → List R → R) :
    Bound Q msg S (wordRowsProg node nv qs) 0 [] [] (wordCoins qs) (wordBound qs) := by
  obtain ⟨x,hx,ne⟩ := defect_nonzero h2 nv W q u hu a ha bad
  have hx' := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (fits hqmem).1)
  refine Bound.coins _ (mle_zero_count S hS (defect nv W q) (height qs) ⟨x,hx',ne⟩) fun τ hτ ht => ?_
  have ac := alpha_count S hS (qs.map (projected nv W τ)) (projected nv W τ q)
    (List.mem_map.mpr ⟨q,hqmem,rfl⟩) (of_decide_eq_false ht)
  rw [List.length_map] at ac
  refine Bound.coin _ ac fun α _ hα => ?_
  have hc := cube nv W τ α one qs
  rw [tuples_length S _ τ hτ,one_mul] at hc
  have hfalse : (zero : R) ≠ cubeSum (terms nv W τ α one qs) (height qs) :=
    by rw [hc]; exact Ne.symm (of_decide_eq_false hα)
  have hv := valid nv W τ α one qs
  refine Bound.rounds h2 hS node h0 h1 (deg := 3) (v := height qs) (by decide) hnd
    (Val.const [] zero) _ hv.1 hv.2 hfalse fun r hr ext f c _ vf bad' => ?_
  have le : ∀ t ∈ qs, t.v ≤ r.length := fun t ht => by rw [tuples_length S _ r hr]; exact (fits ht).1
  rw [terminal _ _ _ _ _ _ _ le,one_mul] at bad'
  refine finals_bound _ _ _ _ _ fun e fs j he ready => ?_
  rw [← he] at bad'
  have cap : height (fs.map Final.q) ≤ r.length := by rw [he, tuples_length S _ r hr]; exact Nat.le_refl _
  have fin := tail_bound (msg := msg) h2 hS nv W hq τ r α j ([] ++ τ ++ [α] ++ r)
    _ fs ready cap (vf.ext e) bad'
  have count : fs.length = qs.length := by rw [← he,List.length_map]
  rw [he,count] at fin
  exact fin

theorem rows_checked (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (nv : Nat) (qs : List Region) (W : Nat → Nat) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (cs : List (Co R (List R))) (run : HiddenBookSound.IsRun cs (wordRowsProg node nv qs) (wordCoins qs))
    {X : Nat} (cap : wordBound qs ≤ X)
    (c : WordCircuit) (h : HiddenAligned.AHost) (hm : (⟨h,c.andRows⟩ : Region) ∈ qs)
    (u : Nat) (hu : u < 2^h.m) : HiddenRows.WordRuns S Q cs X c (words nv h W u) := by
  intro a ha
  exact HiddenRows.of_run run fun bad msg =>
    (wordRowsProg_bound S hS h2 node h0 h1 hnd nv qs W Q hq _ hm u hu a ha bad msg).mono cap

/-- Bit zero of a row asserting 1 AND 1 = 0 cannot be made true by
any contents of its segment. -/
#tooth tooth_false_and : ∀ (nv : Nat) (W : Nat → Nat),
    let q : Region := ⟨⟨0,0,0,[]⟩,[⟨.const 1#64,.const 1#64,.zero⟩]⟩
    ¬ ∀ a ∈ q.rows, a.Sat (words nv q.h W 0) := by
  intro nv W q h
  have e := h _ List.mem_cons_self
  exact absurd (show (1#64 &&& 1#64) ^^^ 0#64 = 0#64 from e) (by decide)

#assert_std_axioms wordRowsProg_bound rows_checked tooth_false_and
end PanZk.Zkvm.HiddenWordRows

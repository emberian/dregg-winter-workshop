-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedKeys
import Dsig.Piop.TwistSharedLanes
import Dsig.Piop.TwistSegSound
import Dsig.Spine.ClaimBatch

/-!
# `Dsig.Piop.TwistMemPort` — a memory whose accesses are words the host already holds

The coprocessor `dsig_slab::twist::mem_port`. An access is three words of a committed host segment:
its address, the word it reads and the word it writes. Twist (`Dsig.Piop.Twist.Shared`, one address,
one word a cycle, no links) runs on virtual columns: cycle `j`'s increment is `rd_j ⊕ wr_j` of the
host's words, its read lanes are `rd_j`'s bits, and only its digits' indicators are committed, one word
of the segment `dig` a cycle. The addresses are tied to the digits by the key claim
(`Dsig.Piop.TwistSharedKeys`). The verifier turns Twist's two claims and the key claim into three
linear claims on the host (`claims`, one term a cycle and word), with the prover's value of `dig` at
the row point, and one batch (`Dsig.Spine.ClaimBatch`) reduces them to one point claim on the host.

* `rvOk_of`, `rowOk_of`, `keyOk_of`: the three linear claims, true of the host, are Twist's `RvOk` and
  `RowOk` on the virtual columns and `KeyOk`: identities, at every challenge.
* `memPort_count`, `memPort_sound`: if the challenges on which the verifier accepts and its two output
  claims are true exceed the counted share, then there are indices below `2^κ` whose addresses under
  the tables are the host's address words, and the words read and written are a run of the memory from
  `init` at those indices (`MemTwist.Reads`). The key claim adds nothing to the numerator: Twist's own
  is larger, and the two events are counted in different cases.

The Rust adds up terms that name the same word before it runs the batch (the cycles past the last
access read one word; a load's two increment terms cancel). The linear claims are the same functions
of the host, so the batch's weight at its point is the same number.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.Piop.MemTwist (TOp Reads)
open Dsig.Spine Dsig.Spine.ClaimBatch

namespace Shared

/-! ## Words as bit tables, and linear claims on them -/

section Words

variable {R : Type} [LawfulIntegralDomain R]

/-- The bits of a segment of words: bit `u` of word `a` at `u + 64 a`. -/
def wbits (h : Nat → BitVec 64) (x : Nat) : R := bitVal ((h (x / 64)).getLsbD (x % 64))

theorem wbits_at (h : Nat → BitVec 64) (a y : Nat) (hy : y < 64) : (wbits h (y + 64 * a) : R) = bitVal ((h a).getLsbD y) := by
  unfold wbits
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hy, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- The extension of a word's bits. -/
def wmle (w : BitVec 64) (x : List R) : R := mle (fun y => bitVal (w.getLsbD y)) x

/-- The segment as a table on bit strings, the batch's form. -/
def wtab (h : Nat → BitVec 64) (bs : List Bool) : R := wbits h (bitsNat bs)

theorem bitsNat_app : ∀ a b : List Bool, bitsNat (a ++ b) = bitsNat a + 2 ^ a.length * bitsNat b
  | [], b => by simp [bitsNat]
  | x :: a, b => by
    simp only [List.cons_append, bitsNat, bitsNat_app a b, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    split <;> omega

/-- The weight that reads the word `a` of `2^k`. -/
def posPairs (k a : Nat) : Weight R := (lsbBits k a).map fun b => if b then (zero, one) else (one, zero)

theorem wval_pos : ∀ (bs : List Bool) (t : List Bool → R),
    wval (bs.map fun b => if b then (zero, one) else (one, zero)) t = t bs
  | [], _ => rfl
  | b :: bs, t => by
    cases b
    · show add (mul one (wval _ fun bs => t (false :: bs))) (mul zero _) = _
      rw [wval_pos bs, one_mul, LawfulCommRing.zero_mul, add_zero]
    · show add (mul zero _) (mul one (wval _ fun bs => t (true :: bs))) = _
      rw [LawfulCommRing.zero_mul, zero_add, one_mul]; exact wval_pos bs _

theorem wval_eq_app (w : Weight R) : ∀ (x : List R) (t : List Bool → R),
    wval (eqPairs x ++ w) t = Dsig.Category.mle x (fun bs => wval w (fun cs => t (bs ++ cs)))
  | [], _ => rfl
  | r :: x, t => by
    show add (mul (sub one r) (wval (eqPairs x ++ w) _)) (mul r (wval (eqPairs x ++ w) _)) = _
    rw [wval_eq_app w x, wval_eq_app w x]
    simp only [Dsig.Category.mle, List.cons_append]
    field_alg

/-- **A term of a gather**: the extension of the word `a` at `x`. -/
theorem wval_word (h : Nat → BitVec 64) (x : List R) (hx : x.length = 6) (k a : Nat) (ha : a < 2 ^ k) :
    wval (eqPairs x ++ posPairs k a) (wtab h) = wmle (h a) x := by
  rw [wval_eq_app, mle_eq_twist]
  apply mle_congr
  intro y hy
  rw [hx] at hy ⊢
  unfold posPairs wtab
  rw [wval_pos, bitsNat_app, bitsNat_lsbBits 6 y hy, bitsNat_lsbBits k a ha, lsbBits_length]
  exact wbits_at h a y hy

theorem mle_wtab (h : Nat → BitVec 64) (ρ : List R) : Dsig.Category.mle ρ (wtab h) = mle (wbits h) ρ := by
  rw [mle_eq_twist]
  exact mle_congr _ (fun y hy => by unfold wtab; rw [bitsNat_lsbBits _ y hy])

theorem termsVal_app (m : List Bool → R) : ∀ (a b : List (R × Weight R)), termsVal m (a ++ b) = add (termsVal m a) (termsVal m b)
  | [], b => (zero_add _).symm
  | (c, w) :: a, b => by
    show add _ (termsVal m (a ++ b)) = add (add _ (termsVal m a)) (termsVal m b)
    rw [termsVal_app m a b, add_assoc]

theorem termsVal_range (m : List Bool → R) (f : Nat → R × Weight R) : ∀ n,
    termsVal m ((List.range n).map f) = sumTo (fun i => mul (f i).1 (wval (f i).2 m)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, termsVal_app, termsVal_range m f n]
    show add _ (add _ zero) = _
    rw [add_zero]; rfl

/-- `c Σ_j eq(pt, j) w_j~(x)`, `w_j` the word at `pos j`: a term a cycle. -/
def gather (k τ : Nat) (c : R) (pt : List R) (pos : Nat → Nat) (x : List R) : List (R × Weight R) :=
  (List.range (2 ^ τ)).map fun j => (mul c (eqTab pt j), eqPairs x ++ posPairs k (pos j))

theorem gather_val (h : Nat → BitVec 64) (k τ : Nat) (c : R) (pt : List R) (pos : Nat → Nat) (x : List R) (hx : x.length = 6)
    (hp : ∀ j, j < 2 ^ τ → pos j < 2 ^ k) :
    termsVal (wtab h) (gather k τ c pt pos x) = mul c (sumTo (fun j => mul (eqTab pt j) (wmle (h (pos j)) x)) (2 ^ τ)) := by
  unfold gather
  rw [termsVal_range, ← sumTo_scale]
  exact sumTo_congr _ (fun j hj => by dsimp only; rw [wval_word h x hx k _ (hp j hj), mul_assoc])

theorem gather_len (k τ : Nat) (c : R) (pt : List R) (pos : Nat → Nat) (x : List R) (hx : x.length = 6) :
    ∀ t ∈ gather k τ c pt pos x, t.2.length = 6 + k := by
  intro t ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  simp [eqPairs, posPairs, lsbBits_length, hx]

end Words

/-! ## The coprocessor -/

/-- The instance: `2^k` host words, `2^τ` cycles naming three of them each, the digits' words, the
memory's initial words by index and the tables that place an index. -/
structure MemPort (R : Type) where
  cs : List Nat
  τ : Nat
  k : Nat
  host : Nat → BitVec 64
  dig : Nat → BitVec 64
  key : Nat → Nat
  rd : Nat → Nat
  wr : Nat → Nat
  init : Nat → BitVec 64
  tabs : Nat → Nat → BitVec 64
  lw : List R

/-- A prover strategy: Twist's messages, the digits' value at the row point after them, and after `z`
the batch's rounds and the host's value. -/
structure MProver (R : Type) where
  tw : SProver R
  dig : List R → R
  round : List R → R → List R → UniPoly R
  value : List R → R → List R → R

namespace MemPort

section Defs

variable {R : Type} [LawfulField R] [DecidableEq R] (M : MemPort R) (P : MProver R)

/-- Twist's instance, its columns read off the words. -/
def inst : SInst R where
  cs := M.cs
  τ := M.τ
  ν := 0
  rv := 7
  init k := phi M.lw (M.init k)
  lw := M.lw
  Rw e := if e % 128 < 64 then add (wbits M.host (e % 128 + 64 * M.rd (e / 128))) (wbits M.host (e % 128 + 64 * M.wr (e / 128)))
    else wbits M.dig (e % 128 - 64 + 64 * (e / 128))
  Rv i := wbits M.host (i % 64 + 64 * M.rd (i / 64))
  RaBit _ _ := zero
  links := false

theorem Rv_at (j y : Nat) (hy : y < 64) : M.inst.Rv (y + 2 ^ 6 * j) = bitVal ((M.host (M.rd j)).getLsbD y) := by
  show wbits M.host ((y + 2 ^ 6 * j) % 64 + 64 * M.rd ((y + 2 ^ 6 * j) / 64)) = _
  rw [show (y + 2 ^ 6 * j) % 64 = y by omega, show (y + 2 ^ 6 * j) / 64 = j by omega, wbits_at _ _ _ hy]

theorem Rw_inc (j y : Nat) (hy : y < 64) : M.inst.Rw (y + 2 ^ 7 * j)
    = add (bitVal ((M.host (M.rd j)).getLsbD y)) (bitVal ((M.host (M.wr j)).getLsbD y)) := by
  have e1 : (y + 2 ^ 7 * j) % 128 = y := by omega
  have e2 : (y + 2 ^ 7 * j) / 128 = j := by omega
  simp only [inst, e1, e2, hy, ↓reduceIte, wbits_at _ _ _ hy]

theorem Rw_dig (j y : Nat) (hy : y < 64) : M.inst.Rw (y + 2 ^ 6 + 2 ^ 7 * j) = bitVal ((M.dig j).getLsbD y) := by
  have e1 : (y + 2 ^ 6 + 2 ^ 7 * j) % 128 = y + 64 := by omega
  have e2 : (y + 2 ^ 6 + 2 ^ 7 * j) / 128 = j := by omega
  simp only [inst, e1, e2, show ¬ (y + 64 < 64) by omega, ↓reduceIte, Nat.add_sub_cancel, wbits_at _ _ _ hy]

/-- Bit `y` of cycle `j`'s address word. -/
def keyBit (j y : Nat) : R := bitVal ((M.host (M.key j)).getLsbD y)

/-- The row point: a bit of a word, then which word (the increment or the digits). -/
def rowLo (u : List R) : List R := (V.rowPt M.inst u).take 6
def rowHi (u : List R) : R := (V.rowPt M.inst u).getD 6 zero

/-- The value of the row claim, from the sent row. -/
def rowVal (u : List R) : R := sumTo (fun e => mul (V.rowM M.inst P.tw u e) (eqTab (V.rowPt M.inst u) e)) M.inst.rowUsed

/-- **The three linear claims on the host**: the words read at `(lane, r')`, the address words at
`(z, r_6)`, the increments at the row point. -/
def claims (u z : List R) : List (LinClaim R) :=
  [(gather M.k M.τ one (V.rp M.inst u) M.rd (V.lanePt M.inst u), V.laneE M.inst P.tw u),
   (gather M.k M.τ one (V.r6 M.inst u) M.key z, M.inst.keyAt M.tabs (V.rowM M.inst P.tw u) z),
   (gather M.k M.τ (add one (M.rowHi u)) (V.r6 M.inst u) M.rd (M.rowLo u)
      ++ gather M.k M.τ (add one (M.rowHi u)) (V.r6 M.inst u) M.wr (M.rowLo u),
    add (M.rowVal P u) (mul (M.rowHi u) (P.dig u)))]

/-- Challenges: Twist's, `z`, the batch's coefficient and its rounds. -/
def len : Nat := M.inst.a7 + 6 + (6 + M.k + 1)

/-- **The verifier accepts** the challenges `t`. -/
abbrev Accepts (node : Nat → R) (t : List R) : Prop :=
  let u := t.take M.inst.a7
  let w := t.take (M.inst.a7 + 6)
  let c := t.drop (M.inst.a7 + 6)
  V.Accepts M.inst P.tw node u ∧
    batchAccepts (M.claims P u (w.drop M.inst.a7)) (P.round w) (P.value w) (c.headD zero) c.tail = true

/-- **The two output claims are true**: the digits' segment at `(rowLo, r_6)`, the host at the
batch's point. -/
abbrev Opens (t : List R) : Prop :=
  let u := t.take M.inst.a7
  let w := t.take (M.inst.a7 + 6)
  let c := t.drop (M.inst.a7 + 6)
  P.dig u = mle (wbits M.dig) (M.rowLo u ++ V.r6 M.inst u) ∧ mle (wbits M.host) c.tail = P.value w (c.headD zero) c.tail

/-- The numerator: Twist's and the batch's of three claims. -/
def errorNumerator : Nat := sharedErrorNumerator M.cs.sum M.τ 0 M.cs.length 7 6 + (2 + 2 * (6 + M.k))

/-- **A run of the memory**: the cycles' address words are the addresses of indices, at which the words
read and written are a run from `init`. -/
def Runs : Prop :=
  ∃ idx : Nat → Nat, (∀ j, j < 2 ^ M.τ → idx j < 2 ^ M.cs.sum ∧ M.host (M.key j) = tabAddr M.cs M.tabs (idx j)) ∧
    Reads M.init [] ((List.range (2 ^ M.τ)).map fun j => (⟨idx j, M.host (M.rd j), M.host (M.wr j)⟩ : TOp Nat 64))

end Defs

section Claims

variable {R : Type} [LawfulField R] [DecidableEq R] (M : MemPort R) (P : MProver R)
variable (hlw : M.lw.length = 6)
include hlw

theorem a7_eq : M.inst.a7 = M.inst.a4 + 14 := by
  have : M.inst.L = 6 := hlw
  have : M.inst.rv = 7 := rfl
  soffs

/-- The first claim is Twist's claim on the words read. -/
theorem rvOk_of (hp : ∀ j, j < 2 ^ M.τ → M.rd j < 2 ^ M.k) (u : List R) (hu : u.length = M.inst.a7)
    (h : LinClaim.Holds (wtab M.host) (gather M.k M.τ one (V.rp M.inst u) M.rd (V.lanePt M.inst u), V.laneE M.inst P.tw u)) :
    V.RvOk M.inst P.tw u := by
  have hL : M.inst.L = 6 := hlw
  have hlane : (V.lanePt M.inst u).length = 6 := by
    rw [← hL]; exact seg_length _ _ _ (by rw [hu]; soffs)
  have hrp : (V.rp M.inst u).length = M.τ := by
    unfold V.rp; rw [List.length_take, hu]; show min M.τ _ = M.τ
    have : M.inst.τ = M.τ := rfl
    soffs
  have hrho : V.rho M.inst u = [] := by unfold V.rho seg; exact List.take_zero
  unfold LinClaim.Holds at h
  rw [gather_val _ _ _ _ _ _ _ hlane hp, one_mul] at h
  show V.laneE M.inst P.tw u = mle M.inst.Rv (V.lanePt M.inst u ++ (V.rho M.inst u ++ V.rp M.inst u))
  refine h.symm.trans ?_
  rw [hrho, List.nil_append, mle_append, mle_eq_sum, hrp, hlane]
  refine sumTo_congr _ (fun j _ => ?_)
  congr 1
  refine mle_congr _ (fun y hy => ?_)
  rw [hlane] at hy
  exact (M.Rv_at j y hy).symm

omit hlw in
/-- The second claim is the key claim. -/
theorem keyOk_of (hp : ∀ j, j < 2 ^ M.τ → M.key j < 2 ^ M.k) (u z : List R) (hz : z.length = 6)
    (h : LinClaim.Holds (wtab M.host) (gather M.k M.τ one (V.r6 M.inst u) M.key z, M.inst.keyAt M.tabs (V.rowM M.inst P.tw u) z)) :
    V.KeyOk M.inst P.tw M.keyBit M.tabs u z := by
  unfold LinClaim.Holds at h
  rw [gather_val _ _ _ _ _ _ _ hz hp, one_mul] at h
  exact h

/-- The third claim and the digits' value are Twist's row claim. -/
theorem rowOk_of (h2 : Char2 R) (hr : ∀ j, j < 2 ^ M.τ → M.rd j < 2 ^ M.k) (hw : ∀ j, j < 2 ^ M.τ → M.wr j < 2 ^ M.k)
    (u : List R) (hu : u.length = M.inst.a7) (hd : P.dig u = mle (wbits M.dig) (M.rowLo u ++ V.r6 M.inst u))
    (h : LinClaim.Holds (wtab M.host) (gather M.k M.τ (add one (M.rowHi u)) (V.r6 M.inst u) M.rd (M.rowLo u)
      ++ gather M.k M.τ (add one (M.rowHi u)) (V.r6 M.inst u) M.wr (M.rowLo u), add (M.rowVal P u) (mul (M.rowHi u) (P.dig u)))) :
    V.RowOk M.inst P.tw u := by
  have hrow : (V.rowPt M.inst u).length = 7 := seg_length _ _ _ (by rw [hu]; have := M.a7_eq hlw; have : M.inst.rv = 7 := rfl; soffs)
  have hlo : (M.rowLo u).length = 6 := by unfold rowLo; rw [List.length_take, hrow]; rfl
  have hr6 : (V.r6 M.inst u).length = M.τ := seg_length _ _ _ (by rw [hu]; have := M.a7_eq hlw; soffs)
  have hsplit : V.rowPt M.inst u = M.rowLo u ++ [M.rowHi u] := by
    unfold rowLo rowHi
    rw [getD_lt _ 6 zero (by omega)]
    have := List.take_append_drop 6 (V.rowPt M.inst u)
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)] at this
    exact this.symm
  have hD : mle (wbits M.dig) (M.rowLo u ++ V.r6 M.inst u)
      = sumTo (fun j => mul (eqTab (V.r6 M.inst u) j) (wmle (M.dig j) (M.rowLo u))) (2 ^ M.τ) := by
    rw [mle_append, mle_eq_sum, hr6, hlo]
    refine sumTo_congr _ (fun j _ => ?_)
    congr 1
    refine mle_congr _ (fun y hy => ?_)
    rw [hlo] at hy
    exact wbits_at _ _ _ hy
  have hRw : mle M.inst.Rw (V.rowPt M.inst u ++ V.r6 M.inst u)
      = sumTo (fun j => mul (eqTab (V.r6 M.inst u) j) (G.blend (M.rowHi u) (add (wmle (M.host (M.rd j)) (M.rowLo u)) (wmle (M.host (M.wr j)) (M.rowLo u)))
          (wmle (M.dig j) (M.rowLo u)))) (2 ^ M.τ) := by
    rw [mle_append, mle_eq_sum, hr6, hrow]
    refine sumTo_congr _ (fun j _ => ?_)
    congr 1
    rw [hsplit, G.mle_snoc h2, hlo]
    congr 1
    · unfold wmle
      rw [← mle_add]
      refine mle_congr _ (fun y hy => ?_)
      rw [hlo] at hy
      exact M.Rw_inc j y hy
    · unfold wmle
      refine mle_congr _ (fun y hy => ?_)
      rw [hlo] at hy
      exact M.Rw_dig j y hy
  unfold LinClaim.Holds at h
  rw [termsVal_app, gather_val _ _ _ _ _ _ _ hlo hr, gather_val _ _ _ _ _ _ _ hlo hw, hd, hD] at h
  show M.rowVal P u = _
  rw [hRw]
  have hsum : sumTo (fun j => mul (eqTab (V.r6 M.inst u) j) (G.blend (M.rowHi u) (add (wmle (M.host (M.rd j)) (M.rowLo u)) (wmle (M.host (M.wr j)) (M.rowLo u)))
          (wmle (M.dig j) (M.rowLo u)))) (2 ^ M.τ)
      = add (add (mul (add one (M.rowHi u)) (sumTo (fun j => mul (eqTab (V.r6 M.inst u) j) (wmle (M.host (M.rd j)) (M.rowLo u))) (2 ^ M.τ)))
          (mul (add one (M.rowHi u)) (sumTo (fun j => mul (eqTab (V.r6 M.inst u) j) (wmle (M.host (M.wr j)) (M.rowLo u))) (2 ^ M.τ))))
        (mul (M.rowHi u) (sumTo (fun j => mul (eqTab (V.r6 M.inst u) j) (wmle (M.dig j) (M.rowLo u))) (2 ^ M.τ))) := by
    rw [← sumTo_scale, ← sumTo_scale, ← sumTo_scale, ← sumTo_add, ← sumTo_add]
    refine sumTo_congr _ (fun j _ => ?_)
    unfold G.blend
    simp only [left_distrib]
    ac_rfl
  rw [hsum, h, add_assoc, add_self_char2 h2, add_zero]

end Claims

/-! ## Soundness -/

section Sound

variable {R : Type} [LawfulField R] [DecidableEq R] (M : MemPort R) (P : MProver R)

theorem bit_cases (b : Bool) : (bitVal b : R) = zero ∨ (bitVal b : R) = one := by cases b <;> simp [bitVal]

theorem bitVal_inj (hne : (one : R) ≠ zero) {p q : Bool} (h : (bitVal p : R) = bitVal q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h hne | exact absurd h.symm hne

theorem Rw_bit (h2 : Char2 R) (e : Nat) : M.inst.Rw e = zero ∨ M.inst.Rw e = one := by
  show (if _ then _ else _) = zero ∨ (if _ then _ else _) = one
  split
  · unfold wbits; rw [← bitVal_xor h2]; exact bit_cases _
  · exact bit_cases _

/-- The columns of a word are its bits, so the accesses of Twist's trace are the host's words. -/
theorem ops_eq (h2 : Char2 R) (hlw : M.lw.length = 6) (hne : (one : R) ≠ zero) : M.inst.ops
    = (List.range (2 ^ M.τ)).map fun j => (⟨M.inst.base j, M.host (M.rd j), M.host (M.wr j)⟩ : TOp Nat 64) := by
  have hdec : ∀ b : Bool, decide ((bitVal b : R) = one) = b := by
    intro b; cases b <;> simp [bitVal, Ne.symm hne]
  have hL : M.inst.L = 6 := hlw
  have hW : M.inst.W = 64 := by unfold SInst.W; rw [hL]
  unfold SInst.ops
  have hn : M.inst.n = 1 := rfl
  rw [hn, Nat.mul_one]
  refine List.map_congr_left (fun j _ => ?_)
  have hrd : M.inst.rdBV 0 j = M.host (M.rd j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro y hy
    unfold SInst.rdBV
    rw [getLsbD_bvOf _ _ hy, hL, hn, Nat.zero_add, Nat.one_mul, M.Rv_at j y hy, hdec]
  have hinc : M.inst.incBV 0 j = M.host (M.rd j) ^^^ M.host (M.wr j) := by
    apply BitVec.eq_of_getLsbD_eq
    intro y hy
    unfold SInst.incBV SInst.row
    rw [getLsbD_bvOf _ _ hy, hW, Nat.mul_zero, Nat.zero_add, show M.inst.rv = 7 from rfl, M.Rw_inc j y hy, ← bitVal_xor h2, hdec,
      BitVec.getLsbD_xor]
  show (⟨M.inst.base (j / M.inst.n) + j % M.inst.n, M.inst.rdBV (j % M.inst.n) (j / M.inst.n),
    M.inst.rdBV (j % M.inst.n) (j / M.inst.n) ^^^ M.inst.incBV (j % M.inst.n) (j / M.inst.n)⟩ : TOp Nat 64) = _
  rw [hn, Nat.div_one, Nat.mod_one, hrd, hinc, Nat.add_zero, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The challenges of the batch as its coefficient and its point. -/
theorem count_pairs (S : List R) (n : Nat) (Q : R → List R → Bool) :
    ((tuples S (n + 1)).filter (fun c => Q (c.headD zero) c.tail)).length
      = ((coinPairs S (tuples S n)).filter (fun p => Q p.1 p.2)).length := by
  have h : tuples S (n + 1) = (coinPairs S (tuples S n)).map (fun p => p.1 :: p.2) := by
    simp only [tuples, coinPairs, List.map_flatMap, List.map_map]; rfl
  rw [h, List.filter_map, List.length_map]; rfl

/-- **Words that are no run of the memory are caught.** If no indices make the host's words a run
(`Runs`), the challenges on which the verifier accepts and both output claims are true number at most
`errorNumerator · |S|^(n - 1)`. -/
theorem memPort_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (M.inst.redDeg + 1)) (hd : 0 < M.cs.length) (hw : ∀ i, i < M.cs.length → 0 < M.cs.getD i 0)
    (hrow : M.inst.rowUsed ≤ 128) (hlw : M.lw.length = 6) (hinj : ∀ b : BitVec 64, phi M.lw b = zero → b = 0#64)
    (hpos : ∀ j, j < 2 ^ M.τ → M.key j < 2 ^ M.k ∧ M.rd j < 2 ^ M.k ∧ M.wr j < 2 ^ M.k) (hbad : ¬ M.Runs) :
    ((tuples S M.len).filter (fun t => decide (M.Accepts P node t ∧ M.Opens P t))).length * S.length
      ≤ M.errorNumerator * S.length ^ M.len := by
  have hne : (one : R) ≠ zero := Ne.symm LawfulIntegralDomain.zero_ne_one
  have hL : M.inst.L = 6 := hlw
  let A (w : List R) : Prop := V.Accepts M.inst P.tw node (w.take M.inst.a7) ∧ V.ClaimsHold M.inst P.tw (w.take M.inst.a7) ∧
    V.KeyOk M.inst P.tw M.keyBit M.tabs (w.take M.inst.a7) (w.drop M.inst.a7)
  have hn0 : M.inst.n ≤ 2 ^ M.inst.wd 0 := Nat.two_pow_pos _
  have hbits : M.inst.Bits := fun _ _ _ _ _ _ => M.Rw_bit h2 _
  -- Before the batch: Twist's count, or the key claim's.
  have hA : ((tuples S (M.inst.a7 + 6)).filter (fun w => decide (A w))).length * S.length
      ≤ sharedErrorNumerator M.cs.sum M.τ 0 M.cs.length 7 6 * S.length ^ (M.inst.a7 + 6) := by
    by_cases hG : M.inst.Good
    · have hr := M.inst.good_reads h2 hlw M.init (fun _ => rfl) (fun _ _ _ _ _ _ => bit_cases _) (fun _ _ _ _ _ _ => M.Rw_bit h2 _) hinj hG
      rw [M.ops_eq h2 hlw hne] at hr
      obtain ⟨j, hj, hkj⟩ : ∃ j, j < 2 ^ M.τ ∧ M.host (M.key j) ≠ tabAddr M.cs M.tabs (M.inst.base j) :=
        Classical.byContradiction fun hno => hbad ⟨M.inst.base, fun j hj => ⟨M.inst.base_lt hne hG.1 j hj,
          Classical.byContradiction fun h => hno ⟨j, hj, h⟩⟩, hr⟩
      obtain ⟨y, hy, hky⟩ : ∃ y, y < 64 ∧ (M.host (M.key j)).getLsbD y ≠ (tabAddr M.cs M.tabs (M.inst.base j)).getLsbD y :=
        Classical.byContradiction fun hno => hkj (BitVec.eq_of_getLsbD_eq fun y hy =>
          Classical.byContradiction fun h => hno ⟨y, hy, h⟩)
      have hk := V.key_count M.inst P.tw S hS hrow M.keyBit M.tabs j y hj hy (by
        rw [M.inst.keyOfRow_unit h2 hne hG.1 M.tabs j hj y]
        exact fun h => hky (bitVal_inj hne h))
      refine count_weaken S _ _ _ _ ?_ (count_mono S _ _ _ _ (fun w _ h => ?_) hk)
      · rw [sharedErrorNumerator_eq]
        have e1 : M.inst.τ = M.τ := rfl
        have e2 : M.inst.rv = 7 := rfl
        rw [e1, e2]; generalize M.τ * max (M.cs.length + 1) 3 = X; omega
      · obtain ⟨_, ⟨hrowk, _⟩, hkey⟩ := of_decide_eq_true h
        exact decide_eq_true ⟨hrowk, hkey⟩
    · have ht := twist_shared_sound M.inst h2 S hS node h0 h1 hnd hd hw hn0 hrow hbits P.tw hG
      rw [hL] at ht
      refine count_mono S _ _ _ (fun w => decide (V.Accepts M.inst P.tw node (w.take M.inst.a7) ∧ V.ClaimsHold M.inst P.tw (w.take M.inst.a7)))
        (fun w _ h => ?_) (count_pad_right S M.inst.a7 6 _ (fun u => decide (V.Accepts M.inst P.tw node u ∧ V.ClaimsHold M.inst P.tw u)) _
          (fun p hp s _ => by simp only [List.take_left' (tuples_length S _ p hp)]) ht)
      obtain ⟨ha, hc, _⟩ := of_decide_eq_true h
      exact decide_eq_true ⟨ha, hc⟩
  refine count_compose S (M.inst.a7 + 6) (6 + M.k + 1) _ _ (fun w => decide (A w)) _ hA (fun w hwm hAw => ?_)
  have hwl : w.length = M.inst.a7 + 6 := tuples_length S _ w hwm
  have hul : (w.take M.inst.a7).length = M.inst.a7 := by rw [List.length_take]; omega
  have hzl : (w.drop M.inst.a7).length = 6 := by rw [List.length_drop]; omega
  have hloz : (M.rowLo (w.take M.inst.a7)).length = 6 := by
    unfold rowLo
    rw [List.length_take, show (V.rowPt M.inst (w.take M.inst.a7)).length = 7 from
      seg_length _ _ _ (by rw [hul]; have := M.a7_eq hlw; have : M.inst.rv = 7 := rfl; soffs)]
    rfl
  have hlane : (V.lanePt M.inst (w.take M.inst.a7)).length = 6 := by
    rw [← hL]; exact seg_length _ _ _ (by rw [hul]; soffs)
  by_cases hC : V.Accepts M.inst P.tw node (w.take M.inst.a7) ∧
      P.dig (w.take M.inst.a7) = mle (wbits M.dig) (M.rowLo (w.take M.inst.a7) ++ V.r6 M.inst (w.take M.inst.a7))
  · obtain ⟨hacc, hdig⟩ := hC
    have hfalse : ∃ c ∈ M.claims P (w.take M.inst.a7) (w.drop M.inst.a7), ¬ c.Holds (wtab M.host) := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ c ∈ M.claims P (w.take M.inst.a7) (w.drop M.inst.a7), c.Holds (wtab M.host) :=
        fun c hc => Classical.byContradiction fun h => hno ⟨c, hc, h⟩
      refine of_decide_eq_false hAw ⟨hacc, ⟨?_, ?_, fun q hq => absurd hq ?_⟩, ?_⟩
      · exact M.rowOk_of P hlw h2 (fun j hj => (hpos j hj).2.1) (fun j hj => (hpos j hj).2.2) _ hul hdig (hall _ (by simp [claims]))
      · exact M.rvOk_of P hlw (fun j hj => (hpos j hj).2.1) _ hul (hall _ (by simp [claims]))
      · show ¬ q < 0
        omega
      · exact M.keyOk_of P (fun j hj => (hpos j hj).1) _ _ hzl (hall _ (by simp [claims]))
    have hlen : ∀ c ∈ M.claims P (w.take M.inst.a7) (w.drop M.inst.a7), ∀ t ∈ c.1, t.2.length = 6 + M.k := by
      intro c hc t ht
      simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact gather_len _ _ _ _ _ _ hlane t ht
      · exact gather_len _ _ _ _ _ _ hzl t ht
      · rcases List.mem_append.mp ht with ht | ht <;> exact gather_len _ _ _ _ _ _ hloz t ht
    have hb := claim_batch_sound S hS (6 + M.k) (wtab M.host) _ hlen hfalse (P.round w) (P.value w)
    rw [← count_pairs S (6 + M.k) (fun η ρ => batchAccepts (M.claims P (w.take M.inst.a7) (w.drop M.inst.a7)) (P.round w) (P.value w) η ρ
      && decide (Dsig.Category.mle ρ (wtab M.host) = P.value w η ρ))] at hb
    have he : ((M.claims P (w.take M.inst.a7) (w.drop M.inst.a7)).length - 1) * S.length + S.length * ((6 + M.k) * 2)
        = (2 + 2 * (6 + M.k)) * S.length := by
      show (3 - 1) * S.length + _ = _
      rw [Nat.mul_comm (6 + M.k) 2, Nat.mul_comm S.length, ← Nat.add_mul]
    rw [he, Nat.mul_assoc, ← Nat.pow_succ'] at hb
    refine count_mono S _ _ _ _ (fun c hc h => ?_) hb
    obtain ⟨⟨_, hacc2⟩, _, hval⟩ := of_decide_eq_true h
    have e1 : (w ++ c).take M.inst.a7 = w.take M.inst.a7 := List.take_append_of_le_length (by omega)
    rw [e1, List.take_left' hwl, List.drop_left' hwl] at hacc2
    rw [List.take_left' hwl, List.drop_left' hwl] at hval
    rw [Bool.and_eq_true]
    exact ⟨hacc2, decide_eq_true (by rw [mle_wtab]; exact hval)⟩
  · have : (tuples S (6 + M.k + 1)).filter (fun c => decide (M.Accepts P node (w ++ c) ∧ M.Opens P (w ++ c))) = [] :=
      List.filter_eq_nil_iff.mpr (fun c _ h => by
        obtain ⟨⟨ha, _⟩, hdig, _⟩ := of_decide_eq_true h
        have e1 : (w ++ c).take M.inst.a7 = w.take M.inst.a7 := List.take_append_of_le_length (by omega)
        rw [e1] at ha hdig
        exact hC ⟨ha, hdig⟩)
    rw [this]; simp

end Sound

open Dsig.BinField in
/-- **An accepted memory port is a run of the memory**, at a challenge field with the Rust lane
weights: if the challenges on which the verifier accepts and the digits' and the host's output claims
are true exceed `errorNumerator · |F|^(n - 1)`, the host's words are a run (`Runs`). -/
theorem memPort_sound (F : ChallengeField) (M : MemPort F.E) (P : MProver F.E) (hlw : M.lw = lwF F) (node : Nat → F.E)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node (M.inst.redDeg + 1)) (hd : 0 < M.cs.length)
    (hw : ∀ i, i < M.cs.length → 0 < M.cs.getD i 0) (hrow : M.inst.rowUsed ≤ 128)
    (hpos : ∀ j, j < 2 ^ M.τ → M.key j < 2 ^ M.k ∧ M.rd j < 2 ^ M.k ∧ M.wr j < 2 ^ M.k)
    (hcount : M.errorNumerator * F.elems.length ^ M.len
      < ((tuples F.elems M.len).filter (fun t => decide (M.Accepts P node t ∧ M.Opens P t))).length * F.elems.length) :
    M.Runs :=
  Classical.byContradiction fun hbad => absurd
    (M.memPort_count P F.char2 F.elems F.nodup_elems node h0 h1 hnd hd hw hrow (by rw [hlw]; rfl)
      (fun b hb => lanes_indep F b (by rw [← hlw]; exact hb)) hpos hbad) (Nat.not_le.mpr hcount)

end MemPort

#assert_std_axioms wval_word gather_val MemPort.rvOk_of MemPort.keyOk_of MemPort.rowOk_of MemPort.ops_eq MemPort.memPort_count
  MemPort.memPort_sound

end Shared

end Dsig.Piop.Twist

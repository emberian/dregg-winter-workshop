import Dsig.Curves.EdGroup
import Dsig.Curves.Core
import Dsig.Sidecar.Prime

/-!
# `Dsig.Sidecar.Ed25519Batch` — many Ed25519 signatures from one random combination

For a signature with key `A`, nonce point `R`, scalar `s` and challenge `k`, let

  `T = [s] B + [k] (-A) - R`.

Strict verification (`Core`) is `T = O` together with the decodings, `s < ℓ` and the small-order
checks. A batch checks one combination `Σ z_i T_i = O` (`wsum`) with `z_i` drawn after the
signatures are committed. `batch_sound`: if every fast row's `A` and `R` are `[8]` of curve
points (so, with `B`, they lie in the subgroup that `ℓ` kills, and so does each `T_i`), then
either every row satisfies `Core`, or there is a row `j` such that, whatever the other `z_i`,
at most one `z_j < ℓ` makes the combination vanish. Drawing `z_j` uniformly from `M ≤ ℓ` values
therefore passes a batch with some `Core` false with probability at most `1 / M`.

Rows with `fast = false` are not in the combination; for them `Core` is a hypothesis, which the
per-signature circuit (`Dsig.Sidecar.Ed25519.ed25519Sidecar_batch_sound`) discharges. A row whose
`A` or `R` has a component of order 2, 4 or 8 has no `[8]` preimage and takes that path.

The group facts come from `EdGroup.GroupLaw` (discharged by `DsigReal.EdGroup.groupLaw`, Mathlib)
and the primality of `ℓ` (`hl`); `ladder_repr`, `ladderOf_repr` and `core_of_T` relate the
projective ladder that `Core` states to the group law.
-/

namespace Dsig.Sidecar.Ed25519Batch

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.Edwards Dsig.Curves.Verify Dsig.Curves.Ladder
open Dsig.Curves.Core Dsig.Curves.EdGroup
open Dsig.Sidecar.Prime (IsPrime)

set_option autoImplicit false

/-! ## Group algebra from `GroupLaw` -/

theorem zero_on : onC zero := by unfold onC OnCurve zero; decide

theorem neg_on {a : Aff} (h : onC a) : onC (neg a) := by
  obtain ⟨x, y⟩ := a
  unfold onC OnCurve neg at *
  have e : (0 - x) * (0 - x) = x * x := by grind
  simp only [e]; exact h

section Algebra

variable (hG : GroupLaw)
include hG

theorem add_zero' {a : Aff} (h : onC a) : add a zero = a := by
  rw [hG.add_comm _ _ h zero_on, hG.zero_add _ h]

theorem nsmul_on : ∀ (n : Nat) {a : Aff}, onC a → onC (nsmul n a)
  | 0, _, _ => zero_on
  | n + 1, _, h => hG.add_on _ _ (nsmul_on n h) h

theorem nsmul_add {a : Aff} (h : onC a) : ∀ m n, nsmul (m + n) a = add (nsmul m a) (nsmul n a)
  | m, 0 => (add_zero' hG (nsmul_on hG m h)).symm
  | m, n + 1 => by
    show add (nsmul (m + n) a) a = add (nsmul m a) (add (nsmul n a) a)
    rw [nsmul_add h m n, hG.add_assoc _ _ _ (nsmul_on hG m h) (nsmul_on hG n h) h]

theorem nsmul_one {a : Aff} (h : onC a) : nsmul 1 a = a := hG.zero_add _ h

theorem nsmul_zero_pt : ∀ n, nsmul n zero = zero
  | 0 => rfl
  | n + 1 => by
    show add (nsmul n zero) zero = zero
    rw [nsmul_zero_pt n]; exact hG.zero_add _ zero_on

theorem nsmul_mul {a : Aff} (h : onC a) : ∀ m n, nsmul (m * n) a = nsmul m (nsmul n a)
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | m + 1, n => by
    rw [Nat.succ_mul, nsmul_add hG h, nsmul_mul h m n]; rfl

theorem add_add_add_comm {a b c d : Aff} (ha : onC a) (hb : onC b) (hc : onC c) (hd : onC d) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [hG.add_assoc _ _ _ ha hb (hG.add_on _ _ hc hd), ← hG.add_assoc _ _ _ hb hc hd,
    hG.add_comm b c hb hc, hG.add_assoc _ _ _ hc hb hd,
    ← hG.add_assoc _ _ _ ha hc (hG.add_on _ _ hb hd)]

theorem nsmul_add_pt {a b : Aff} (ha : onC a) (hb : onC b) :
    ∀ n, nsmul n (add a b) = add (nsmul n a) (nsmul n b)
  | 0 => (hG.zero_add _ zero_on).symm
  | n + 1 => by
    show add (nsmul n (add a b)) (add a b) = add (add (nsmul n a) a) (add (nsmul n b) b)
    rw [nsmul_add_pt ha hb n, add_add_add_comm hG (nsmul_on hG n ha) (nsmul_on hG n hb) ha hb]

/-- `a + c = b + c` gives `a = b`. -/
theorem add_right_cancel {a b c : Aff} (ha : onC a) (hb : onC b) (hc : onC c)
    (h : add a c = add b c) : a = b := by
  have e : add (add a c) (neg c) = add (add b c) (neg c) := by rw [h]
  rw [hG.add_assoc _ _ _ ha hc (neg_on hc), hG.add_assoc _ _ _ hb hc (neg_on hc),
    hG.add_comm c (neg c) hc (neg_on hc), hG.neg_add _ hc, add_zero' hG ha, add_zero' hG hb] at e
  exact e

/-- `ℓ` kills `-a` when it kills `a`. -/
theorem nsmul_neg_zero {a : Aff} (h : onC a) {n : Nat} (hn : nsmul n a = zero) : nsmul n (neg a) = zero := by
  have e := nsmul_add_pt hG (neg_on h) h n
  rw [hG.neg_add _ h, nsmul_zero_pt hG, hn, add_zero' hG (nsmul_on hG n (neg_on h))] at e
  exact e.symm

/-- `[a] P + [b] Q + [c] S`. -/
def lc (P Q S : Aff) (a b c : Nat) : Aff := add (nsmul a P) (add (nsmul b Q) (nsmul c S))

variable {P Q S : Aff} (hP : onC P) (hQ : onC Q) (hS : onC S)
include hP hQ hS

theorem lc_on (a b c : Nat) : onC (lc P Q S a b c) :=
  hG.add_on _ _ (nsmul_on hG a hP) (hG.add_on _ _ (nsmul_on hG b hQ) (nsmul_on hG c hS))

theorem lc_add (a b c a' b' c' : Nat) :
    add (lc P Q S a b c) (lc P Q S a' b' c') = lc P Q S (a + a') (b + b') (c + c') := by
  unfold lc
  rw [add_add_add_comm hG (nsmul_on hG a hP) (hG.add_on _ _ (nsmul_on hG b hQ) (nsmul_on hG c hS))
      (nsmul_on hG a' hP) (hG.add_on _ _ (nsmul_on hG b' hQ) (nsmul_on hG c' hS)),
    add_add_add_comm hG (nsmul_on hG b hQ) (nsmul_on hG c hS) (nsmul_on hG b' hQ) (nsmul_on hG c' hS),
    ← nsmul_add hG hP, ← nsmul_add hG hQ, ← nsmul_add hG hS]

theorem lc_nsmul (m a b c : Nat) : nsmul m (lc P Q S a b c) = lc P Q S (m * a) (m * b) (m * c) := by
  unfold lc
  rw [nsmul_add_pt hG (nsmul_on hG a hP) (hG.add_on _ _ (nsmul_on hG b hQ) (nsmul_on hG c hS)),
    nsmul_add_pt hG (nsmul_on hG b hQ) (nsmul_on hG c hS), ← nsmul_mul hG hP, ← nsmul_mul hG hQ,
    ← nsmul_mul hG hS]

omit hP hQ hS in
theorem lc_zero : lc P Q S 0 0 0 = zero := by
  unfold lc; show add zero (add zero zero) = zero; rw [hG.zero_add _ zero_on, hG.zero_add _ zero_on]

omit hQ hS in
theorem lc_P : lc P Q S 1 0 0 = P := by
  unfold lc; rw [nsmul_one hG hP]; show add P (add zero zero) = P
  rw [hG.zero_add _ zero_on, add_zero' hG hP]

omit hP hS in
theorem lc_Q : lc P Q S 0 1 0 = Q := by
  unfold lc; rw [nsmul_one hG hQ]; show add zero (add Q zero) = Q
  rw [add_zero' hG hQ, hG.zero_add _ hQ]

omit hP hQ in
theorem lc_S : lc P Q S 0 0 1 = S := by
  unfold lc; rw [nsmul_one hG hS]; show add zero (add zero S) = S
  rw [hG.zero_add _ hS, hG.zero_add _ hS]

/-- `[a] ([x] P + [y] Q + [z] S) + [c] Q + [d] S`. -/
theorem lc_lc (x y z a c d : Nat) :
    lc (lc P Q S x y z) Q S a c d = lc P Q S (a * x + 0) (a * y + c) (a * z + d) := by
  have e : add (nsmul c Q) (nsmul d S) = lc P Q S 0 c d := by
    unfold lc; exact (hG.zero_add _ (hG.add_on _ _ (nsmul_on hG _ hQ) (nsmul_on hG _ hS))).symm
  show add (nsmul a (lc P Q S x y z)) (add (nsmul c Q) (nsmul d S)) = _
  rw [lc_nsmul hG hP hQ hS, e, lc_add hG hP hQ hS]

end Algebra

/-! ## The ladder computes `[s] B + [k] (-A)` -/

/-- The ladder over affine points. -/
def pickA (e0 e1 e2 e3 : Aff) (sb kb : Bool) : Aff :=
  if kb then (if sb then e3 else e2) else (if sb then e1 else e0)

def ladA (e0 e1 e2 e3 : Aff) : Aff → List (Bool × Bool) → Aff
  | q, [] => q
  | q, (sb, kb) :: bs => ladA e0 e1 e2 e3 (add (add q q) (pickA e0 e1 e2 e3 sb kb)) bs

/-- The scalars a list of bit pairs, most significant first, spells. -/
def sv : List (Bool × Bool) → Nat
  | [] => 0
  | (sb, _) :: bs => (if sb then 1 else 0) * 2 ^ bs.length + sv bs

def kv : List (Bool × Bool) → Nat
  | [] => 0
  | (_, kb) :: bs => (if kb then 1 else 0) * 2 ^ bs.length + kv bs

/-- **The projective ladder represents the affine one.** -/
theorem ladder_repr (hG : GroupLaw) {E0 E1 E2 E3 : Pt} {e0 e1 e2 e3 : Aff}
    (o0 : onC e0) (o1 : onC e1) (o2 : onC e2) (o3 : onC e3)
    (r0 : EdGroup.Repr E0 e0) (r1 : EdGroup.Repr E1 e1) (r2 : EdGroup.Repr E2 e2) (r3 : EdGroup.Repr E3 e3) :
    ∀ (l : List (Bool × Bool)) (Q : Pt) (q : Aff), onC q → EdGroup.Repr Q q →
      EdGroup.Repr (ladder E0 E1 E2 E3 Q l) (ladA e0 e1 e2 e3 q l) ∧ onC (ladA e0 e1 e2 e3 q l)
  | [], _, _, hq, rq => ⟨rq, hq⟩
  | (sb, kb) :: bs, Q, q, hq, rq => by
    have hp : onC (pickA e0 e1 e2 e3 sb kb) ∧ EdGroup.Repr (pick E0 E1 E2 E3 sb kb) (pickA e0 e1 e2 e3 sb kb) := by
      cases sb <;> cases kb
      · exact ⟨o0, r0⟩
      · exact ⟨o2, r2⟩
      · exact ⟨o1, r1⟩
      · exact ⟨o3, r3⟩
    exact ladder_repr hG o0 o1 o2 o3 r0 r1 r2 r3 bs _ _
      (hG.add_on _ _ (hG.add_on _ _ hq hq) hp.1)
      (hG.add_repr _ _ _ _ (hG.add_on _ _ hq hq) hp.1 (hG.dbl_repr _ _ hq rq) hp.2)

/-- **The affine ladder from `q` over the table `O, B, -A, B - A`** is `[2^|l|] q + [sv l] B +
[kv l] (-A)`. -/
theorem ladA_lc (hG : GroupLaw) {b na : Aff} (hb : onC b) (hna : onC na) :
    ∀ (l : List (Bool × Bool)) (q : Aff), onC q →
      ladA zero b na (add b na) q l = lc q b na (2 ^ l.length) (sv l) (kv l)
  | [], q, hq => by
    show q = lc q b na 1 0 0
    rw [lc_P (Q := b) (S := na) hG hq]
  | (sb, kb) :: bs, q, hq => by
    have hpick : pickA zero b na (add b na) sb kb =
        lc q b na 0 (if sb then 1 else 0) (if kb then 1 else 0) := by
      cases sb <;> cases kb
      · exact (lc_zero (P := q) (Q := b) (S := na) hG).symm
      · exact (lc_S (P := q) (Q := b) hG hna).symm
      · exact (lc_Q (P := q) (S := na) hG hb).symm
      · have e := lc_add hG hq hb hna 0 1 0 0 0 1
        rw [lc_Q (P := q) (S := na) hG hb, lc_S (P := q) (Q := b) hG hna] at e
        exact e
    have hq2 : add q q = lc q b na (1 + 1) (0 + 0) (0 + 0) := by
      rw [← lc_add hG hq hb hna, lc_P (Q := b) (S := na) hG hq]
    have hq'eq : add (add q q) (pickA zero b na (add b na) sb kb) =
        lc q b na (1 + 1 + 0) (0 + 0 + (if sb then 1 else 0)) (0 + 0 + (if kb then 1 else 0)) := by
      rw [hq2, hpick, lc_add hG hq hb hna]
    have hq' : onC (add (add q q) (pickA zero b na (add b na) sb kb)) := by
      rw [hq'eq]; exact lc_on hG hq hb hna _ _ _
    show ladA zero b na (add b na) (add (add q q) (pickA zero b na (add b na) sb kb)) bs = _
    rw [ladA_lc hG hb hna bs _ hq', hq'eq, lc_lc hG hq hb hna]
    have hm : 2 ^ (bs.length + 1) = 2 ^ bs.length * 2 := Nat.pow_succ ..
    cases sb <;> cases kb <;>
      simp only [sv, kv, List.length_cons, hm, Bool.false_eq_true, ite_true, ite_false] <;>
      congr 1 <;> omega

theorem sv_scalarPairs (s k : Nat) : ∀ n, sv ((List.range n).reverse.map fun i => (s.testBit i, k.testBit i)) = s % 2 ^ n
  | 0 => by simp [sv, Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, sv,
      sv_scalarPairs s k n, List.length_map, List.length_reverse, List.length_range, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ n) with h | h <;> simp [h, Nat.add_comm]

theorem kv_scalarPairs (s k : Nat) : ∀ n, kv ((List.range n).reverse.map fun i => (s.testBit i, k.testBit i)) = k % 2 ^ n
  | 0 => by simp [kv, Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, kv,
      kv_scalarPairs s k n, List.length_map, List.length_reverse, List.length_range, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ n) with h | h <;> simp [h, Nat.add_comm]

/-- The base point, affine. -/
def Baff : Aff := (Fin.ofNat p bxNat, Fin.ofNat p byNat)

theorem Baff_on : onC Baff := by unfold onC OnCurve Baff; decide
theorem Bpt_repr : EdGroup.Repr Bpt Baff := by unfold EdGroup.Repr Bpt Baff btNat; decide
theorem identity_repr : EdGroup.Repr identity zero := by unfold EdGroup.Repr identity zero; decide

theorem negAff_repr (x y : F) : EdGroup.Repr (negAff x y) (neg (x, y)) := by
  unfold EdGroup.Repr negAff neg
  refine ⟨show (1 : F) ≠ 0 by decide, ?_, ?_, ?_⟩ <;> simp only <;> grind

/-- **`ladderOf` represents `[s mod 2^256] B + [k mod 2^256] (-A)`.** -/
theorem ladderOf_repr (hG : GroupLaw) {x y : F} (hA : onC (x, y)) (s k : Nat) :
    EdGroup.Repr (ladderOf x y s k) (add (nsmul (s % 2 ^ 256) Baff) (nsmul (k % 2 ^ 256) (neg (x, y)))) := by
  have hn := neg_on hA
  have r := (ladder_repr hG zero_on Baff_on hn (hG.add_on _ _ Baff_on hn) identity_repr Bpt_repr
    (negAff_repr x y) (hG.add_repr _ _ _ _ Baff_on hn Bpt_repr (negAff_repr x y)) (scalarPairs s k)
    identity zero zero_on identity_repr).1
  rw [ladA_lc hG Baff_on hn _ _ zero_on, scalarPairs, sv_scalarPairs, kv_scalarPairs] at r
  unfold lc at r
  rw [nsmul_zero_pt hG, hG.zero_add _ (hG.add_on _ _ (nsmul_on hG _ Baff_on) (nsmul_on hG _ hn))] at r
  exact r

/-! ## One signature -/

/-- `T = [s] B + [k] (-A) - R`. -/
def tOf (A R : Aff) (s k : Nat) : Aff := add (add (nsmul s Baff) (nsmul k (neg A))) (neg R)

/-- **`T = O` is strict verification**, with the decodings, `s < ℓ`, `k < 2^256` and the
small-order checks. -/
theorem core_of_T (hG : GroupLaw) {aEnc rEnc k s xA yA xR yR : Nat}
    (dA : DecodesTo aEnc xA yA) (dR : DecodesTo rEnc xR yR) (hs : s < ellNat) (hk : k < 2 ^ 256)
    (sA : (Strict.times8 (Strict.aff (Fin.ofNat p xA) (Fin.ofNat p yA))).X ≠ 0)
    (sR : (Strict.times8 (Strict.aff (Fin.ofNat p xR) (Fin.ofNat p yR))).X ≠ 0)
    (hT : tOf (Fin.ofNat p xA, Fin.ofNat p yA) (Fin.ofNat p xR, Fin.ofNat p yR) s k = zero) :
    Core aEnc rEnc k s := by
  have oA : onC (Fin.ofNat p xA, Fin.ofNat p yA) := dA.2.2.2.2
  have oR : onC (Fin.ofNat p xR, Fin.ofNat p yR) := dR.2.2.2.2
  have hs' : s % 2 ^ 256 = s := Nat.mod_eq_of_lt (Nat.lt_trans hs (by decide))
  have hk' : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hk
  have r := ladderOf_repr hG oA s k
  rw [hs', hk'] at r
  generalize hV : add (nsmul s Baff) (nsmul k (neg (Fin.ofNat p xA, Fin.ofNat p yA))) = V at r
  have oV : onC V := by rw [← hV]; exact hG.add_on _ _ (nsmul_on hG _ Baff_on) (nsmul_on hG _ (neg_on oA))
  have hVR : V = (Fin.ofNat p xR, Fin.ofNat p yR) := by
    unfold tOf at hT; rw [hV] at hT
    have e : add (add V (neg (Fin.ofNat p xR, Fin.ofNat p yR))) (Fin.ofNat p xR, Fin.ofNat p yR) = add zero (Fin.ofNat p xR, Fin.ofNat p yR) := by
      rw [hT]
    rw [hG.add_assoc _ _ _ oV (neg_on oR) oR, hG.neg_add _ oR, add_zero' hG oV, hG.zero_add _ oR] at e
    exact e
  rw [hVR] at r
  obtain ⟨_, rX, rY, _⟩ := r
  refine ⟨xA, yA, xR, yR, dA, dR, hs, ?_, ?_, sA, sR⟩
  · rw [rX]; simp
  · rw [rY]; simp

/-! ## The combination -/

/-- `Σ_{i < n} [z_i] T_i`. -/
def wsum (z : Nat → Nat) (T : Nat → Aff) : Nat → Aff
  | 0 => zero
  | n + 1 => add (wsum z T n) (nsmul (z n) (T n))

section Combination

variable (hG : GroupLaw)
include hG

theorem wsum_on {T : Nat → Aff} (hT : ∀ i, onC (T i)) (z : Nat → Nat) : ∀ n, onC (wsum z T n)
  | 0 => zero_on
  | n + 1 => hG.add_on _ _ (wsum_on hT z n) (nsmul_on hG _ (hT n))

omit hG in
theorem wsum_congr {T : Nat → Aff} {z z' : Nat → Nat} : ∀ n, (∀ i, i < n → z i = z' i) → wsum z T n = wsum z' T n
  | 0, _ => rfl
  | n + 1, h => by
    show add (wsum z T n) (nsmul (z n) (T n)) = add (wsum z' T n) (nsmul (z' n) (T n))
    rw [wsum_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- The combination with `z_j` set to `0`. -/
def drop (z : Nat → Nat) (j : Nat) : Nat → Nat := fun i => if i = j then 0 else z i

theorem wsum_split {T : Nat → Aff} (hT : ∀ i, onC (T i)) (z : Nat → Nat) (j : Nat) :
    ∀ n, j < n → wsum z T n = add (nsmul (z j) (T j)) (wsum (drop z j) T n)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show add (wsum z T n) (nsmul (z n) (T n)) = add (nsmul (z j) (T j)) (add (wsum (drop z j) T n) (nsmul (drop z j n) (T n)))
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [wsum_split hT z j n hj, hG.add_assoc _ _ _ (nsmul_on hG _ (hT j)) (wsum_on hG hT _ n)
        (nsmul_on hG _ (hT n))]
      simp only [drop, show n ≠ j by omega, ite_false]
    · have hjn : j = n := by omega
      subst hjn
      have e : wsum (drop z j) T j = wsum z T j := wsum_congr j fun i hi => by simp [drop, show i ≠ j by omega]
      simp only [drop, ite_true]
      rw [e, show nsmul 0 (T j) = zero from rfl, add_zero' hG (wsum_on hG hT z j),
        hG.add_comm _ _ (wsum_on hG hT z j) (nsmul_on hG _ (hT j))]

/-- **A point that `ℓ` kills and that is not `O` has `ℓ` distinct multiples below `ℓ`.** -/
theorem nsmul_inj (hl : IsPrime ellNat) {t : Aff} (ht : onC t) (hℓ : nsmul ellNat t = zero) (hne : t ≠ zero) :
    ∀ {a b : Nat}, a < ellNat → b < ellNat → nsmul a t = nsmul b t → a = b := by
  -- `c t = O` with `0 < c < ℓ` gives `t = O`, by Fermat
  have key : ∀ c, 0 < c → c < ellNat → nsmul c t ≠ zero := by
    intro c h0 h1 hc
    have hnd : ¬ ellNat ∣ c := fun h => by have := Nat.le_of_dvd h0 h; omega
    have hf := hl.fermat hnd
    have h2 := hl.two_le
    have e1 : nsmul (c ^ (ellNat - 1)) t = zero := by
      rw [show ellNat - 1 = (ellNat - 2) + 1 by omega, Nat.pow_succ, nsmul_mul hG ht, hc, nsmul_zero_pt hG]
    have e2 : c ^ (ellNat - 1) = 1 + ellNat * (c ^ (ellNat - 1) / ellNat) := by
      have := Nat.div_add_mod (c ^ (ellNat - 1)) ellNat; omega
    rw [e2, nsmul_add hG ht, nsmul_one hG ht, Nat.mul_comm, nsmul_mul hG ht, hℓ, nsmul_zero_pt hG,
      add_zero' hG ht] at e1
    exact hne e1
  have sub : ∀ {a b : Nat}, b ≤ a → nsmul a t = nsmul b t → nsmul (a - b) t = zero := by
    intro a b hab h
    rw [show a = b + (a - b) by omega, nsmul_add hG ht, hG.add_comm _ _ (nsmul_on hG _ ht) (nsmul_on hG _ ht)] at h
    have := add_right_cancel hG (nsmul_on hG _ ht) zero_on (nsmul_on hG b ht)
      (h.trans (hG.zero_add _ (nsmul_on hG b ht)).symm)
    exact this
  intro a b ha hb h
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd (sub (Nat.le_of_lt hab) h.symm) (key _ (by omega) (by omega))
  · exact hab
  · exact absurd (sub (Nat.le_of_lt hab) h) (key _ (by omega) (by omega))

/-- **The combination.** If `ℓ` kills every `T_i`, then either every `T_i = O`, or some `j` has at
most one `z_j < ℓ`, for each choice of the other `z_i`, with `Σ z_i T_i = O`. -/
theorem wsum_sound (hl : IsPrime ellNat) {T : Nat → Aff} (hT : ∀ i, onC (T i))
    (hℓ : ∀ i, nsmul ellNat (T i) = zero) (n : Nat) :
    (∀ i, i < n → T i = zero) ∨ ∃ j, j < n ∧ ∀ z z' : Nat → Nat, (∀ i, i ≠ j → z i = z' i) →
      z j < ellNat → z' j < ellNat → wsum z T n = zero → wsum z' T n = zero → z j = z' j := by
  by_cases h : ∀ i, i < n → T i = zero
  · exact Or.inl h
  · right
    have ⟨j, hj, hne⟩ : ∃ j, j < n ∧ T j ≠ zero := by
      apply Classical.byContradiction; intro hc; exact h fun i hi => Classical.byContradiction fun e => hc ⟨i, hi, e⟩
    refine ⟨j, hj, fun z z' hzz hz hz' h1 h2 => ?_⟩
    have ed : drop z j = drop z' j := funext fun i => by
      by_cases e : i = j
      · simp [drop, e]
      · simp [drop, e, hzz i e]
    rw [wsum_split hG hT z j n hj] at h1
    rw [wsum_split hG hT z' j n hj, ← ed] at h2
    have := add_right_cancel hG (nsmul_on hG _ (hT j)) (nsmul_on hG _ (hT j)) (wsum_on hG hT _ n)
      (h1.trans h2.symm)
    exact nsmul_inj hG hl (hT j) (hℓ j) hne hz hz' this

end Combination

/-! ## A batch of signatures -/

/-- One signature as numbers: the encodings, the challenge, `S`, and the decoded coordinates. -/
structure Row where
  aEnc : Nat
  rEnc : Nat
  k : Nat
  s : Nat
  xA : Nat
  yA : Nat
  xR : Nat
  yR : Nat

def Row.A (r : Row) : Aff := (Fin.ofNat p r.xA, Fin.ofNat p r.yA)
def Row.R (r : Row) : Aff := (Fin.ofNat p r.xR, Fin.ofNat p r.yR)
def Row.T (r : Row) : Aff := tOf r.A r.R r.s r.k

/-- What the key and signature circuits establish of a row in the combination: the decodings,
`s < ℓ`, `k < 2^256`, the small-order checks, and `A`, `R` as `[8]` of curve points. -/
structure Row.Fast (r : Row) : Prop where
  dA : DecodesTo r.aEnc r.xA r.yA
  dR : DecodesTo r.rEnc r.xR r.yR
  hs : r.s < ellNat
  hk : r.k < 2 ^ 256
  sA : (Strict.times8 (Strict.aff (Fin.ofNat p r.xA) (Fin.ofNat p r.yA))).X ≠ 0
  sR : (Strict.times8 (Strict.aff (Fin.ofNat p r.xR) (Fin.ofNat p r.yR))).X ≠ 0
  wA : ∃ a, onC a ∧ nsmul 8 a = r.A
  wR : ∃ a, onC a ∧ nsmul 8 a = r.R

/-- A batch's term for a row: `T` if the row is in the combination, `O` otherwise. -/
def term (fast : Nat → Bool) (rows : Nat → Row) (i : Nat) : Aff := if fast i then (rows i).T else zero

/-- `ℓ` kills `[8] a`. -/
theorem ell_of_eight (hG : GroupLaw) {a : Aff} (h : onC a) : nsmul ellNat (nsmul 8 a) = zero := by
  rw [← nsmul_mul hG h, Nat.mul_comm]; exact hG.order a h

theorem fast_T (hG : GroupLaw) {r : Row} (h : r.Fast) : onC r.T ∧ nsmul ellNat r.T = zero := by
  obtain ⟨a, ha, ea⟩ := h.wA
  obtain ⟨b, hb, eb⟩ := h.wR
  have oA : onC r.A := ea ▸ nsmul_on hG 8 ha
  have oR : onC r.R := eb ▸ nsmul_on hG 8 hb
  have kA : nsmul ellNat r.A = zero := ea ▸ ell_of_eight hG ha
  have kR : nsmul ellNat r.R = zero := eb ▸ ell_of_eight hG hb
  have oS := nsmul_on hG r.s Baff_on
  have oK := nsmul_on hG r.k (neg_on oA)
  refine ⟨hG.add_on _ _ (hG.add_on _ _ oS oK) (neg_on oR), ?_⟩
  have kill : ∀ {x : Aff} (m : Nat), onC x → nsmul ellNat x = zero → nsmul ellNat (nsmul m x) = zero :=
    fun m hx h => by rw [← nsmul_mul hG hx, Nat.mul_comm, nsmul_mul hG hx, h, nsmul_zero_pt hG]
  unfold Row.T tOf
  rw [nsmul_add_pt hG (hG.add_on _ _ oS oK) (neg_on oR), nsmul_add_pt hG oS oK, kill _ Baff_on hG.base_ell,
    kill _ (neg_on oA) (nsmul_neg_zero hG oA kA), nsmul_neg_zero hG oR kR, hG.zero_add _ zero_on,
    hG.zero_add _ zero_on]

/-- **Batch verification of Ed25519.** Rows `i < n` with `fast i` satisfy `Row.Fast` (the key and
signature circuits); the others satisfy `Core` (the per-signature circuit,
`Ed25519.ed25519Sidecar_batch_sound`). Then either every row satisfies `Core` of its encodings,
challenge and `S`, or some fast row `j` has at most one `z_j < ℓ`, for each choice of the other
`z_i`, with `Σ_{fast} z_i T_i = O`: with `z_j` uniform over `M ≤ ℓ` values drawn after the rows
are committed, a batch that passes with some `Core` false has probability at most `1 / M`.
`hG` is discharged by `DsigReal.EdGroup.groupLaw`, `hl` by the primality certificate of `ℓ`. -/
theorem batch_sound (hG : GroupLaw) (hl : IsPrime ellNat) (fast : Nat → Bool) (rows : Nat → Row) (n : Nat)
    (hF : ∀ i, i < n → fast i = true → (rows i).Fast)
    (hS : ∀ i, i < n → fast i = false → Core (rows i).aEnc (rows i).rEnc (rows i).k (rows i).s) :
    (∀ i, i < n → Core (rows i).aEnc (rows i).rEnc (rows i).k (rows i).s) ∨
    ∃ j, j < n ∧ ∀ z z' : Nat → Nat, (∀ i, i ≠ j → z i = z' i) → z j < ellNat → z' j < ellNat →
      wsum z (term fast rows) n = zero → wsum z' (term fast rows) n = zero → z j = z' j := by
  -- outside `n` the terms are irrelevant: use `O` there
  let T : Nat → Aff := fun i => if i < n then term fast rows i else zero
  have hon : ∀ i, onC (T i) ∧ nsmul ellNat (T i) = zero := by
    intro i
    simp only [T, term]
    by_cases hi : i < n
    · by_cases hf : fast i = true
      · simp only [hi, hf, ite_true]; exact fast_T hG (hF i hi hf)
      · simp only [hi, hf, ite_true, Bool.false_eq_true, ite_false]; exact ⟨zero_on, nsmul_zero_pt hG _⟩
    · simp only [hi, ite_false]; exact ⟨zero_on, nsmul_zero_pt hG _⟩
  have hTn : ∀ z m, m ≤ n → wsum z T m = wsum z (term fast rows) m := by
    intro z m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; show add _ _ = add _ _; rw [ih (by omega)]; simp only [T, show m < n by omega, ite_true]
  rcases wsum_sound hG hl (fun i => (hon i).1) (fun i => (hon i).2) n with h | ⟨j, hj, hu⟩
  · left
    intro i hi
    cases hf : fast i
    · exact hS i hi hf
    · have F := hF i hi hf
      have e := h i hi
      simp only [T, term, hi, hf, ite_true] at e
      exact core_of_T hG F.dA F.dR F.hs F.hk F.sA F.sR e
  · right
    refine ⟨j, hj, fun z z' hzz hz hz' h1 h2 => hu z z' hzz hz hz' ?_ ?_⟩
    · rw [hTn z n (Nat.le_refl _)]; exact h1
    · rw [hTn z' n (Nat.le_refl _)]; exact h2

end Dsig.Sidecar.Ed25519Batch

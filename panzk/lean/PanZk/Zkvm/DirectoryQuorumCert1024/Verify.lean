-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Ring

/-!
# The certificate's verifier, and what it accepts

`certVerify` is the verifier as a program on lists of naturals: canonical representatives, `% q`, the
negacyclic product by Horner's rule (`nMul`), centred magnitudes as naturals (`cabs`). `Accepts` is the
predicate: the same key and signature read in `Rq q m = Z_q[X]/(X^(m+1) + 1)`, norms of centred
integers (`centre`), and

    w = A z + z' - c b,   c̃ = chal(digest(vk), pool, ctr, msg, w)

with `c = Ball(c̃)` ternary of weight `κ` under the spectral cap, `A = Expand(ρ)`.

* `cert_accept_iff`: `certVerify X vk msg σ = true ↔ Accepts X vk msg σ`.
  When `Expand` refuses the seed (a candidate at or above `q`) or `Ball` runs out of bytes, neither side
  holds: `Accepts` asks for the matrix and the challenge to exist.
* `partial_bound`, `norms_ok`: the norm side of signing. With every coefficient of `y, y'` within `Y`
  and of `s, e` within `E` (centred), and `c` ternary of weight at most `κ`, every coefficient of
  `y + c s` and `y' + c e` is within `Y + κ E`; and vectors whose `K + L` polynomials are within `B`
  pass both norm checks when `B ≤ B∞` and `(K + L)(m + 1) B² ≤ β²`.

What the format fixes outside the algebra is a `Scheme`: the stream `A` is expanded from, the bytes the
challenge is sampled from, the two hashes, and `decode`, which takes a polynomial as the key and the
stream store it to its coefficients. For the certificate `decode` is the inverse transform and the
hashes are the 12-round TurboSHAKE256; they are instantiated with the regions. `toyX` is a small
instance (`q = 97`, degree 4, a 2 × 2 matrix, arithmetic stand-ins for the hashes) on which the
witness and the teeth are evaluated by the kernel; the full-size witness (`N = 1024`) is the Rust test
`quorum_sig::tests`.
-/

namespace PanZk.Zkvm.QuorumCert

open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Piop.CommRingOps Dsig.Piop.LawfulCommRing
open Dsig.BinField Dsig.Spine.PrimeField Dsig.Sidecar.Prime

set_option autoImplicit false

/-! ## Polynomials as lists of canonical naturals -/

def nAdd (q : Nat) : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) % q :: nAdd q xs ys
  | _, _ => []

def nNeg (q : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (q - x % q) % q :: nNeg q xs

def nSub (q : Nat) (u v : List Nat) : List Nat := nAdd q u (nNeg q v)

def nSmul (q c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => c * x % q :: nSmul q c xs

/-- The last entry, `d` for the empty list. -/
def lastD : List Nat → Nat → Nat
  | [], d => d
  | x :: l, _ => lastD l x

/-- All but the last entry. -/
def initL : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: l => x :: initL (y :: l)

/-- `X · v` modulo `X^n + 1`. -/
def nShift (q : Nat) (v : List Nat) : List Nat := (q - lastD v 0 % q) % q :: initL v

/-- `a · b` modulo `X^(m+1) + 1` and `q`, by Horner's rule in `a`. -/
def nMul (q m : Nat) (a b : List Nat) : List Nat :=
  a.foldr (fun c acc => nAdd q (nShift q acc) (nSmul q c b)) (List.replicate (m + 1) 0)

theorem length_nAdd (q : Nat) : ∀ (u v : List Nat), u.length = v.length →
    (nAdd q u v).length = u.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => congrArg (· + 1) (length_nAdd q xs ys (Nat.succ.inj h))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_nNeg (q : Nat) : ∀ v : List Nat, (nNeg q v).length = v.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (length_nNeg q xs)

theorem length_nSmul (q c : Nat) : ∀ v : List Nat, (nSmul q c v).length = v.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (length_nSmul q c xs)

theorem length_initL_cons : ∀ (x : Nat) (l : List Nat), (initL (x :: l)).length = l.length
  | _, [] => rfl
  | _, y :: l => congrArg (· + 1) (length_initL_cons y l)

theorem length_nShift (q : Nat) : ∀ (v : List Nat) (n : Nat), v.length = n + 1 →
    (nShift q v).length = n + 1
  | [], n, h => absurd h.symm (Nat.succ_ne_zero n)
  | x :: l, n, h => by
    show (initL (x :: l)).length + 1 = n + 1
    rw [length_initL_cons, Nat.succ.inj h]

theorem length_nMul (q m : Nat) (b : List Nat) (hb : b.length = m + 1) :
    ∀ a : List Nat, (nMul q m a b).length = m + 1
  | [] => List.length_replicate
  | c :: a => by
    have h1 := length_nShift q (nMul q m a b) m (length_nMul q m b hb a)
    have h2 : (nSmul q c b).length = m + 1 := (length_nSmul q c b).trans hb
    show (nAdd q (nShift q (nMul q m a b)) (nSmul q c b)).length = m + 1
    rw [length_nAdd q _ _ (h1.trans h2.symm), h1]

theorem mem_nAdd (q : Nat) : ∀ (U V : List Nat) (x : Nat), x ∈ nAdd q U V →
    ∃ u ∈ U, ∃ v ∈ V, x = (u + v) % q
  | [], _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, [], _, hx => absurd hx List.not_mem_nil
  | a :: U, b :: V, x, hx => by
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, v, hv, e⟩ := mem_nAdd q U V x h
      exact ⟨u, List.mem_cons_of_mem a hu, v, List.mem_cons_of_mem b hv, e⟩

theorem mem_nSmul (q c : Nat) : ∀ (s : List Nat) (x : Nat), x ∈ nSmul q c s →
    ∃ y ∈ s, x = c * y % q
  | [], _, hx => absurd hx List.not_mem_nil
  | a :: s, x, hx => by
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, e⟩ := mem_nSmul q c s x h
      exact ⟨y, List.mem_cons_of_mem a hy, e⟩

theorem nAdd_lt {q : Nat} (hq : 0 < q) (U V : List Nat) : ∀ x ∈ nAdd q U V, x < q := by
  intro x hx
  obtain ⟨u, _, v, _, e⟩ := mem_nAdd q U V x hx
  rw [e]
  exact Nat.mod_lt _ hq

theorem lastD_mem : ∀ (v : List Nat) (d : Nat), lastD v d = d ∨ lastD v d ∈ v
  | [], _ => Or.inl rfl
  | x :: l, _ => by
    rcases lastD_mem l x with h | h
    · refine Or.inr ?_
      show lastD l x ∈ x :: l
      rw [h]
      exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem x h)

theorem mem_initL : ∀ (v : List Nat) (x : Nat), x ∈ initL v → x ∈ v
  | [], _, h => h
  | [_], _, h => absurd h List.not_mem_nil
  | a :: b :: l, x, h => by
    rcases List.mem_cons.mp h with e | h'
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_initL (b :: l) x h')

/-! ## Centred magnitudes, and the norm side of signing -/

/-- `|x|` for the representative of `x < q` nearest zero. -/
def cabs (q x : Nat) : Nat := if 2 * x ≤ q then x else q - x

/-- The representative nearest zero. -/
def centre (q x : Nat) : Int := if 2 * x ≤ q then (x : Int) else (x : Int) - q

theorem cabs_zero (q : Nat) : cabs q 0 = 0 := by
  unfold cabs
  split <;> omega

theorem cabs_add (q a b : Nat) (ha : a < q) (hb : b < q) :
    cabs q ((a + b) % q) ≤ cabs q a + cabs q b := by
  by_cases h : a + b < q
  · rw [Nat.mod_eq_of_lt h]
    unfold cabs
    split <;> split <;> split <;> omega
  · have h1 : (a + b - q) % q = a + b - q := Nat.mod_eq_of_lt (by omega)
    have h' : (a + b) % q = a + b - q := (Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)).trans h1
    rw [h']
    unfold cabs
    split <;> split <;> split <;> omega

theorem cabs_neg (q x : Nat) (hx : x < q) :
    (q - x % q) % q < q ∧ cabs q ((q - x % q) % q) = cabs q x := by
  have hm : x % q = x := Nat.mod_eq_of_lt hx
  by_cases h0 : x = 0
  · rw [h0, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
    exact ⟨by omega, rfl⟩
  · have h1 : (q - x) % q = q - x := Nat.mod_eq_of_lt (by omega)
    rw [hm, h1]
    refine ⟨by omega, ?_⟩
    unfold cabs
    split <;> split <;> omega

theorem neg_one_mul_mod (q x : Nat) (hx : x < q) : (q - 1) * x % q = (q - x % q) % q := by
  have hm : x % q = x := Nat.mod_eq_of_lt hx
  by_cases h0 : x = 0
  · rw [h0, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  · have e1 : (q - 1) * x = q * x - x := Nat.sub_one_mul q x
    have e2 : q * (x - 1) = q * x - q := Nat.mul_sub_one q x
    have e3 : q ≤ q * x := Nat.le_mul_of_pos_right q (by omega)
    have e5 : (q - 1) * x = (q - x) + q * (x - 1) := by omega
    rw [e5, Nat.add_mul_mod_self_left, hm]

/-- Every entry is canonical and within `B`. -/
@[reducible] def Bounded (q B : Nat) (v : List Nat) : Prop := ∀ x ∈ v, x < q ∧ cabs q x ≤ B

/-- Every entry is `0`, `1` or `-1`. -/
@[reducible] def TernN (q : Nat) (c : List Nat) : Prop := ∀ x ∈ c, x = 0 ∨ x = 1 ∨ x = q - 1

/-- The number of nonzero entries. -/
def wt : List Nat → Nat
  | [] => 0
  | 0 :: xs => wt xs
  | (_ + 1) :: xs => wt xs + 1

theorem Bounded.mono {q B B' : Nat} {v : List Nat} (h : Bounded q B v) (hB : B ≤ B') :
    Bounded q B' v := fun x hx => ⟨(h x hx).1, Nat.le_trans (h x hx).2 hB⟩

theorem nAdd_bounded {q BU BV : Nat} {U V : List Nat} (hU : Bounded q BU U) (hV : Bounded q BV V) :
    Bounded q (BU + BV) (nAdd q U V) := by
  intro x hx
  obtain ⟨u, hu, v, hv, e⟩ := mem_nAdd q U V x hx
  have h1 := cabs_add q u v (hU u hu).1 (hV v hv).1
  have h2 := (hU u hu).2
  have h3 := (hV v hv).2
  have h4 := (hU u hu).1
  rw [e]
  exact ⟨Nat.mod_lt _ (by omega), by omega⟩

theorem nShift_bounded {q B : Nat} (hq : 0 < q) {v : List Nat} (h : Bounded q B v) :
    Bounded q B (nShift q v) := by
  have hl : lastD v 0 < q ∧ cabs q (lastD v 0) ≤ B := by
    rcases lastD_mem v 0 with e | hm
    · rw [e, cabs_zero]
      exact ⟨hq, Nat.zero_le B⟩
    · exact h _ hm
  intro x hx
  rcases List.mem_cons.mp hx with e | hx'
  · have hn := cabs_neg q (lastD v 0) hl.1
    rw [e]
    exact ⟨hn.1, by rw [hn.2]; exact hl.2⟩
  · exact h x (mem_initL v x hx')

theorem nSmul_zero_bounded {q : Nat} (hq : 0 < q) (s : List Nat) : Bounded q 0 (nSmul q 0 s) := by
  intro x hx
  obtain ⟨y, _, e⟩ := mem_nSmul q 0 s x hx
  rw [e, Nat.zero_mul, Nat.zero_mod, cabs_zero]
  exact ⟨hq, Nat.le_refl 0⟩

theorem nSmul_tern_bounded {q E : Nat} (c : Nat) (hc : c = 1 ∨ c = q - 1) {s : List Nat}
    (hs : Bounded q E s) : Bounded q E (nSmul q c s) := by
  intro x hx
  obtain ⟨y, hy, e⟩ := mem_nSmul q c s x hx
  have hyq := (hs y hy).1
  rcases hc with h | h
  · rw [e, h, Nat.one_mul, Nat.mod_eq_of_lt hyq]
    exact hs y hy
  · have hn := cabs_neg q y hyq
    rw [e, h, neg_one_mul_mod q y hyq]
    exact ⟨hn.1, by rw [hn.2]; exact (hs y hy).2⟩

/-- A ternary `c` times a polynomial within `E` is within `wt c · E`. -/
theorem nMul_bound {q : Nat} (hq : 0 < q) (m E : Nat) (s : List Nat) (hs : Bounded q E s) :
    ∀ c : List Nat, TernN q c → Bounded q (wt c * E) (nMul q m c s)
  | [], _ => fun x hx => by
    rw [List.eq_of_mem_replicate hx, cabs_zero]
    exact ⟨hq, Nat.zero_le _⟩
  | ci :: c, hc => by
    have ih := nMul_bound hq m E s hs c fun x hx => hc x (List.mem_cons_of_mem ci hx)
    have hsh := nShift_bounded hq ih
    have hci := hc ci List.mem_cons_self
    cases ci with
    | zero =>
      exact (nAdd_bounded hsh (nSmul_zero_bounded hq s)).mono (Nat.le_refl _)
    | succ k =>
      have hk : k + 1 = 1 ∨ k + 1 = q - 1 := by
        rcases hci with h | h | h
        · exact absurd h (Nat.succ_ne_zero k)
        · exact Or.inl h
        · exact Or.inr h
      exact (nAdd_bounded hsh (nSmul_tern_bounded (k + 1) hk hs)).mono
        (Nat.le_of_eq (Nat.succ_mul (wt c) E).symm)

/-- **A partial is short.** `y + c s` is within `Y + κ E`. -/
theorem partial_bound {q : Nat} (hq : 0 < q) (m Y E kappa : Nat) (y s c : List Nat)
    (hy : Bounded q Y y) (hs : Bounded q E s) (hc : TernN q c) (hw : wt c ≤ kappa) :
    Bounded q (Y + kappa * E) (nAdd q y (nMul q m c s)) :=
  (nAdd_bounded hy (nMul_bound hq m E s hs c hc)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right E hw) Y)

def polySq (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => cabs q x * cabs q x + polySq q xs

def vecSq (q : Nat) : List (List Nat) → Nat
  | [] => 0
  | p :: ps => polySq q p + vecSq q ps

def polySqZ (q : Nat) : List Nat → Int
  | [] => 0
  | x :: xs => centre q x * centre q x + polySqZ q xs

def vecSqZ (q : Nat) : List (List Nat) → Int
  | [] => 0
  | p :: ps => polySqZ q p + vecSqZ q ps

def infOk (q B : Nat) (v : List (List Nat)) : Bool :=
  v.all fun p => p.all fun x => decide (cabs q x ≤ B)

theorem polySq_le (q B : Nat) : ∀ p : List Nat, (∀ x ∈ p, cabs q x ≤ B) →
    polySq q p ≤ p.length * (B * B)
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    have h1 := Nat.mul_le_mul (h x List.mem_cons_self) (h x List.mem_cons_self)
    have h2 := polySq_le q B xs fun y hy => h y (List.mem_cons_of_mem x hy)
    show cabs q x * cabs q x + polySq q xs ≤ (xs.length + 1) * (B * B)
    rw [Nat.succ_mul]
    omega

theorem vecSq_le (q m B : Nat) : ∀ v : List (List Nat),
    (∀ p ∈ v, p.length = m + 1 ∧ ∀ x ∈ p, cabs q x ≤ B) →
    vecSq q v ≤ v.length * ((m + 1) * (B * B))
  | [], _ => Nat.zero_le _
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have h1 := polySq_le q B p hp.2
    rw [hp.1] at h1
    have h2 := vecSq_le q m B ps fun p' hp' => h p' (List.mem_cons_of_mem p hp')
    show polySq q p + vecSq q ps ≤ (ps.length + 1) * ((m + 1) * (B * B))
    rw [Nat.succ_mul]
    omega

/-- **Short vectors pass the norm checks.** -/
theorem norms_ok (q m B binf beta2 : Nat) (v : List (List Nat))
    (hv : ∀ p ∈ v, p.length = m + 1 ∧ Bounded q B p) (hB : B ≤ binf)
    (h2 : v.length * ((m + 1) * (B * B)) ≤ beta2) :
    infOk q binf v = true ∧ vecSq q v ≤ beta2 := by
  refine ⟨?_, Nat.le_trans (vecSq_le q m B v fun p hp =>
    ⟨(hv p hp).1, fun x hx => ((hv p hp).2 x hx).2⟩) h2⟩
  unfold infOk
  exact List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun x hx =>
    decide_eq_true (Nat.le_trans ((hv p hp).2 x hx).2 hB)

theorem centre_bounds (q B x : Nat) (hx : x ≤ q) :
    (-(B : Int) ≤ centre q x ∧ centre q x ≤ B) ↔ cabs q x ≤ B := by
  unfold centre cabs
  by_cases h : 2 * x ≤ q
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    omega

theorem centre_sq (q x : Nat) (hx : x ≤ q) :
    centre q x * centre q x = ((cabs q x * cabs q x : Nat) : Int) := by
  unfold centre cabs
  by_cases h : 2 * x ≤ q
  · simp only [h, ↓reduceIte]
    exact (Int.natCast_mul x x).symm
  · simp only [h, ↓reduceIte]
    have e : ((q - x : Nat) : Int) = (q : Int) - x := Int.ofNat_sub hx
    have e2 : (x : Int) - q = -((q : Int) - x) := by omega
    rw [Int.natCast_mul, e, e2, Int.neg_mul_neg]

theorem polySq_cast (q : Nat) : ∀ p : List Nat, (∀ x ∈ p, x < q) →
    ((polySq q p : Nat) : Int) = polySqZ q p
  | [], _ => rfl
  | x :: xs, h => by
    show ((cabs q x * cabs q x + polySq q xs : Nat) : Int) =
      centre q x * centre q x + polySqZ q xs
    rw [Int.natCast_add, centre_sq q x (Nat.le_of_lt (h x List.mem_cons_self)),
      polySq_cast q xs fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem vecSq_cast (q : Nat) : ∀ v : List (List Nat), (∀ p ∈ v, ∀ x ∈ p, x < q) →
    ((vecSq q v : Nat) : Int) = vecSqZ q v
  | [], _ => rfl
  | p :: ps, h => by
    show ((polySq q p + vecSq q ps : Nat) : Int) = polySqZ q p + vecSqZ q ps
    rw [Int.natCast_add, polySq_cast q p (h p List.mem_cons_self),
      vecSq_cast q ps fun p' hp' => h p' (List.mem_cons_of_mem p hp')]

theorem infOk_iff (q B : Nat) (v : List (List Nat)) (hcan : ∀ p ∈ v, ∀ x ∈ p, x < q) :
    infOk q B v = true ↔ ∀ p ∈ v, ∀ x ∈ p, -(B : Int) ≤ centre q x ∧ centre q x ≤ B := by
  unfold infOk
  constructor
  · intro h p hp x hx
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h p hp) x hx
    exact (centre_bounds q B x (Nat.le_of_lt (hcan p hp x hx))).mpr (of_decide_eq_true h1)
  · intro h
    exact List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun x hx =>
      decide_eq_true ((centre_bounds q B x (Nat.le_of_lt (hcan p hp x hx))).mp (h p hp x hx))

/-! ## Shapes -/

def polysOk (q m n : Nat) (v : List (List Nat)) : Bool :=
  decide (v.length = n) && v.all fun p => decide (p.length = m + 1) && p.all fun x => decide (x < q)

/-- `n` polynomials of `m + 1` canonical coefficients. -/
@[reducible] def PolysOk (q m n : Nat) (v : List (List Nat)) : Prop :=
  v.length = n ∧ ∀ p ∈ v, p.length = m + 1 ∧ ∀ x ∈ p, x < q

theorem polysOk_iff (q m n : Nat) (v : List (List Nat)) :
    polysOk q m n v = true ↔ PolysOk q m n v := by
  unfold polysOk
  constructor
  · intro h
    have h' := Bool.and_eq_true_iff.mp h
    refine ⟨of_decide_eq_true h'.1, fun p hp => ?_⟩
    have h3 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h'.2 p hp)
    exact ⟨of_decide_eq_true h3.1, fun x hx => of_decide_eq_true (List.all_eq_true.mp h3.2 x hx)⟩
  · intro h
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, List.all_eq_true.mpr fun p hp =>
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.2 p hp).1,
        List.all_eq_true.mpr fun x hx => decide_eq_true ((h.2 p hp).2 x hx)⟩⟩

def lensOk (m : Nat) (v : List (List Nat)) : Bool := v.all fun p => decide (p.length = m + 1)

theorem lensOk_iff (m : Nat) (v : List (List Nat)) :
    lensOk m v = true ↔ ∀ p ∈ v, p.length = m + 1 := by
  unfold lensOk
  exact ⟨fun h p hp => of_decide_eq_true (List.all_eq_true.mp h p hp),
    fun h => List.all_eq_true.mpr fun p hp => decide_eq_true (h p hp)⟩

/-! ## The scheme's parts -/

/-- What the format fixes outside the algebra. -/
structure Scheme (q m : Nat) where
  /-- `K`, the rows of `A`. -/
  rows : Nat
  /-- `L`, the columns of `A`. -/
  cols : Nat
  kappa : Nat
  binf : Nat
  /-- The spectral cap: `(m + 1) ‖(c c*)^4‖₂² ≤ cap`. -/
  cap : Nat
  /-- A candidate is the low `candBits` bits of a word. -/
  candBits : Nat
  /-- The words squeezed for the polynomial `(r, s)` of `A` from the seed. -/
  xofA : List Nat → Nat → Nat → List Nat
  /-- The bytes the challenge is sampled from. -/
  ballBytes : List Nat → List Nat
  /-- A polynomial as the key and the stream store it, to its coefficients. -/
  decode : List Nat → List Nat
  vkDigest : List Nat → Nat → List (List Nat) → List Nat
  chal : List Nat → Nat → Nat → List Nat → List (List Nat) → List Nat

structure Vk where
  rho : List Nat
  beta2 : Nat
  b : List (List Nat)

structure Sig where
  pool : Nat
  ctr : Nat
  ctilde : List Nat
  z : List (List Nat)
  z' : List (List Nat)

/-- A polynomial of `A` from its stream: every word's low bits must be below `q`; the first `m + 1`
are the polynomial. -/
def candPoly (q m bits : Nat) (ws : List Nat) : Option (List Nat) :=
  let c := ws.map fun w => w % 2 ^ bits
  if decide (m + 1 ≤ c.length) && c.all (fun x => decide (x < q)) then some (c.take (m + 1)) else none

def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: l =>
    match optAll l with
    | some r => some (a :: r)
    | none => none

/-- `Expand`: the matrix as stored, or nothing when a candidate is at or above `q`. -/
def expandA {q m : Nat} (X : Scheme q m) (rho : List Nat) : Option (List (List (List Nat))) :=
  optAll ((List.range X.rows).map fun r =>
    optAll ((List.range X.cols).map fun s => candPoly q m X.candBits (X.xofA rho r s)))

/-- FIPS 204's `SampleInBall` on a byte stream: coefficient `i` takes the place of the first byte
`j ≤ i`, whose place takes a sign. -/
def ballGo (n : Nat) : List Nat → Nat → Nat → List Int → Option (List Int)
  | [], i, _, c => if i = n then some c else none
  | j :: rest, i, signs, c =>
    if i = n then some c
    else if j ≤ i then
      ballGo n rest (i + 1) (signs / 2)
        ((c.set i (c.getD j 0)).set j (if signs % 2 = 1 then -1 else 1))
    else ballGo n rest i signs c

def leNat (bs : List Nat) : Nat := bs.foldr (fun b acc => b + 256 * acc) 0

/-- `Ball`: the challenge of a seed, or nothing when the bytes run out. -/
def ball {q m : Nat} (X : Scheme q m) (ct : List Nat) : Option (List Int) :=
  ballGo (m + 1) ((X.ballBytes ct).drop 8) (m + 1 - X.kappa) (leNat ((X.ballBytes ct).take 8))
    (List.replicate (m + 1) 0)

def iAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: iAdd xs ys
  | _, _ => []

def iLastD : List Int → Int → Int
  | [], d => d
  | x :: l, _ => iLastD l x

def iInit : List Int → List Int
  | [] => []
  | [_] => []
  | x :: y :: l => x :: iInit (y :: l)

/-- The product modulo `X^(m+1) + 1` over the integers. -/
def iMul (m : Nat) (a b : List Int) : List Int :=
  a.foldr (fun c acc => iAdd ((-(iLastD acc 0)) :: iInit acc) (b.map fun x => c * x))
    (List.replicate (m + 1) 0)

/-- `c*(X) = c(X⁻¹)`. -/
def conj : List Int → List Int
  | [] => []
  | c0 :: t => c0 :: t.reverse.map fun x => -x

def sumSqZ : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqZ xs

/-- Ternary of weight `κ`, and `(m + 1) ‖(c c*)^4‖₂² ≤ cap`. -/
def chalOk {q m : Nat} (X : Scheme q m) (c : List Int) : Bool :=
  c.all (fun x => decide (x = 0 ∨ x = 1 ∨ x = -1)) &&
  decide ((c.filter fun x => decide (x ≠ 0)).length = X.kappa) &&
  decide (((m + 1 : Nat) : Int) *
    sumSqZ (iMul m (iMul m (iMul m c (conj c)) (iMul m c (conj c)))
      (iMul m (iMul m c (conj c)) (iMul m c (conj c)))) ≤ (X.cap : Int))

/-- The challenge's coefficients modulo `q`. -/
def cNat (q : Nat) (c : List Int) : List Nat := c.map fun x => (x % (q : Int)).toNat

def dotN (q m : Nat) : List (List Nat) → List (List Nat) → List Nat
  | a :: as, z :: zs => nAdd q (nMul q m a z) (dotN q m as zs)
  | _, _ => List.replicate (m + 1) 0

/-- The rows `A z + z' - c b`. -/
def wRows (q m : Nat) (cq : List Nat) (z : List (List Nat)) :
    List (List (List Nat)) → List (List Nat) → List (List Nat) → List (List Nat)
  | row :: rows, zp :: zps, b :: bs =>
    nSub q (nAdd q (dotN q m row z) zp) (nMul q m cq b) :: wRows q m cq z rows zps bs
  | _, _, _ => []

def decodeMat {q m : Nat} (X : Scheme q m) (A : List (List (List Nat))) : List (List (List Nat)) :=
  A.map fun row => row.map X.decode

def decodeVec {q m : Nat} (X : Scheme q m) (v : List (List Nat)) : List (List Nat) :=
  v.map X.decode

/-- `w`, as the verifier computes it. -/
def wNat {q m : Nat} (X : Scheme q m) (A : List (List (List Nat))) (vk : Vk) (σ : Sig)
    (c : List Int) : List (List Nat) :=
  wRows q m (cNat q c) σ.z (decodeMat X A) σ.z' (decodeVec X vk.b)

/-- The last checks, given the matrix and the challenge if there are any. -/
def tailOk {q m : Nat} (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig) :
    Option (List (List (List Nat))) → Option (List Int) → Bool
  | some A, some c =>
    chalOk X c &&
      decide (σ.ctilde = X.chal (X.vkDigest vk.rho vk.beta2 vk.b) σ.pool σ.ctr msg (wNat X A vk σ c))
  | _, _ => false

/-- **The verifier.** -/
def certVerify {q m : Nat} (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig) : Bool :=
  polysOk q m X.rows vk.b && polysOk q m X.cols σ.z && polysOk q m X.rows σ.z' &&
  lensOk m (decodeVec X vk.b) && infOk q X.binf (σ.z ++ σ.z') &&
  decide (vecSq q σ.z + vecSq q σ.z' ≤ vk.beta2) &&
  tailOk X vk msg σ (expandA X vk.rho) (ball X σ.ctilde)

theorem certVerify_parts {q m : Nat} (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig) :
    certVerify X vk msg σ = true ↔
      (polysOk q m X.rows vk.b = true ∧ polysOk q m X.cols σ.z = true ∧
       polysOk q m X.rows σ.z' = true ∧ lensOk m (decodeVec X vk.b) = true ∧
       infOk q X.binf (σ.z ++ σ.z') = true ∧
       decide (vecSq q σ.z + vecSq q σ.z' ≤ vk.beta2) = true ∧
       tailOk X vk msg σ (expandA X vk.rho) (ball X σ.ctilde) = true) := by
  unfold certVerify
  constructor
  · intro h
    have h1 := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have h4 := Bool.and_eq_true_iff.mp h3.1
    have h5 := Bool.and_eq_true_iff.mp h4.1
    have h6 := Bool.and_eq_true_iff.mp h5.1
    exact ⟨h6.1, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2⟩
  · rintro ⟨a, b, c, d, e, f, g⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a, b⟩, c⟩,
        d⟩, e⟩, f⟩, g⟩

theorem tailOk_iff {q m : Nat} (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig)
    (oA : Option (List (List (List Nat)))) (oc : Option (List Int)) :
    tailOk X vk msg σ oA oc = true ↔
      ∃ A c, oA = some A ∧ oc = some c ∧ chalOk X c = true ∧
        σ.ctilde = X.chal (X.vkDigest vk.rho vk.beta2 vk.b) σ.pool σ.ctr msg (wNat X A vk σ c) := by
  cases oA with
  | none =>
    cases oc with
    | none => exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨_, _, hA, _⟩ => by cases hA⟩
    | some c => exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨_, _, hA, _⟩ => by cases hA⟩
  | some A =>
    cases oc with
    | none => exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨_, _, _, hc, _⟩ => by cases hc⟩
    | some c =>
      constructor
      · intro h
        have h' : (chalOk X c && decide (σ.ctilde =
            X.chal (X.vkDigest vk.rho vk.beta2 vk.b) σ.pool σ.ctr msg (wNat X A vk σ c))) = true := h
        have h2 := Bool.and_eq_true_iff.mp h'
        exact ⟨A, c, rfl, rfl, h2.1, of_decide_eq_true h2.2⟩
      · rintro ⟨A', c', hA, hc, h1, h2⟩
        cases hA
        cases hc
        exact Bool.and_eq_true_iff.mpr ⟨h1, decide_eq_true h2⟩

/-! ## The same in `Rq q m` -/

section Ring

variable {q : Nat} [hq : PrimeModulus q] {m : Nat}

theorem ofNat_mod (x : Nat) : (PField.ofNat (x % q) : PField q) = PField.ofNat x :=
  PField.ext (Nat.mod_mod x q)

theorem ofNat_neg (x : Nat) :
    (PField.ofNat ((q - x % q) % q) : PField q) = neg (PField.ofNat x) :=
  PField.ext (Nat.mod_mod _ q)

theorem ofNat_smul (c x : Nat) :
    (PField.ofNat (c * x % q) : PField q) = mul (PField.ofNat c) (PField.ofNat x) :=
  (ofNat_mod (c * x)).trans (PField.ofNat_mul c x)

theorem map_nAdd : ∀ (u v : List Nat), u.length = v.length →
    (nAdd q u v).map (PField.ofNat (q := q)) = padd (u.map PField.ofNat) (v.map PField.ofNat)
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    show PField.ofNat ((x + y) % q) :: (nAdd q xs ys).map PField.ofNat =
      add (PField.ofNat x) (PField.ofNat y) :: padd (xs.map PField.ofNat) (ys.map PField.ofNat)
    rw [map_nAdd xs ys (Nat.succ.inj h), ofNat_mod, PField.ofNat_add]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_nNeg : ∀ v : List Nat,
    (nNeg q v).map (PField.ofNat (q := q)) = pneg (v.map PField.ofNat)
  | [] => rfl
  | x :: xs => by
    show PField.ofNat ((q - x % q) % q) :: (nNeg q xs).map PField.ofNat =
      neg (PField.ofNat x) :: pneg (xs.map PField.ofNat)
    rw [map_nNeg xs, ofNat_neg]

theorem map_nSmul (c : Nat) : ∀ v : List Nat,
    (nSmul q c v).map (PField.ofNat (q := q)) = psmul (PField.ofNat c) (v.map PField.ofNat)
  | [] => rfl
  | x :: xs => by
    show PField.ofNat (c * x % q) :: (nSmul q c xs).map PField.ofNat =
      mul (PField.ofNat c) (PField.ofNat x) :: psmul (PField.ofNat c) (xs.map PField.ofNat)
    rw [map_nSmul c xs, ofNat_smul]

theorem map_lastD {β : Type} (f : Nat → β) : ∀ (v : List Nat) (d : Nat),
    (v.map f).getLastD (f d) = f (lastD v d)
  | [], _ => rfl
  | x :: l, d => by
    show (f x :: l.map f).getLastD (f d) = f (lastD l x)
    rw [List.getLastD_cons]
    exact map_lastD f l x

theorem map_initL {β : Type} (f : Nat → β) : ∀ v : List Nat,
    (initL v).map f = (v.map f).dropLast
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    show f x :: (initL (y :: l)).map f = (f x :: f y :: l.map f).dropLast
    rw [List.dropLast_cons_cons]
    exact congrArg (List.cons (f x)) (map_initL f (y :: l))

theorem psmul_replicate_zero (c : PField q) : ∀ n : Nat,
    psmul c (List.replicate n (zero : PField q)) = List.replicate n zero
  | 0 => rfl
  | n + 1 => by
    show mul c zero :: psmul c (List.replicate n zero) = zero :: List.replicate n zero
    rw [mul_zero, psmul_replicate_zero c n]

theorem padd_replicate_zero : ∀ p : List (PField q),
    padd p (List.replicate p.length zero) = p
  | [] => rfl
  | a :: p => by
    show add a zero :: padd p (List.replicate p.length zero) = a :: p
    rw [add_zero, padd_replicate_zero p]

theorem cyclo_len : (cyclo q m).low.length = m + 1 := by
  show (List.replicate m (zero : PField q)).length + 1 = m + 1
  rw [List.length_replicate]

/-- Multiplication by `X` modulo `X^(m+1) + 1`: the last coefficient comes round negated. -/
theorem mulXmod_cyclo (a : List (PField q)) (h : a.length = m + 1) :
    mulXmod (cyclo q m).low a = neg (a.getLastD zero) :: a.dropLast := by
  have hne : a ≠ [] := fun e => by
    rw [e] at h
    exact Nat.succ_ne_zero m h.symm
  have hd : a.dropLast.length = m := by
    rw [List.length_dropLast, h, Nat.add_sub_cancel]
  show padd (zero :: a).dropLast
      (psmul (neg (a.getLastD zero)) (one :: List.replicate m zero)) = _
  rw [List.dropLast_cons_of_ne_nil hne]
  show add zero (mul (neg (a.getLastD zero)) one) ::
      padd a.dropLast (psmul (neg (a.getLastD zero)) (List.replicate m zero)) = _
  rw [zero_add, mul_one, psmul_replicate_zero, ← hd, padd_replicate_zero]

theorem map_nShift (v : List Nat) (h : v.length = m + 1) :
    (nShift q v).map (PField.ofNat (q := q)) = mulXmod (cyclo q m).low (v.map PField.ofNat) := by
  have hl : (v.map (PField.ofNat (q := q))).length = m + 1 := (List.length_map _).trans h
  rw [mulXmod_cyclo _ hl]
  show PField.ofNat ((q - lastD v 0 % q) % q) :: (initL v).map PField.ofNat =
    neg ((v.map PField.ofNat).getLastD zero) :: (v.map PField.ofNat).dropLast
  rw [ofNat_neg, map_initL]
  exact congrArg (fun t => neg t :: (v.map (PField.ofNat (q := q))).dropLast)
    (map_lastD PField.ofNat v 0).symm

/-- A list of naturals as an element of the ring. -/
def toR (v : List Nat) : Rq q m := red (cyclo q m) (Pol.mk (v.map PField.ofNat))

/-- An element's canonical coefficients. -/
def ofR (a : Rq q m) : List Nat := a.1.map PField.val

theorem toR_val (v : List Nat) (h : v.length = m + 1) :
    (toR (q := q) (m := m) v).1 = v.map PField.ofNat :=
  modg_self (cyclo q m) _ (((List.length_map _).trans h).trans cyclo_len.symm)

theorem toR_zeros : toR (q := q) (m := m) (List.replicate (m + 1) 0) = zero := by
  apply K.ext
  rw [toR_val _ List.length_replicate]
  show (List.replicate (m + 1) 0).map PField.ofNat = List.replicate (cyclo q m).low.length zero
  rw [cyclo_len]
  exact List.map_replicate

theorem toR_add (u v : List Nat) (h : u.length = v.length) :
    toR (q := q) (m := m) (nAdd q u v) = add (toR u) (toR v) := by
  show red (cyclo q m) (Pol.mk ((nAdd q u v).map PField.ofNat)) =
    add (red (cyclo q m) (Pol.mk (u.map PField.ofNat)))
      (red (cyclo q m) (Pol.mk (v.map PField.ofNat)))
  rw [map_nAdd u v h, ← red_add, Pol.mk_add]

theorem toR_sub (u v : List Nat) (h : u.length = v.length) :
    toR (q := q) (m := m) (nSub q u v) = sub (toR u) (toR v) := by
  show red (cyclo q m) (Pol.mk ((nAdd q u (nNeg q v)).map PField.ofNat)) =
    sub (red (cyclo q m) (Pol.mk (u.map PField.ofNat)))
      (red (cyclo q m) (Pol.mk (v.map PField.ofNat)))
  rw [map_nAdd u (nNeg q v) (h.trans (length_nNeg q v).symm), map_nNeg, ← red_sub, Pol.mk_sub]

theorem toR_shift (v : List Nat) (h : v.length = m + 1) :
    toR (q := q) (m := m) (nShift q v) = K.mulX (cyclo q m) (toR v) := by
  apply K.ext
  rw [toR_val _ (length_nShift q v m h), map_nShift v h]
  show mulXmod (cyclo q m).low (v.map PField.ofNat) =
    mulXmod (cyclo q m).low (toR (q := q) (m := m) v).1
  rw [toR_val v h]

theorem toR_smul (c : Nat) (b : List Nat) (h : b.length = m + 1) :
    toR (q := q) (m := m) (nSmul q c b) = K.smul (cyclo q m) (PField.ofNat c) (toR b) := by
  apply K.ext
  rw [toR_val _ ((length_nSmul q c b).trans h), map_nSmul]
  show psmul (PField.ofNat c) (b.map PField.ofNat) =
    psmul (PField.ofNat c) (toR (q := q) (m := m) b).1
  rw [toR_val b h]

theorem toR_nMul_horner (b : List Nat) (hb : b.length = m + 1) : ∀ a : List Nat,
    toR (q := q) (m := m) (nMul q m a b) =
      (a.map PField.ofNat).foldr
        (fun c acc => add (K.mulX (cyclo q m) acc) (K.smul (cyclo q m) c (toR b))) zero
  | [] => toR_zeros
  | c :: a => by
    have hl := length_nMul q m b hb a
    show toR (nAdd q (nShift q (nMul q m a b)) (nSmul q c b)) =
      add (K.mulX (cyclo q m) ((a.map PField.ofNat).foldr
          (fun c acc => add (K.mulX (cyclo q m) acc) (K.smul (cyclo q m) c (toR b))) zero))
        (K.smul (cyclo q m) (PField.ofNat c) (toR b))
    rw [toR_add _ _ ((length_nShift q _ m hl).trans ((length_nSmul q c b).trans hb).symm),
      toR_shift _ hl, toR_smul c b hb, toR_nMul_horner b hb a]

/-- **The verifier's product is the ring's.** -/
theorem toR_mul (a b : List Nat) (hb : b.length = m + 1) :
    toR (q := q) (m := m) (nMul q m a b) = mul (toR a) (toR b) :=
  (toR_nMul_horner b hb a).trans (K.mul_horner (cyclo q m) (toR b) (a.map PField.ofNat)).symm

theorem map_val_ofNat : ∀ v : List Nat, (∀ x ∈ v, x < q) →
    (v.map (PField.ofNat (q := q))).map PField.val = v
  | [], _ => rfl
  | x :: xs, h => by
    show x % q :: (xs.map (PField.ofNat (q := q))).map PField.val = x :: xs
    rw [Nat.mod_eq_of_lt (h x List.mem_cons_self),
      map_val_ofNat xs fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem ofR_toR (v : List Nat) (h : v.length = m + 1) (hc : ∀ x ∈ v, x < q) :
    ofR (toR (q := q) (m := m) v) = v := by
  show (toR (q := q) (m := m) v).1.map PField.val = v
  rw [toR_val v h]
  exact map_val_ofNat v hc

def dotR : List (Rq q m) → List (Rq q m) → Rq q m
  | a :: as, z :: zs => add (mul a z) (dotR as zs)
  | _, _ => zero

/-- The rows `A z + z' - c b` in the ring. -/
def wRowsR (c : Rq q m) (z : List (Rq q m)) :
    List (List (Rq q m)) → List (Rq q m) → List (Rq q m) → List (Rq q m)
  | row :: rows, zp :: zps, b :: bs => sub (add (dotR row z) zp) (mul c b) :: wRowsR c z rows zps bs
  | _, _, _ => []

omit hq in
theorem length_dotN (z : List (List Nat)) (hz : ∀ p ∈ z, p.length = m + 1) :
    ∀ row : List (List Nat), (dotN q m row z).length = m + 1 := by
  induction z with
  | nil =>
    intro row
    cases row <;> exact List.length_replicate
  | cons z0 zs ih =>
    intro row
    cases row with
    | nil => exact List.length_replicate
    | cons a as =>
      have h0 := length_nMul q m z0 (hz z0 List.mem_cons_self) a
      have h1 := ih (fun p hp => hz p (List.mem_cons_of_mem z0 hp)) as
      show (nAdd q (nMul q m a z0) (dotN q m as zs)).length = m + 1
      rw [length_nAdd q _ _ (h0.trans h1.symm), h0]

theorem toR_dotN (z : List (List Nat)) (hz : ∀ p ∈ z, p.length = m + 1) :
    ∀ row : List (List Nat),
      toR (q := q) (m := m) (dotN q m row z) = dotR (row.map toR) (z.map toR) := by
  induction z with
  | nil =>
    intro row
    cases row <;> exact toR_zeros
  | cons z0 zs ih =>
    intro row
    cases row with
    | nil => exact toR_zeros
    | cons a as =>
      have hz0 := hz z0 List.mem_cons_self
      have hrest : ∀ p ∈ zs, p.length = m + 1 := fun p hp => hz p (List.mem_cons_of_mem z0 hp)
      show toR (nAdd q (nMul q m a z0) (dotN q m as zs)) =
        add (mul (toR a) (toR z0)) (dotR (as.map toR) (zs.map toR))
      rw [toR_add _ _ ((length_nMul q m z0 hz0 a).trans (length_dotN zs hrest as).symm),
        toR_mul a z0 hz0, ih hrest as]

theorem wRows_eq (cq : List Nat) (z : List (List Nat)) (hz : ∀ p ∈ z, p.length = m + 1) :
    ∀ (A : List (List (List Nat))) (zp b : List (List Nat)),
      (∀ p ∈ zp, p.length = m + 1) → (∀ p ∈ b, p.length = m + 1) →
      wRows q m cq z A zp b =
        (wRowsR (toR (q := q) (m := m) cq) (z.map toR) (A.map fun row => row.map toR)
          (zp.map toR) (b.map toR)).map ofR
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _ => rfl
  | row :: rows, zp0 :: zps, b0 :: bs, hzp, hb => by
    have hzp0 := hzp zp0 List.mem_cons_self
    have hb0 := hb b0 List.mem_cons_self
    have hd := length_dotN (q := q) z hz row
    have hs : (nAdd q (dotN q m row z) zp0).length = m + 1 :=
      (length_nAdd q _ _ (hd.trans hzp0.symm)).trans hd
    have hm := length_nMul q m b0 hb0 cq
    have hw : (nSub q (nAdd q (dotN q m row z) zp0) (nMul q m cq b0)).length = m + 1 :=
      (length_nAdd q _ _ (hs.trans ((length_nNeg q _).trans hm).symm)).trans hs
    have hcan : ∀ x ∈ nSub q (nAdd q (dotN q m row z) zp0) (nMul q m cq b0), x < q :=
      nAdd_lt q_pos _ _
    have hR : toR (q := q) (m := m) (nSub q (nAdd q (dotN q m row z) zp0) (nMul q m cq b0)) =
        sub (add (dotR (row.map toR) (z.map toR)) (toR zp0)) (mul (toR cq) (toR b0)) := by
      rw [toR_sub _ _ (hs.trans hm.symm), toR_add _ _ (hd.trans hzp0.symm), toR_dotN z hz row,
        toR_mul cq b0 hb0]
    have ih := wRows_eq cq z hz rows zps bs
      (fun p hp => hzp p (List.mem_cons_of_mem zp0 hp))
      (fun p hp => hb p (List.mem_cons_of_mem b0 hp))
    show nSub q (nAdd q (dotN q m row z) zp0) (nMul q m cq b0) :: wRows q m cq z rows zps bs =
      ofR (sub (add (dotR (row.map toR) (z.map toR)) (toR zp0)) (mul (toR cq) (toR b0))) ::
        (wRowsR (toR (q := q) (m := m) cq) (z.map toR) (rows.map fun row => row.map toR)
          (zps.map toR) (bs.map toR)).map ofR
    rw [← hR, ofR_toR _ hw hcan, ih]

/-- `w = A z + z' - c b` in `Rq q m`, as canonical coefficients. -/
def wMath (X : Scheme q m) (A : List (List (List Nat))) (vk : Vk) (σ : Sig) (c : List Int) :
    List (List Nat) :=
  (wRowsR (toR (q := q) (m := m) (cNat q c)) (σ.z.map toR)
    ((decodeMat X A).map fun row => row.map toR) (σ.z'.map toR)
    ((decodeVec X vk.b).map toR)).map ofR

/-- **What the certificate's verifier accepts.** -/
def Accepts (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig) : Prop :=
  PolysOk q m X.rows vk.b ∧ PolysOk q m X.cols σ.z ∧ PolysOk q m X.rows σ.z' ∧
  (∀ p ∈ decodeVec X vk.b, p.length = m + 1) ∧
  (∀ p ∈ σ.z ++ σ.z', ∀ x ∈ p, -(X.binf : Int) ≤ centre q x ∧ centre q x ≤ X.binf) ∧
  vecSqZ q σ.z + vecSqZ q σ.z' ≤ (vk.beta2 : Int) ∧
  ∃ A c, expandA X vk.rho = some A ∧ ball X σ.ctilde = some c ∧ chalOk X c = true ∧
    σ.ctilde = X.chal (X.vkDigest vk.rho vk.beta2 vk.b) σ.pool σ.ctr msg (wMath X A vk σ c)

theorem wNat_eq_wMath (X : Scheme q m) (A : List (List (List Nat))) (vk : Vk) (σ : Sig)
    (c : List Int) (hz : ∀ p ∈ σ.z, p.length = m + 1) (hz' : ∀ p ∈ σ.z', p.length = m + 1)
    (hb : ∀ p ∈ decodeVec X vk.b, p.length = m + 1) : wNat X A vk σ c = wMath X A vk σ c :=
  wRows_eq (cNat q c) σ.z hz (decodeMat X A) σ.z' (decodeVec X vk.b) hz' hb

/-- **The verifier accepts exactly what `Accepts` says.** -/
theorem cert_accept_iff (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig) :
    certVerify X vk msg σ = true ↔ Accepts X vk msg σ := by
  rw [certVerify_parts]
  unfold Accepts
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have p1 := (polysOk_iff q m X.rows vk.b).mp h1
    have p2 := (polysOk_iff q m X.cols σ.z).mp h2
    have p3 := (polysOk_iff q m X.rows σ.z').mp h3
    have p4 := (lensOk_iff m (decodeVec X vk.b)).mp h4
    have hcan : ∀ p ∈ σ.z ++ σ.z', ∀ x ∈ p, x < q := fun p hp x hx => by
      rcases List.mem_append.mp hp with h | h
      · exact (p2.2 p h).2 x hx
      · exact (p3.2 p h).2 x hx
    have e1 := vecSq_cast q σ.z fun p hp x hx => (p2.2 p hp).2 x hx
    have e2 := vecSq_cast q σ.z' fun p hp x hx => (p3.2 p hp).2 x hx
    have h6' : vecSq q σ.z + vecSq q σ.z' ≤ vk.beta2 := of_decide_eq_true h6
    obtain ⟨A, c, hA, hc, hch, hw⟩ := (tailOk_iff X vk msg σ _ _).mp h7
    refine ⟨p1, p2, p3, p4, (infOk_iff q X.binf _ hcan).mp h5, ?_, A, c, hA, hc, hch, ?_⟩
    · rw [← e1, ← e2]
      omega
    · rw [← wNat_eq_wMath X A vk σ c (fun p hp => (p2.2 p hp).1) (fun p hp => (p3.2 p hp).1) p4]
      exact hw
  · rintro ⟨p1, p2, p3, p4, p5, p6, A, c, hA, hc, hch, hw⟩
    have hcan : ∀ p ∈ σ.z ++ σ.z', ∀ x ∈ p, x < q := fun p hp x hx => by
      rcases List.mem_append.mp hp with h | h
      · exact (p2.2 p h).2 x hx
      · exact (p3.2 p h).2 x hx
    have e1 := vecSq_cast q σ.z fun p hp x hx => (p2.2 p hp).2 x hx
    have e2 := vecSq_cast q σ.z' fun p hp x hx => (p3.2 p hp).2 x hx
    rw [← e1, ← e2] at p6
    have hw' : σ.ctilde = X.chal (X.vkDigest vk.rho vk.beta2 vk.b) σ.pool σ.ctr msg
        (wNat X A vk σ c) := by
      rw [wNat_eq_wMath X A vk σ c (fun p hp => (p2.2 p hp).1) (fun p hp => (p3.2 p hp).1) p4]
      exact hw
    exact ⟨(polysOk_iff q m X.rows vk.b).mpr p1, (polysOk_iff q m X.cols σ.z).mpr p2,
      (polysOk_iff q m X.rows σ.z').mpr p3, (lensOk_iff m (decodeVec X vk.b)).mpr p4,
      (infOk_iff q X.binf _ hcan).mpr p5, decide_eq_true (by omega),
      (tailOk_iff X vk msg σ _ _).mpr ⟨A, c, hA, hc, hch, hw'⟩⟩

/-- A refused seed is not accepted, whatever the signature. -/
theorem not_accepts_of_expand_none (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig)
    (h : expandA X vk.rho = none) : ¬ Accepts X vk msg σ := by
  rintro ⟨_, _, _, _, _, _, A, _, hA, _⟩
  rw [h] at hA
  cases hA

/-- A seed whose bytes run out before the challenge is sampled is not accepted. -/
theorem not_accepts_of_ball_none (X : Scheme q m) (vk : Vk) (msg : List Nat) (σ : Sig)
    (h : ball X σ.ctilde = none) : ¬ Accepts X vk msg σ := by
  rintro ⟨_, _, _, _, _, _, _, c, _, hc, _⟩
  rw [h] at hc
  cases hc

end Ring

/-! ## A small instance, evaluated by the kernel

`q = 97`, `X^4 + 1`, a 2 × 2 matrix, weight 2, `B∞ = 20`. The stream, the bytes and the two hashes are
arithmetic stand-ins (`cert/toy/toy.py` is the same scheme in Python and found the numbers). -/

def toyX : Scheme 97 3 where
  rows := 2
  cols := 2
  kappa := 2
  binf := 20
  cap := 200000
  candBits := 7
  xofA := fun rho r s => (List.range 6).map fun k =>
    (37 * (rho.headD 0 + 7 * r + 13 * s) + 11 * k * k + 5 * k + 3) % 100
  ballBytes := fun ct => [ct.headD 0 % 256, 0, 0, 0, 0, 0, 0, 0] ++
    (List.range 24).map fun k => (ct.headD 0 * (k + 3) + 2 * k + 1) % 5
  decode := fun p => p
  vkDigest := fun rho beta2 b =>
    [(rho.foldr (fun x acc => x + acc) 0 + 3 * beta2 +
      (b.map fun p => p.foldr (fun x acc => x + acc) 0).foldr (fun x acc => x + acc) 0) % 1009]
  chal := fun dig pool ctr msg w =>
    [(dig ++ [pool, ctr] ++ msg ++ w.foldr (fun p acc => p ++ acc) []).foldl
      (fun acc x => (acc * 31 + x) % 1000003) 7]

/-- The key `b = A s + e` of `s = (1 - X + 2X³, X + X² - X³)`, `e = (-1 + X², 2 - X² + X³)`. -/
def toyVk : Vk := ⟨[2], 2000, [[68, 49, 58, 48], [12, 87, 18, 23]]⟩

def toyMsg : List Nat := [42, 7]

/-- The signature with `y = (5 - 4X + 3X², -1 + 4X + 2X² - 6X³)`, `y' = (3 + 3X - 2X² + X³,
-5X + 2X² + 4X³)` and the challenge `c = -X - X²`. -/
def toySig : Sig := ⟨9, 0, [280807], [[7, 94, 3, 1], [96, 3, 1, 89]], [[4, 4, 96, 0], [0, 91, 0, 5]]⟩

/-- The verifier accepts it. -/
theorem toy_verifies : certVerify toyX toyVk toyMsg toySig = true := by decide +kernel

/-- **A signature that `Accepts`.** -/
theorem toy_accepts : Accepts toyX toyVk toyMsg toySig :=
  (cert_accept_iff toyX toyVk toyMsg toySig).mp toy_verifies

theorem toy_y_bounded : Bounded 97 5 [5, 93, 3, 0] := by decide

theorem toy_s_bounded : Bounded 97 2 [1, 96, 0, 2] := by decide

theorem toy_c_ternary : TernN 97 [0, 96, 96, 0] := by decide

/-- The premises of `partial_bound` hold together on the first coordinate of that signature:
`y₀ = 5 - 4X + 3X²` within 5, `s₀ = 1 - X + 2X³` within 2, `c = -X - X²` of weight 2. -/
theorem toy_partial_short :
    Bounded 97 (5 + 2 * 2) (nAdd 97 [5, 93, 3, 0] (nMul 97 3 [0, 96, 96, 0] [1, 96, 0, 2])) :=
  partial_bound (by decide) 3 5 2 2 [5, 93, 3, 0] [1, 96, 0, 2] [0, 96, 96, 0]
    toy_y_bounded toy_s_bounded toy_c_ternary (by decide)

/-- And the result is the signature's first polynomial. -/
theorem toy_partial_is_z : nAdd 97 [5, 93, 3, 0] (nMul 97 3 [0, 96, 96, 0] [1, 96, 0, 2]) =
    [7, 94, 3, 1] := by decide

/-- The seed `0` has a candidate at or above `q`: `Expand` refuses it, and nothing is accepted under
it. -/
#tooth tooth_refused_seed : ¬ Accepts toyX ⟨[0], 2000, toyVk.b⟩ toyMsg toySig :=
  not_accepts_of_expand_none toyX ⟨[0], 2000, toyVk.b⟩ toyMsg toySig (by decide +kernel)

/-- The same signature on another message. -/
#tooth tooth_other_message : certVerify toyX toyVk [42, 8] toySig = false := by decide +kernel

/-- The same signer with a nonce coefficient of 40: `z` is over `B∞ = 20`. -/
#tooth tooth_z_over_bound :
    infOk 97 toyX.binf ([[41, 93, 4, 95], [95, 3, 0, 91]] ++ [[4, 4, 94, 0], [96, 90, 3, 4]]) = false ∧
    certVerify toyX toyVk toyMsg
      ⟨9, 0, [67379], [[41, 93, 4, 95], [95, 3, 0, 91]], [[4, 4, 94, 0], [96, 90, 3, 4]]⟩ = false :=
  by decide +kernel

/-- The signer answers with a challenge of weight 1 (one coefficient of `c` dropped). -/
#tooth tooth_wrong_weight :
    certVerify toyX toyVk toyMsg
      ⟨9, 0, [280807], [[5, 95, 2, 1], [0, 3, 2, 90]], [[4, 3, 96, 1], [96, 93, 0, 4]]⟩ = false :=
  by decide +kernel

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.cert_accept_iff PanZk.Zkvm.QuorumCert.toR_mul
  PanZk.Zkvm.QuorumCert.partial_bound PanZk.Zkvm.QuorumCert.norms_ok
  PanZk.Zkvm.QuorumCert.not_accepts_of_expand_none PanZk.Zkvm.QuorumCert.not_accepts_of_ball_none
  PanZk.Zkvm.QuorumCert.toy_verifies PanZk.Zkvm.QuorumCert.toy_accepts
  PanZk.Zkvm.QuorumCert.toy_partial_short PanZk.Zkvm.QuorumCert.tooth_refused_seed
  PanZk.Zkvm.QuorumCert.tooth_other_message PanZk.Zkvm.QuorumCert.tooth_z_over_bound
  PanZk.Zkvm.QuorumCert.tooth_wrong_weight

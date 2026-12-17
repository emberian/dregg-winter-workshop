import Hfhss.BonsaiReadout

/-!
# Greedy readout via a rounded score band

The hidden rows share a common integer scale. F is the final monotone
conversion into comparable integer ranks, including exact equality of
rounded ties. All score comparisons use this *same* F. A lower endpoint
must begin its entire rounding cell. An upper endpoint need only cover
the claimed rows in that cell. Different valid U values are possible.

The last part replaces signed score inequalities by field residue equations
with five checked radix-4096 digits. Both the score domain and digit range
matter. No polynomial commitment, floating-point or Rust refinement is
inferred from these arithmetic facts.
-/

namespace Hfhss.BonsaiBand

open Hfhss.BonsaiReadout

variable {n : Nat} {B L U : Int} {v : Fin n → Int} {F : Int → Int} {c : Fin n}

def Range (B : Int) (v : Fin n → Int) := ∀ i, -B ≤ v i ∧ v i ≤ B

def MonotoneOn (B : Int) (F : Int → Int) :=
  ∀ a b, -B ≤ a → a ≤ b → b ≤ B → F a ≤ F b

structure Cell (B : Int) (F : Int → Int) (L U : Int) : Prop where
  low : -B ≤ L
  ordered : L ≤ U
  high : U ≤ B
  left : L = -B ∨ F (L-1) < F L
  flat : F L = F U

def cap (c j : Fin n) (L U : Int) := if j.val < c.val then L-1 else U

structure Band (B : Int) (F : Int → Int) (v : Fin n → Int) (c : Fin n) (L U : Int)
    : Prop extends Cell B F L U where
  winner : L ≤ v c
  upper : ∀ j, v j ≤ cap c j L U

def Certified (B : Int) (F : Int → Int) (v : Fin n → Int) (c : Fin n) :=
  ∃ L U, Band B F v c L U

theorem in_cell (mono : MonotoneOn B F) (cert : Band B F v c L U) :
    F (v c) = F L := by
  have lo := cert.low
  have hi := cert.high
  have bound : v c ≤ U := by simpa [cap] using cert.upper c
  have a := mono L (v c) lo cert.winner (by omega)
  have b := mono (v c) U (Int.le_trans lo cert.winner) bound hi
  have := cert.flat
  omega

theorem sound (rng : Range B v) (mono : MonotoneOn B F)
    (cert : Band B F v c L U) : Greedy (F ∘ v) c := by
  have cell := in_cell mono cert
  have lo := cert.low
  have hi := cert.high
  have ord := cert.ordered
  intro j
  have r := rng j
  have h := cert.upper j
  unfold cap at h
  simp only [Function.comp_apply, Ahead]
  split at h
  · have below := mono (v j) (L-1) r.1 h (by omega)
    have := cert.left
    omega
  · have below := mono (v j) U r.1 h hi
    have := cert.flat
    omega

/-- Descending one step at a time until the plateau starts is a witness
of existence. A prover is free to search by a different method. -/
theorem find_left (mono : MonotoneOn B F) (x : Int) (lower : -B ≤ x) (upper : x ≤ B) :
    ∃ l, -B ≤ l ∧ l ≤ x ∧ F l = F x ∧ (l = -B ∨ F (l-1) < F l) := by
  have go : ∀ (k : Nat) (z : Int), -B ≤ z → z ≤ B → z+B ≤ k →
      ∃ l, -B ≤ l ∧ l ≤ z ∧ F l = F z ∧ (l = -B ∨ F (l-1) < F l) := by
    intro k
    induction k with
    | zero =>
      intro z lo hi room
      exact ⟨z,lo,Int.le_refl _,rfl,Or.inl (by omega)⟩
    | succ k ih =>
      intro z lo hi room
      by_cases stop : z = -B ∨ F (z-1) < F z
      · exact ⟨z,lo,Int.le_refl _,rfl,stop⟩
      have le := mono (z-1) z (by omega) (by omega) hi
      obtain ⟨l,a,b,d,e⟩ := ih (z-1) (by omega) (by omega) (by omega)
      exact ⟨l,a,by omega,by omega,e⟩
  exact go (x+B).toNat x lower upper (by omega)

/-- The maximum *raw* value is a valid U even when its index would lose
to an earlier ID after the final conversion. -/
theorem complete (rng : Range B v) (mono : MonotoneOn B F)
    (best : Greedy (F ∘ v) c) : Certified B F v c := by
  obtain ⟨l,lo,win,e,edge⟩ := find_left mono (v c) (rng c).1 (rng c).2
  obtain ⟨a,raw⟩ := best_exists v c
  have top (j : Fin n) : v j ≤ v a := by
    have := raw j
    unfold Ahead at this
    omega
  have tie : F (v c) = F (v a) := by
    have le := mono (v c) (v a) (rng c).1 (top c) (rng a).2
    have no := best a
    simp only [Function.comp_apply, Ahead] at no
    omega
  refine ⟨l,v a,⟨lo,Int.le_trans win (top c),(rng a).2,edge,e.trans tie⟩,win,?_⟩
  intro j
  unfold cap
  split
  · by_cases lt : v j < l
    · omega
    have le := mono l (v j) lo (by omega) (rng j).2
    have no := best j
    simp only [Function.comp_apply, Ahead] at no
    omega
  · exact top j

theorem certified_iff (rng : Range B v) (mono : MonotoneOn B F) :
    Certified B F v c ↔ Greedy (F ∘ v) c := by
  exact ⟨fun ⟨_,_,cert⟩ => sound rng mono cert, complete rng mono⟩

theorem winner_unique (rng : Range B v) (mono : MonotoneOn B F) (seed : Fin n) :
    ∃ a, Certified B F v a ∧ ∀ b, Certified B F v b → b = a := by
  obtain ⟨a,best⟩ := best_exists (F ∘ v) seed
  refine ⟨a, complete rng mono best, ?_⟩
  intro b other
  have left := best b
  have right := (certified_iff rng mono).mp other a
  apply Fin.ext
  unfold Ahead at *
  omega

private theorem left_le {K V : Int} (mono : MonotoneOn B F)
    (a : Band B F v c L U) (b : Band B F v c K V) : L ≤ K := by
  by_cases h : L ≤ K
  · exact h
  have lo := b.low
  have hi := a.high
  have ord := a.ordered
  have step := a.left
  have le := mono K (L - 1) lo (by omega) (by omega)
  have ea := in_cell mono a
  have eb := in_cell mono b
  omega

theorem left_unique {K V : Int} (mono : MonotoneOn B F)
    (a : Band B F v c L U) (b : Band B F v c K V) : L = K :=
  Int.le_antisymm (left_le mono a b) (left_le mono b a)

/-- The Rust search uses the entire plateau. Its additional right-edge
condition makes the *upper* endpoint canonical too. -/
def FullBand (B : Int) (F : Int → Int) (v : Fin n → Int) (c : Fin n) (L U : Int) :=
  Band B F v c L U ∧ (U = B ∨ F U < F (U+1))

theorem full_complete (rng : Range B v) (mono : MonotoneOn B F)
    (best : Greedy (F ∘ v) c) : ∃ l u, FullBand B F v c l u := by
  obtain ⟨l,u,h⟩ := complete rng mono best
  let rev := fun x => -F (-x)
  have rm : MonotoneOn B rev := by
    intro a b lo le hi
    have e := mono (-b) (-a) (by omega) (by omega) (by omega)
    unfold rev
    omega
  have lo := h.low
  have hi := h.high
  have le := h.ordered
  obtain ⟨r,rlo,rle,e,edge⟩ := find_left rm (-u) (by omega) (by omega)
  simp only [rev, Int.neg_neg] at e edge
  have flip : -(r-1) = -r + 1 := by omega
  rw [flip] at edge
  have := h.flat
  refine ⟨l,-r,⟨⟨lo,by omega,by omega,h.left,by omega⟩,h.winner,?_⟩,by omega⟩
  intro j
  have up := h.upper j
  unfold cap at *
  split at * <;> omega

private theorem right_le {K V : Int} (mono : MonotoneOn B F)
    (a : FullBand B F v c L U) (b : FullBand B F v c K V) : U ≤ V := by
  by_cases le : U ≤ V
  · exact le
  have lo := b.1.low
  have ord := b.1.ordered
  have hi := a.1.high
  have step := b.2
  have bound := mono (V+1) U (by omega) (by omega) hi
  have ea := (in_cell mono a.1).trans a.1.flat
  have eb := (in_cell mono b.1).trans b.1.flat
  omega

theorem full_unique {K V : Int} (mono : MonotoneOn B F)
    (a : FullBand B F v c L U) (b : FullBand B F v c K V) : L = K ∧ U = V :=
  ⟨left_unique mono a.1 b.1, Int.le_antisymm (right_le mono a b) (right_le mono b a)⟩

/-- Work in signed mathematical integers. A centered dot can be negative. -/
def M : Int := (511 * 127 * 5120) * (2^26 - 1)
def p61 : Int := 2^61 - 2^54 + 1

theorem dimensions :
    M = 22298439076408320 ∧
    2*M < (4096:Int)^5 ∧ (4096:Int)^5 + 2*M + 1 < p61 ∧
    (4096:Int)^4 < 2*M := by decide

/-- No ambiguity for the bounded signed scores themselves. -/
theorem unique_score {x y : Int} (hx : -M ≤ x ∧ x ≤ M) (hy : -M ≤ y ∧ y ≤ M)
    (eq : x % p61 = y % p61) : x = y := by
  have h : M = 22298439076408320 := dimensions.1
  have p : p61 = 2287828610704211969 := by decide
  rw [p] at eq
  omega

abbrev Limb := Fin 4096
abbrev Word := Fin 5 → Limb

def pack : (r : Nat) → (Fin r → Limb) → Nat
  | 0, _ => 0
  | r+1, a => (a 0).val + 4096 * pack r (fun j => a j.succ)

def unpack : (r : Nat) → Nat → (Fin r → Limb)
  | 0, _ => Fin.elim0
  | r+1, a => Fin.cases ⟨a%4096,Nat.mod_lt _ (by decide)⟩ (unpack r (a/4096))

theorem pack_lt (r : Nat) (a : Fin r → Limb) : pack r a < 4096^r := by
  induction r with
  | zero => simp [pack]
  | succ r ih =>
    have h := ih (fun j => a j.succ)
    have := (a 0).isLt
    rw [pack, Nat.pow_succ]
    omega

theorem pack_unpack (r a : Nat) (h : a < 4096^r) : pack r (unpack r a) = a := by
  induction r generalizing a with
  | zero => simp only [Nat.pow_zero] at h; exact Nat.eq_zero_of_le_zero (by omega) |>.symm
  | succ r ih =>
    rw [Nat.pow_succ] at h
    simp only [pack, unpack, Fin.cases_zero, Fin.cases_succ]
    rw [ih (a/4096) (by omega)]
    exact Nat.mod_add_div a 4096

/-- The relation the scalar residue check enforces. Each input digit must
already have been independently constrained to the radix alphabet. -/
def Open (z : Int) (w : Word) := (pack 5 w : Int) % p61 = z % p61

/-- A false inequality contributes a negative difference, potentially
as low as −2M−1 from the strict earlier-ID test. Even the largest
permitted digit tuple cannot wrap around to that residue. -/
theorem exact_gap {z : Int} (lo : -2*M-1 ≤ z) (hi : z ≤ 2*M)
    (w : Word) (ok : Open z w) : z = (pack 5 w : Int) := by
  have size : pack 5 w < 1152921504606846976 := pack_lt 5 w
  have p : p61 = 2287828610704211969 := by decide
  have b := dimensions.1
  unfold Open at ok
  rw [p] at ok
  omega

theorem gap_iff {z : Int} (lo : -2*M-1 ≤ z) (hi : z ≤ 2*M) :
    (∃ w, Open z w) ↔ 0 ≤ z := by
  constructor
  · rintro ⟨w,h⟩
    rw [exact_gap lo hi w h]
    omega
  · intro nz
    have size : z.toNat < 4096^5 := by
      have h := dimensions.1
      have a : (4096:Nat)^5 = 1152921504606846976 := by decide
      rw [a]
      omega
    exact ⟨unpack 5 z.toNat, by rw [Open, pack_unpack _ _ size, Int.toNat_of_nonneg nz]⟩

/-- Only the cell boundary tests use F. The remaining tests are modular
equalities plus digit range constraints. -/
def ResidueBand (F : Int → Int) (v : Fin n → Int) (c : Fin n) (L U : Int) : Prop :=
  Cell M F L U ∧ (∃ w, Open (v c-L) w) ∧ ∀ j, ∃ w, Open (cap c j L U - v j) w

theorem residue_iff (rng : Range M v) :
    ResidueBand F v c L U ↔ Band M F v c L U := by
  have aux (cell : Cell M F L U) :
      ((∃ w, Open (v c-L) w) ↔ L ≤ v c) ∧
      (∀ j, (∃ w, Open (cap c j L U - v j) w) ↔ v j ≤ cap c j L U) := by
    have lo := cell.low
    have ord := cell.ordered
    have hi := cell.high
    have r := rng c
    constructor
    · rw [gap_iff (by omega) (by omega)]
      omega
    · intro j
      have s := rng j
      unfold cap
      split <;> rw [gap_iff (by omega) (by omega)] <;> omega
  constructor
  · rintro ⟨cell,win,rest⟩
    exact ⟨cell,(aux cell).1.mp win,fun j => ((aux cell).2 j).mp (rest j)⟩
  · intro cert
    have h := aux cert.toCell
    exact ⟨cert.toCell,h.1.mpr cert.winner,fun j => (h.2 j).mpr (cert.upper j)⟩

theorem verified_iff (rng : Range M v) (mono : MonotoneOn M F) :
    (∃ L U, ResidueBand F v c L U) ↔ Greedy (F ∘ v) c := by
  simp only [residue_iff rng]
  exact certified_iff rng mono

private theorem bounded_term (a b : Int) (ha : -511 ≤ a ∧ a ≤ 511)
    (hb : -127 ≤ b ∧ b ≤ 127) : -64897 ≤ a*b ∧ a*b ≤ 64897 := by
  by_cases sign : 0 ≤ b
  · have lo := Int.mul_le_mul_of_nonneg_right ha.1 sign
    have hi := Int.mul_le_mul_of_nonneg_right ha.2 sign
    omega
  · have lo := Int.mul_le_mul_of_nonpos_right ha.2 (by omega : b ≤ 0)
    have hi := Int.mul_le_mul_of_nonpos_right ha.1 (by omega : b ≤ 0)
    omega

theorem dot_bound {k : Nat} (x w : Fin k → Int)
    (hx : ∀ i, -511 ≤ x i ∧ x i ≤ 511) (hw : ∀ i, -127 ≤ w i ∧ w i ≤ 127) :
    -64897 * (k : Int) ≤ dot x w ∧ dot x w ≤ 64897 * (k : Int) := by
  induction k with
  | zero => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
  | succ k ih =>
    have prev := ih (fun j => x j.succ) (fun j => w j.succ)
      (fun j => hx j.succ) (fun j => hw j.succ)
    have one := bounded_term _ _ (hx 0) (hw 0)
    have step : dot x w =
        x 0*w 0 + dot (fun j : Fin k => x j.succ) (fun j => w j.succ) := rfl
    rw [step]
    omega

/-- An exact signed row dot times its integer scale multiplier. The caller
must establish that mapping the integer score through the *common* cast
implements the intended per-column evaluation semantics. -/
def scaled {k : Nat} (x : Fin k → Int) (w : Fin n → Fin k → Int) (a : Fin n → Int)
    (i : Fin n) := dot x (w i) * a i

theorem scaled_range {k : Nat} (x : Fin k → Int) (w : Fin n → Fin k → Int) (a : Fin n → Int)
    (hk : k ≤ 5120) (hx : ∀ j, -511 ≤ x j ∧ x j ≤ 511)
    (hw : ∀ i j, -127 ≤ w i j ∧ w i j ≤ 127)
    (ha : ∀ i, -(2^26-1) ≤ a i ∧ a i ≤ 2^26-1) :
    Range M (scaled x w a) := by
  intro i
  unfold scaled
  have b := dot_bound x (w i) hx (hw i)
  have low : -332272640 ≤ dot x (w i) := by omega
  have high : dot x (w i) ≤ 332272640 := by omega
  have h := dimensions.1
  have m : -67108863 ≤ a i ∧ a i ≤ 67108863 := ha i
  by_cases sg : 0 ≤ a i
  · have h1 := Int.mul_le_mul_of_nonneg_right low sg
    have h2 := Int.mul_le_mul_of_nonneg_right high sg
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_right low (by omega : a i ≤ 0)
    have h2 := Int.mul_le_mul_of_nonpos_right high (by omega : a i ≤ 0)
    omega

theorem modular_winner (rng : Range M v) (mono : MonotoneOn M F) (seed : Fin n) :
    ∃ a, (∃ L U, ResidueBand F v a L U) ∧
      ∀ b, (∃ L U, ResidueBand F v b L U) → b = a := by
  obtain ⟨a,cert,uniq⟩ := winner_unique rng mono seed
  exact ⟨a,(verified_iff rng mono).mpr ((certified_iff rng mono).mp cert),
    fun b h => uniq b ((certified_iff rng mono).mpr ((verified_iff rng mono).mp h))⟩

/-- The prover may use arbitrary modular representatives. Only the
true scores need the signed bound. The public L and U themselves are
ordinary integers with the cell endpoint checks. -/
theorem same_residues {a b : Fin n → Int} (same : ∀ i, a i % p61 = b i % p61) :
    ResidueBand F a c L U ↔ ResidueBand F b c L U := by
  have below : (a c - L) % p61 = (b c - L) % p61 := by
    rw [Int.sub_emod, Int.sub_emod (b c), same]
  have above (j : Fin n) :
      (cap c j L U - a j) % p61 = (cap c j L U - b j) % p61 := by
    rw [Int.sub_emod, Int.sub_emod (cap c j L U) (b j), same]
  simp only [ResidueBand, Open, below, above]

/-- The candidate input, weights and row multipliers are authenticated
independently. The check receives only modular representatives of their
scaled scores. Any concrete implementation of the comparison must also
establish the common-cast order hypothesis below. -/
theorem projection_iff {k : Nat} (x : Fin k → Int)
    (w : Fin n → Fin k → Int) (a raw : Fin n → Int)
    (hk : k ≤ 5120) (hx : ∀ j, -511 ≤ x j ∧ x j ≤ 511)
    (hw : ∀ i j, -127 ≤ w i j ∧ w i j ≤ 127)
    (ha : ∀ i, -(2^26-1) ≤ a i ∧ a i ≤ 2^26-1)
    (eq : ∀ i, raw i % p61 = (scaled x w a i) % p61)
    (mono : MonotoneOn M F) :
    (∃ L U, ResidueBand F raw c L U) ↔ Greedy (F ∘ scaled x w a) c := by
  simp only [same_residues eq]
  exact verified_iff (scaled_range x w a hk hx hw ha) mono

/-- The candidate equation of the band range test uses a sentinel digit row.
This is the relation before any random folding or range-check protocol. -/
def Sentinel (F : Int → Int) (v : Fin n → Int) (c : Fin n) (L U : Int) : Prop :=
  Cell M F L U ∧ ∃ (gaps : Fin n → Word) (extra : Word),
    (∀ j, Open (cap c j L U - v j) (gaps j)) ∧
    ((pack 5 (gaps c) : Int) + pack 5 extra) % p61 = (U-L) % p61

theorem sentinel_iff : Sentinel F v c L U ↔ ResidueBand F v c L U := by
  have cap_c : cap c c L U = U := by simp [cap]
  have p : p61 = 2287828610704211969 := by decide
  constructor
  · rintro ⟨cell,gaps,extra,h,e⟩
    have win := h c
    rw [cap_c,Open,p] at win
    rw [p] at e
    exact ⟨cell,⟨extra,by rw [Open,p]; omega⟩,fun j => ⟨gaps j,h j⟩⟩
  · rintro ⟨cell,⟨extra,h⟩,rest⟩
    let gaps j := Classical.choose (rest j)
    have ok (j) : Open (cap c j L U - v j) (gaps j) := Classical.choose_spec (rest j)
    refine ⟨cell,gaps,extra,ok,?_⟩
    have win := ok c
    rw [cap_c,Open,p] at win
    rw [Open,p] at h
    rw [p]
    omega

namespace Controls

def tie : Fin 2 → Int := fun i => if i = 0 then 5 else 7
def rounded : Int → Int := fun x => x/4

/-- The lower raw score wins after rounding. -/
theorem earlier_wins :
    tie 0 < tie 1 ∧ Greedy (rounded ∘ tie) 0 ∧ ¬ Greedy tie 0 := by
  unfold Greedy Ahead
  decide

/-- Omitting the strict left-edge check would certify candidate 1. -/
theorem fake_left_edge :
    rounded 6 = rounded 7 ∧ 6 ≤ tie 1 ∧ (∀ j, tie j ≤ cap 1 j 6 7) ∧
      ¬(rounded (6-1) < rounded 6) ∧ ¬ Greedy (rounded ∘ tie) 1 := by
  unfold Greedy Ahead
  decide

/-- More than one U is legal if the observed rows omit the right end of a cell. -/
theorem multiple_upper :
    let s := fun (_ : Fin 1) => (5:Int)
    Band 9 rounded s 0 4 5 ∧ Band 9 rounded s 0 4 7 := by
  constructor <;> constructor
  all_goals first | exact ⟨by decide, by decide, by decide, by decide, by decide⟩ | decide

/-- With the smaller field a five-limb decomposition of a *negative* gap
can pass. Restricting the limb budget to 24 bits instead also rejects
honest gaps larger than the full 24-bit range. -/
theorem too_small :
    (∃ w : Word, (pack 5 w : Int) % (2147483647:Int) = (-1:Int) % 2147483647) ∧
    (∀ a : Fin 2 → Limb, (pack 2 a : Int) < 2*M) ∧
      (0:Int) % 2147483647 = 2147483647 % 2147483647 ∧ 2147483647 ≤ M := by
  refine ⟨⟨unpack 5 2147483646, ?_⟩,?_,by decide,by decide⟩
  · rw [pack_unpack _ _ (by decide)]
    decide
  · intro a
    have low : pack 2 a < 16777216 := pack_lt 2 a
    have := dimensions.1
    omega

end Controls

namespace InverseSqrt

/-- A fixed-point inverse-square-root *surrogate*. For scale K > 0,
choose N=K². We work only with natural arithmetic and require R>0.
A zero result is legal if N<R. -/
def floorRoot (N R : Nat) := Nat.sqrt (N/R)

def Bracket (N R u : Nat) := (u*u)*R ≤ N ∧ N < ((u+1)*(u+1))*R

theorem complete (N R : Nat) (pos : 0 < R) : Bracket N R (floorRoot N R) := by
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le _),
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt _)⟩

theorem unique {N R u v : Nat} (a : Bracket N R u) (b : Bracket N R v) : u = v := by
  have ordered {i j : Nat} (x : Bracket N R i) (y : Bracket N R j) : j ≤ i := by
    by_cases gt : i < j
    · have le := Nat.mul_le_mul_right R (Nat.mul_self_le_mul_self (Nat.succ_le_of_lt gt))
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans le y.1) x.2)
    · omega
  exact Nat.le_antisymm (ordered b a) (ordered a b)

theorem verifies {N R u : Nat} (pos : 0 < R) :
    Bracket N R u ↔ u = floorRoot N R := by
  exact ⟨fun h => unique h (complete _ _ pos), fun h => h.symm ▸ complete _ _ pos⟩

theorem rejects_zero (N u : Nat) : ¬Bracket N 0 u := by
  simp [Bracket]

end InverseSqrt

#print axioms sound
#print axioms complete
#print axioms winner_unique
#print axioms left_unique
#print axioms full_complete
#print axioms full_unique
#print axioms unique_score
#print axioms exact_gap
#print axioms gap_iff
#print axioms verified_iff
#print axioms scaled_range
#print axioms modular_winner
#print axioms projection_iff
#print axioms sentinel_iff
#print axioms Controls.earlier_wins
#print axioms Controls.fake_left_edge
#print axioms Controls.multiple_upper
#print axioms Controls.too_small
#print axioms InverseSqrt.verifies

end Hfhss.BonsaiBand

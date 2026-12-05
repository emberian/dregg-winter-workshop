import Dsig.Emit.P256.Ecdsa
import Dsig.Emit.P256.EcdsaMath

/-! # What one row of each table of `ecdsaDescriptor` says over the integers

`ν` is the integer environment of a row (`rowZ`: every column a canonical representative in
`[0, p61)`), and `GatesZ ν gs` says the gates `gs` vanish modulo `p61` on it. The lemmas here
turn the gates of a table into the facts `Ecdsa/Sound` chains together:

* `ec_add`: an `ec` row whose inputs stand for `A` and `B` outputs `C.pointAdd A B` (`add_rep`);
* `ec_p2_*`: the second input of a doubling, an addition and the first row;
* `ec_acc`: the scalar accumulators;
* `fin_row`, `key_row`: the scalar equations and the key and abscissa checks.

`ECfg.WF` collects the closed side conditions on a configuration (limb sizes, slot bounds below
`p61`, the curve constants); `Ecdsa/Sound` checks them for P-256 by evaluation in the kernel.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-- Every column of the environment is a canonical representative. -/
def InRange (ν : String → Int) : Prop := ∀ k, 0 ≤ ν k ∧ ν k < 2287828610704211969

namespace ECfg

variable (c : ECfg)

/-- The value of the `L`-limb number `nm`. -/
def val (ν : String → Int) (nm : String) : Int := lval c.cfg.B ((limbCols nm c.L).map ν)

/-- The value of the `Lq`-limb quotient `nm`. -/
def valQ (ν : String → Int) (nm : String) : Int := lval c.cfg.B ((limbCols nm c.Lq).map ν)

/-- Closed side conditions on a configuration. -/
structure WF : Prop where
  hB : c.cfg.B < p61
  hfitE : ∀ S ∈ c.ecSlots, slotFits c.cfg S = true
  hfitF : ∀ S ∈ c.finSlots, slotFits c.cfg S = true
  hfitK : ∀ S ∈ c.keySlots, slotFits c.cfg S = true
  hp : 1 < c.C.p
  hn : 1 < c.C.n
  hpn : c.C.p ≤ 2 * c.C.n
  hgx : c.C.gx < c.C.p
  hgy : c.C.gy < c.C.p
  ha : c.C.a < c.C.p
  hb : c.C.b < c.C.p
  hpL : c.C.p < c.cfg.B ^ c.L
  hnL : c.C.n < c.cfg.B ^ c.L
  hoffQ : c.offQ * c.C.p < c.cfg.B ^ (c.L + c.Lq)
  hoffL : c.offL * c.C.p < c.cfg.B ^ (c.L + 1)
  hkBits : c.kBits ≤ c.cfg.W
  hK : 0 < c.K
  hrows : c.rows = 2 * c.K
  hrowsP : c.rows < p61
  hUW : 0 < c.UW
  hUL : c.UW * c.UL = c.nbits
  hUWp : 2 ^ c.UW < p61
  hKn : c.K ≤ c.UW * c.UL
  hoffQE : c.offQE * c.C.p < c.cfg.B ^ (c.L + c.LqE)
  hkPull : c.pull = true → c.kBits = c.cfg.W
  hfold : c.fold = true → foldOk c.cfg.B c.C.p c.foldPos c.foldNeg = true
  hRngRows : c.ecRangeCols.length * c.rows < p61
  hfoldLen : c.fold = true → c.s0L.len ≤ c.foldPos.length ∧ c.s0R.len ≤ c.foldPos.length ∧
    c.s1L.len ≤ c.foldPos.length ∧ c.s1R.len ≤ c.foldPos.length ∧ c.s2L.len ≤ c.foldPos.length ∧
    c.s2R.len ≤ c.foldPos.length ∧ c.s3L.len ≤ c.foldPos.length ∧ c.s3R.len ≤ c.foldPos.length

theorem WF.hW (h : c.WF) : (2 : Int) ^ c.cfg.W < 2287828610704211969 := by
  have h1 := h.hB
  unfold LimbCfg.B at h1
  have h2 : ((2 ^ c.cfg.W : Nat) : Int) < ((2287828610704211969 : Nat) : Int) := Int.ofNat_lt.mpr h1
  rw [Int.natCast_pow] at h2
  exact h2

theorem WF.hB0 (_ : c.WF) : 0 < c.cfg.B := Nat.two_pow_pos _

/-! ## Generic helpers -/

theorem num_ok_of_lt {ν : String → Int} {nm : String} {L : Nat}
    (h : ∀ l ∈ limbCols nm L, 0 ≤ ν l ∧ ν l < 2 ^ c.cfg.W) : (PX.num (limbCols nm L) (c.B - 1)).Ok ν :=
  fun l hl => ⟨(h l hl).1, lt_pow_le_pred (h l hl).2⟩

theorem lval_num (ν : String → Int) (nm : String) :
    lval c.cfg.B ((c.num nm).ev ν) = c.val ν nm := rfl

theorem lval_numQ (ν : String → Int) (nm : String) :
    lval c.cfg.B ((c.numQ nm).ev ν) = c.valQ ν nm := rfl

theorem lval_constN (ν : String → Int) {L x : Nat} (h : x < c.cfg.B ^ L) :
    lval c.cfg.B ((c.constN L x).ev ν) = (x : Int) := by
  simp only [constN, PX.ev, B]
  rw [lval_cast, lvalN_digits _ _ _ h]

theorem lval_one (ν : String → Int) : lval c.cfg.B (ECfg.onePX.ev ν) = 1 := by
  simp [ECfg.onePX, PX.ev, lval]

theorem val_nonneg {ν : String → Int} {nm : String} (h : (c.num nm).Ok ν) : 0 ≤ c.val ν nm := by
  have hB : (0 : Int) ≤ (c.cfg.B : Int) := Int.natCast_nonneg _
  exact (lval_bd (c := ((c.B - 1 : Nat) : Int)) hB _ (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k hk)).1

theorem valQ_nonneg {ν : String → Int} {nm : String} (h : (c.numQ nm).Ok ν) : 0 ≤ c.valQ ν nm := by
  have hB : (0 : Int) ≤ (c.cfg.B : Int) := Int.natCast_nonneg _
  exact (lval_bd (c := ((c.B - 1 : Nat) : Int)) hB _ (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k hk)).1

/-- Limbwise equal numbers. -/
theorem limbs_eq {ν ν' : String → Int} {a b : String} {L : Nat}
    (h : ∀ i < L, ν (limbCol a i) = ν' (limbCol b i)) :
    (limbCols a L).map ν = (limbCols b L).map ν' := by
  simp only [limbCols, List.map_map]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem gatesZ_of_mem {ν : String → Int} {gs hs : List EmitPolyGate} (h : GatesZ ν gs)
    (hsub : ∀ g ∈ hs, g ∈ gs) : GatesZ ν hs := fun g hg => h g (hsub g hg)

/-- A gate that is a difference of two values in range. -/
theorem eq_of_gate {a b : Int} (h : (a - b) % (p61 : Int) = 0) (ha : 0 ≤ a ∧ a < 2287828610704211969)
    (hb : 0 ≤ b ∧ b < 2287828610704211969) : a = b := by
  have := eq_zero_of_emod_eq_zero h (by omega) (by omega)
  omega

/-! ## `ec`: bits and numbers -/

theorem ec_gates_split {ν : String → Int} (hg : GatesZ ν c.ecGates) :
    GatesZ ν (boolGates ecT c.ecBitCols) ∧ GatesZ ν (if c.pull then [] else c.numGates ecT c.ecNums) ∧
    GatesZ ν flagGates ∧ GatesZ ν c.g1Gates ∧ GatesZ ν c.p2Gates ∧ GatesZ ν c.cpGates ∧
    GatesZ ν c.accGates ∧ GatesZ ν (c.ecSlots.flatMap (slotGates c.cfg ecT)) := by
  unfold ecGates at hg
  exact ⟨hg.left.left.left.left.left.left.left, hg.left.left.left.left.left.left.right,
    hg.left.left.left.left.left.right, hg.left.left.left.left.right, hg.left.left.left.right,
    hg.left.left.right, hg.left.right, hg.right⟩

theorem mem_ecBitCols_flag {k : String} (h : k ∈ ecFlagCols) : k ∈ c.ecBitCols :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_ecBitCols_num (hp : c.pull = false) {nm : String} {l n : Nat} (h : (nm, l, n) ∈ c.ecNums)
    {k : String} (hk : k ∈ bitCols nm n) : k ∈ c.ecBitCols := by
  unfold ecBitCols; rw [hp]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(nm, l, n), h, hk⟩))

theorem mem_ecBitCols_slot (hp : c.pull = false) {S : Slot} (h : S ∈ c.ecSlots) {k : String}
    (hk : k ∈ slotCarryCols c.cfg S) : k ∈ c.ecBitCols := by
  unfold ecBitCols; rw [hp]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨S, h, hk⟩)

theorem mem_ecRangeCols_num (hp : c.pull = true) {nm : String} {l n : Nat} (h : (nm, l, n) ∈ c.ecNums)
    {k : String} (hk : k ∈ limbCols nm l) : k ∈ c.ecRangeCols := by
  unfold ecRangeCols; rw [if_pos hp]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(nm, l, n), h, hk⟩)

theorem mem_ecRangeCols_slot (hp : c.pull = true) {S : Slot} (h : S ∈ c.ecSlots) {k : String}
    (hk : k ∈ slotCarryCols c.cfg S) : k ∈ c.ecRangeCols := by
  unfold ecRangeCols ecDigitCols; rw [if_pos hp, if_pos hp]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨S, h, hk⟩)

theorem numGates_sub {tbl : String} {nums : List (String × Nat × Nat)} {nm : String} {l n : Nat}
    (h : (nm, l, n) ∈ nums) : ∀ g ∈ packGates c.cfg.W tbl nm l n, g ∈ c.numGates tbl nums :=
  fun _ hg => List.mem_flatMap.mpr ⟨(nm, l, n), h, hg⟩

theorem slotGates_sub {tbl : String} {Ss : List Slot} {S : Slot} (h : S ∈ Ss) :
    ∀ g ∈ slotGates c.cfg tbl S, g ∈ Ss.flatMap (slotGates c.cfg tbl) :=
  fun _ hg => List.mem_flatMap.mpr ⟨S, h, hg⟩

theorem modSlot_cdig (nm q : String) (lhs rhs : PX) : (c.modSlot nm lhs rhs q).cdig = c.ecDig := by
  unfold modSlot; split <;> rfl

/-- Every slot of `ec` has carry digits of `ecDig` bits. -/
theorem ecSlots_cdig : ∀ S ∈ c.ecSlots, S.cdig = c.ecDig := by
  intro S hS
  simp only [ecSlots, List.mem_cons, List.mem_nil_iff, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact c.modSlot_cdig _ _ _ _ | rfl

/-- A number committed as `n ≤ W · l` bits: limbs in `[0, 2^W)`, value the bits. -/
theorem num_of_bits (hwf : c.WF) {ν : String → Int} (hν : InRange ν) {tbl nm : String} {l n : Nat}
    {nums : List (String × Nat × Nat)} (hmem : (nm, l, n) ∈ nums)
    (hbits : ∀ k ∈ bitCols nm n, ν k = 0 ∨ ν k = 1) (hg : GatesZ ν (c.numGates tbl nums)) :
    (∀ k ∈ limbCols nm l, 0 ≤ ν k ∧ ν k < 2 ^ c.cfg.W) ∧
    (n ≤ c.cfg.W * l → lval ((2 : Int) ^ c.cfg.W) ((limbCols nm l).map ν) = lval 2 ((bitCols nm n).map ν)) :=
  pack_sound hν hwf.hW hbits (gatesZ_of_mem hg (c.numGates_sub hmem))

theorem lval_bits_lt {ν : String → Int} : ∀ (cols : List String), (∀ k ∈ cols, ν k = 0 ∨ ν k = 1) →
    0 ≤ lval 2 (cols.map ν) ∧ lval 2 (cols.map ν) < 2 ^ cols.length
  | [], _ => by simp [lval]
  | k :: ks, h => by
    have ih := lval_bits_lt ks (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hk := h k List.mem_cons_self
    simp only [List.map_cons, lval, List.length_cons, Int.pow_succ]
    rcases hk with hk | hk <;> rw [hk] <;> omega

/-- The columns of `ec` that its pulls into `rng` range-check, in range (empty without `pull`). -/
def RangeOk (ν : String → Int) : Prop := ∀ k ∈ c.ecRangeCols, 0 ≤ ν k ∧ ν k < 2 ^ c.cfg.W

/-- The facts every `ec` row has, whatever its inputs. -/
structure EcBasics (ν : String → Int) : Prop where
  flags : ∀ k ∈ ecFlagCols, ν k = 0 ∨ ν k = 1
  lam : (c.num "lam").Ok ν
  inv : (c.num "inv").Ok ν
  x3 : (c.num "x3").Ok ν
  y3 : (c.num "y3").Ok ν
  q0 : (c.numQE "q0").Ok ν
  q1 : (c.numQE "q1").Ok ν
  q2 : (c.numQE "q2").Ok ν
  q3 : (c.numQE "q3").Ok ν
  kx : (c.small "kx").Ok ν
  ky : (c.small "ky").Ok ν
  carries : ∀ S ∈ c.ecSlots, ∀ k ∈ slotCarryCols c.cfg S, 0 ≤ ν k ∧ ν k < 2 ^ S.cdig

theorem ec_flagbits {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates) :
    ∀ k ∈ ecFlagCols, ν k = 0 ∨ ν k = 1 :=
  fun k hk => bool_sound hν (c.ec_gates_split hg).1 k (c.mem_ecBitCols_flag hk)

theorem small_ok (hwf : c.WF) {ν : String → Int} (hν : InRange ν) {nm : String}
    (hmem : (nm, 1, c.kBits) ∈ c.ecNums) (hbits : ∀ k ∈ bitCols nm c.kBits, ν k = 0 ∨ ν k = 1)
    (hg : GatesZ ν (c.numGates ecT c.ecNums)) : (c.small nm).Ok ν := by
  have h := (c.num_of_bits hwf hν hmem hbits hg).2 (by have := hwf.hkBits; simp; omega)
  have hl := lval_bits_lt (bitCols nm c.kBits) hbits
  simp only [limbCols, List.range_one, List.map_cons, List.map_nil, lval, Int.mul_zero,
    Int.add_zero, bitCols, List.length_map, List.length_range] at h hl
  simp only [List.map_map] at h hl
  have hp : (2 : Int) ^ c.kBits = ((2 ^ c.kBits : Nat) : Int) := by norm_cast
  have h1 : 1 ≤ 2 ^ c.kBits := Nat.one_le_two_pow
  refine ⟨?_, ?_⟩
  · show 0 ≤ ν (limbCol nm 0)
    rw [h]; exact hl.1
  · show ν (limbCol nm 0) ≤ ((2 ^ c.kBits - 1 : Nat) : Int)
    rw [h]; omega

theorem ec_basics (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates)
    (hrg : c.RangeOk ν) : c.EcBasics ν := by
  obtain ⟨hbool, hnum, -⟩ := c.ec_gates_split hg
  have hbits := bool_sound hν hbool
  have hfl := c.ec_flagbits hν hg
  cases hp : c.pull
  · rw [hp] at hnum
    simp only [Bool.false_eq_true, ↓reduceIte] at hnum
    have nb : ∀ {nm : String} {l n : Nat}, (nm, l, n) ∈ c.ecNums →
        (∀ k ∈ limbCols nm l, 0 ≤ ν k ∧ ν k < 2 ^ c.cfg.W) := fun hmem =>
      (c.num_of_bits hwf hν hmem (fun k hk => hbits k (c.mem_ecBitCols_num hp hmem hk)) hnum).1
    have m : ∀ nm, (nm, c.L, c.nbits) ∈ c.ecNums → (c.num nm).Ok ν := fun nm hm => c.num_ok_of_lt (nb hm)
    have mq : ∀ nm, (nm, c.LqE, c.qbitsE) ∈ c.ecNums → (c.numQE nm).Ok ν := fun nm hm => c.num_ok_of_lt (nb hm)
    have sm : ∀ nm, (nm, 1, c.kBits) ∈ c.ecNums → (c.small nm).Ok ν := fun nm hm =>
      c.small_ok hwf hν hm (fun k hk => hbits k (c.mem_ecBitCols_num hp hm hk)) hnum
    have hd : c.ecDig = 1 := by simp [ecDig, hp]
    exact ⟨hfl, m _ (by simp [ecNums]), m _ (by simp [ecNums]), m _ (by simp [ecNums]),
      m _ (by simp [ecNums]), mq _ (by simp [ecNums]), mq _ (by simp [ecNums]), mq _ (by simp [ecNums]),
      mq _ (by simp [ecNums]), sm _ (by simp [ecNums]), sm _ (by simp [ecNums]),
      fun S hS k hk => by
        rw [c.ecSlots_cdig S hS, hd]; exact bit_digit (hbits k (c.mem_ecBitCols_slot hp hS hk))⟩
  · have nr : ∀ {nm : String} {l n : Nat}, (nm, l, n) ∈ c.ecNums →
        (∀ k ∈ limbCols nm l, 0 ≤ ν k ∧ ν k < 2 ^ c.cfg.W) := fun hmem k hk =>
      hrg k (c.mem_ecRangeCols_num hp hmem hk)
    have m : ∀ nm, (nm, c.L, c.nbits) ∈ c.ecNums → (c.num nm).Ok ν := fun nm hm => c.num_ok_of_lt (nr hm)
    have mq : ∀ nm, (nm, c.LqE, c.qbitsE) ∈ c.ecNums → (c.numQE nm).Ok ν := fun nm hm => c.num_ok_of_lt (nr hm)
    have hk := hwf.hkPull hp
    have sm : ∀ nm, (nm, 1, c.kBits) ∈ c.ecNums → (c.small nm).Ok ν := fun nm hm => by
      have := nr hm (limbCol nm 0) (by simp [limbCols])
      show 0 ≤ ν (limbCol nm 0) ∧ ν (limbCol nm 0) ≤ ((2 ^ c.kBits - 1 : Nat) : Int)
      rw [hk]
      exact ⟨this.1, lt_pow_le_pred this.2⟩
    have hd : c.ecDig = c.cfg.W := by simp [ecDig, hp]
    exact ⟨hfl, m _ (by simp [ecNums]), m _ (by simp [ecNums]), m _ (by simp [ecNums]),
      m _ (by simp [ecNums]), mq _ (by simp [ecNums]), mq _ (by simp [ecNums]), mq _ (by simp [ecNums]),
      mq _ (by simp [ecNums]), sm _ (by simp [ecNums]), sm _ (by simp [ecNums]),
      fun S hS k hk' => by
        rw [c.ecSlots_cdig S hS, hd]; exact hrg k (c.mem_ecRangeCols_slot hp hS hk')⟩

theorem bit_mul {a b : Int} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : 0 ≤ a * b ∧ a * b ≤ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem gate0 {a : Int} (h : a % (p61 : Int) = 0) (h1 : -2287828610704211969 < a)
    (h2 : a < 2287828610704211969) : a = 0 := eq_zero_of_emod_eq_zero h h2 h1

/-- The integer content of `flagGates`, for a row with `kd ka kg` bits. -/
structure EcFlags (ν : String → Int) : Prop where
  one : ν "fa" + ν "fb" + ν "fc" + ν "fd" + ν "fe" = 1
  a : ν "fa" = ν "fa" * ν "inf1"
  b1 : ν "fb" * ν "inf1" = 0
  b2 : ν "fb" = ν "fb" * ν "inf2"
  c1 : (ν "fc" + ν "fd" + ν "fe") * ν "inf1" = 0
  c2 : (ν "fc" + ν "fd" + ν "fe") * ν "inf2" = 0
  inf3 : ν "inf3" = ν "fa" * ν "inf2" + ν "fc"
  sone : ν "ka" = 1 → ν "so" + ν "sg" + ν "sq" + ν "sgq" = 1
  g1inf : ν "kg" = 1 → ν "inf1" = 0
  p2inf : ν "inf2" = ν "kd" * ν "inf1" + ν "ka" * (ν "so" + ν "sgq" * ν "gqinf")

theorem ec_flags (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates)
    (hkd : ν "kd" = 0 ∨ ν "kd" = 1) (hka : ν "ka" = 0 ∨ ν "ka" = 1) (hkg : ν "kg" = 0 ∨ ν "kg" = 1)
    : EcFlags ν := by
  have bf : ∀ k ∈ ecFlagCols, ν k = 0 ∨ ν k = 1 := c.ec_flagbits hν hg
  have hfa := bf "fa" (by decide)
  have hfb := bf "fb" (by decide)
  have hfc := bf "fc" (by decide)
  have hfd := bf "fd" (by decide)
  have hfe := bf "fe" (by decide)
  have hso := bf "so" (by decide)
  have hsg := bf "sg" (by decide)
  have hsq := bf "sq" (by decide)
  have hsgq := bf "sgq" (by decide)
  have hi1 := bf "inf1" (by decide)
  have hi2 := bf "inf2" (by decide)
  have hi3 := bf "inf3" (by decide)
  have hgi := bf "gqinf" (by decide)
  have hflag := (c.ec_gates_split hg).2.2.1
  simp only [GatesZ, flagGates, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hflag
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hflag
  simp only [eqG, evalZ, evalZAdd, evalZMul, ECfg.col, Int.mul_one, Int.add_zero] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have m1 := bit_mul hfa hi1
  have m2 := bit_mul hfb hi1
  have m3 := bit_mul hfb hi2
  have m4 := bit_mul hfa hi2
  have m5 := bit_mul hsgq hgi
  have m6 := bit_mul hkd hi1
  have m7 := bit_mul hkg hi1
  rw [p61_cast] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have hs1 : ν "fc" + ν "fd" + ν "fe" = 0 ∨ ν "fc" + ν "fd" + ν "fe" = 1 := by
    rcases hfc with h | h <;> rcases hfd with h' | h' <;> rcases hfe with h'' | h'' <;> rw [h, h', h''] at g1 ⊢ <;>
      rcases hfa with k | k <;> rcases hfb with k' | k' <;> rw [k, k'] at g1 <;> omega
  have m9 := bit_mul hs1 hi1
  have m10 := bit_mul hs1 hi2
  have m11 : 0 ≤ ν "ka" * (ν "so" + ν "sgq" * ν "gqinf") ∧ ν "ka" * (ν "so" + ν "sgq" * ν "gqinf") ≤ 2 := by
    rcases hka with h | h <;> rw [h] <;> omega
  have m12 : -1 ≤ ν "ka" * (ν "so" + (ν "sg" + (ν "sq" + ν "sgq")) - ↑(1 : Nat)) ∧
      ν "ka" * (ν "so" + (ν "sg" + (ν "sq" + ν "sgq")) - ↑(1 : Nat)) ≤ 3 := by
    rcases hka with h | h <;> rw [h] <;> omega
  have e5 : (ν "fc" + (ν "fd" + ν "fe")) = ν "fc" + ν "fd" + ν "fe" := by omega
  rw [e5] at g5 g6
  have bnd : ∀ {x : Int}, (x = 0 ∨ x = 1) → 0 ≤ x ∧ x ≤ 1 := fun h => by omega
  have := bnd hfa; have := bnd hfb; have := bnd hfc; have := bnd hfd; have := bnd hfe; have := bnd hso
  have := bnd hsg; have := bnd hsq; have := bnd hsgq; have := bnd hi1; have := bnd hi2; have := bnd hi3
  have := bnd hgi; have := bnd hkd; have := bnd hka; have := bnd hkg
  clear hg bf hν hwf hfa hfb hfc hfd hfe hso hsg hsq hsgq hi1 hi2 hi3 hgi hkd hka hkg hs1 bnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro h1; rw [h1] at g8; omega
  · intro h1; rw [h1] at g9; omega
  · omega

theorem ec_slot (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates)
    (hrg : c.RangeOk ν) {S : Slot} (hS : S ∈ c.ecSlots) (hl : S.lhs.Ok ν) (hr : S.rhs.Ok ν) :
    lval c.cfg.B (S.lhs.ev ν) = lval c.cfg.B (S.rhs.ev ν) :=
  slot_sound c.cfg S ecT ν (hwf.hfitE S hS) hl hr ((c.ec_basics hwf hν hg hrg).carries S hS)
    (gatesZ_of_mem (c.ec_gates_split hg).2.2.2.2.2.2.2 (c.slotGates_sub hS))

theorem fl_ok {ν : String → Int} {k : String} (h : ν k = 0 ∨ ν k = 1) : (ECfg.fl k).Ok ν := by
  show 0 ≤ ν k ∧ ν k ≤ ((1 : Nat) : Int)
  omega

theorem offP_val (hwf : c.WF) (ν : String → Int) :
    lval c.cfg.B (c.offP.ev ν) = (c.offQ : Int) * c.C.p := by
  rw [offP, lval_constN c ν hwf.hoffQ, Int.natCast_mul]

theorem offPE_val (hwf : c.WF) (ν : String → Int) :
    lval c.cfg.B (c.offPE.ev ν) = (c.offQE : Int) * c.C.p := by
  rw [offPE, lval_constN c ν hwf.hoffQE, Int.natCast_mul]

theorem offLP_val (hwf : c.WF) (ν : String → Int) :
    lval c.cfg.B (c.offLP.ev ν) = (c.offL : Int) * c.C.p := by
  rw [offLP, lval_constN c ν hwf.hoffL, Int.natCast_mul]

theorem pP_val (hwf : c.WF) (ν : String → Int) : lval c.cfg.B (c.pP.ev ν) = (c.C.p : Int) := by
  rw [pP, lval_constN c ν hwf.hpL]

theorem pN_val (hwf : c.WF) (ν : String → Int) : lval c.cfg.B (c.pN.ev ν) = (c.C.n : Int) := by
  rw [pN, lval_constN c ν hwf.hnL]

theorem modSlot_ok {ν : String → Int} {nm q : String} {lhs rhs : PX} (hl : lhs.Ok ν) (hr : rhs.Ok ν)
    (hq : (c.numQE q).Ok ν) : (c.modSlot nm lhs rhs q).lhs.Ok ν ∧ (c.modSlot nm lhs rhs q).rhs.Ok ν := by
  unfold modSlot
  split
  · exact ⟨⟨⟨hl, hr⟩, trivial⟩, ⟨⟨hl, hr⟩, hq, trivial⟩⟩
  · exact ⟨⟨hl, trivial⟩, ⟨hr, hq, trivial⟩⟩

/-- **A satisfied `modSlot` is a congruence modulo `p`**, folded or not. -/
theorem modSlot_cg (hwf : c.WF) (ν : String → Int) {nm q : String} {lhs rhs : PX}
    (hlen : c.fold = true → lhs.len ≤ c.foldPos.length ∧ rhs.len ≤ c.foldPos.length)
    (h : lval c.cfg.B ((c.modSlot nm lhs rhs q).lhs.ev ν) = lval c.cfg.B ((c.modSlot nm lhs rhs q).rhs.ev ν)) :
    Cg c.C.p (lval c.cfg.B (lhs.ev ν)) (lval c.cfg.B (rhs.ev ν)) := by
  unfold modSlot at h
  split at h
  · rename_i hf
    have hok := hwf.hfold hf
    obtain ⟨hl, hr⟩ := hlen hf
    have fl := fold_cg hok (lhs.ev ν) (Nat.le_trans (lhs.ev_len ν) hl)
    have fr := fold_cg hok (rhs.ev ν) (Nat.le_trans (rhs.ev_len ν) hr)
    simp only [PX.ev, lval_ladd, lval_lmul, offPE_val c hwf, pP_val c hwf] at h
    have hmid : Cg c.C.p
        (lval c.cfg.B (foldL (natCols c.foldPos) (lhs.ev ν)) - lval c.cfg.B (foldL (natCols c.foldNeg) (lhs.ev ν)))
        (lval c.cfg.B (foldL (natCols c.foldPos) (rhs.ev ν)) - lval c.cfg.B (foldL (natCols c.foldNeg) (rhs.ev ν))) := by
      apply Cg.of_slot (u := c.offQE) (v := lval c.cfg.B ((c.numQE q).ev ν))
      omega
    exact (fl.symm.trans hmid).trans fr
  · simp only [PX.ev, lval_ladd, lval_lmul, offPE_val c hwf, pP_val c hwf] at h
    exact Cg.of_slot (u := c.offQE) (v := lval c.cfg.B ((c.numQE q).ev ν)) (by rw [Int.mul_comm _ (c.C.p : Int)] at h ⊢; omega)

/-- The six congruences of an `ec` row: the four product slots modulo `p`, the two linear ones
as integer identities with their quotients. -/
theorem ec_slots (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates)
    (hrg : c.RangeOk ν)
    (hx1 : (c.num "x1").Ok ν) (hy1 : (c.num "y1").Ok ν) (hx2 : (c.num "x2").Ok ν) (hy2 : (c.num "y2").Ok ν) :
    let fc := ν "fc"; let fd := ν "fd"; let fe := ν "fe"
    let x1 := c.val ν "x1"; let y1 := c.val ν "y1"; let x2 := c.val ν "x2"; let y2 := c.val ν "y2"
    let x3 := c.val ν "x3"; let y3 := c.val ν "y3"; let lam := c.val ν "lam"; let inv := c.val ν "inv"
    let p : Int := c.C.p
    Cg c.C.p (fe * (inv * x2) + fd * (2 * (inv * y1))) (fe * (inv * x1) + (fd + fe) * 1) ∧
    Cg c.C.p (fe * (lam * x2 + y1) + fd * (2 * (lam * y1))) (fe * (lam * x1 + y2) + fd * (3 * (x1 * x1) + c.C.a)) ∧
    Cg c.C.p ((fd + fe) * (lam * lam)) ((fd + fe) * (x1 + x2 + x3)) ∧
    Cg c.C.p ((fd + fe) * (lam * x1)) ((fd + fe) * (lam * x3 + y1 + y3)) ∧
    (fc + fd) * x1 + c.offL * p = (fc + fd) * x2 + ν (limbCol "kx" 0) * p ∧
    fc * (y1 + y2) + fd * y1 + c.offL * p = fd * y2 + ν (limbCol "ky" 0) * p := by
  intro fc fd fe x1 y1 x2 y2 x3 y3 lam inv p
  have hb := c.ec_basics hwf hν hg hrg
  have bf : ∀ k ∈ ecFlagCols, (ECfg.fl k).Ok ν := fun k hk => fl_ok (hb.flags k hk)
  have hfc := bf "fc" (by decide)
  have hfd := bf "fd" (by decide)
  have hfe := bf "fe" (by decide)
  have hlen := hwf.hfoldLen
  have ms : ∀ {nm q : String} {L R : PX}, c.modSlot nm L R q ∈ c.ecSlots → L.Ok ν → R.Ok ν →
      (c.numQE q).Ok ν → (c.fold = true → L.len ≤ c.foldPos.length ∧ R.len ≤ c.foldPos.length) →
      Cg c.C.p (lval c.cfg.B (L.ev ν)) (lval c.cfg.B (R.ev ν)) := fun hS hl hr hq hl' =>
    c.modSlot_cg hwf ν hl' (c.ec_slot hwf hν hg hrg hS (c.modSlot_ok hl hr hq).1 (c.modSlot_ok hl hr hq).2)
  have h0 := ms (nm := "s0") (L := c.s0L) (R := c.s0R) (by simp [ecSlots, s0])
    ⟨⟨hfe, hb.inv, hx2⟩, hfd, trivial, hb.inv, hy1⟩ ⟨⟨hfe, hb.inv, hx1⟩, ⟨hfd, hfe⟩, trivial⟩ hb.q0
    (fun hf => ⟨(hlen hf).1, (hlen hf).2.1⟩)
  have h1 := ms (nm := "s1") (L := c.s1L) (R := c.s1R) (by simp [ecSlots, s1])
    ⟨⟨hfe, ⟨hb.lam, hx2⟩, hy1⟩, hfd, trivial, hb.lam, hy1⟩
    ⟨⟨hfe, ⟨hb.lam, hx1⟩, hy2⟩, hfd, ⟨trivial, hx1, hx1⟩, trivial⟩ hb.q1
    (fun hf => ⟨(hlen hf).2.2.1, (hlen hf).2.2.2.1⟩)
  have h2 := ms (nm := "s2") (L := c.s2L) (R := c.s2R) (by simp [ecSlots, s2])
    ⟨⟨hfd, hfe⟩, hb.lam, hb.lam⟩ ⟨⟨hfd, hfe⟩, ⟨hx1, hx2⟩, hb.x3⟩ hb.q2
    (fun hf => ⟨(hlen hf).2.2.2.2.1, (hlen hf).2.2.2.2.2.1⟩)
  have h3 := ms (nm := "s3") (L := c.s3L) (R := c.s3R) (by simp [ecSlots, s3])
    ⟨⟨hfd, hfe⟩, hb.lam, hx1⟩ ⟨⟨hfd, hfe⟩, ⟨⟨hb.lam, hb.x3⟩, hy1⟩, hb.y3⟩ hb.q3
    (fun hf => ⟨(hlen hf).2.2.2.2.2.2.1, (hlen hf).2.2.2.2.2.2.2⟩)
  have h4 := c.ec_slot hwf hν hg hrg (S := c.lx) (by simp [ecSlots])
    ⟨⟨⟨hfc, hfd⟩, hx1⟩, trivial⟩ ⟨⟨⟨hfc, hfd⟩, hx2⟩, hb.kx, trivial⟩
  have h5 := c.ec_slot hwf hν hg hrg (S := c.ly) (by simp [ecSlots])
    ⟨⟨⟨hfc, hy1, hy2⟩, hfd, hy1⟩, trivial⟩ ⟨⟨hfd, hy2⟩, hb.ky, trivial⟩
  simp only [s0L, s0R, s1L, s1R, s2L, s2R, s3L, s3R, lx, ly, fDE, fCD, PX.ev, SX.ev, fl, small, lval_ladd,
    lval_lmul, lval_lscale, lval_num, offLP_val c hwf, pP_val c hwf, lval_one,
    lval_constN c ν (Nat.lt_trans hwf.ha hwf.hpL)] at h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, h3, by grind, by grind⟩

/-- `fa`: `P3 = P2` and `fb`: `P3 = P1`, limb by limb. -/
theorem ec_copy {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates) :
    (ν "fa" = 1 → ν "fb" = 0 → (limbCols "x3" c.L).map ν = (limbCols "x2" c.L).map ν ∧
      (limbCols "y3" c.L).map ν = (limbCols "y2" c.L).map ν) ∧
    (ν "fa" = 0 → ν "fb" = 1 → (limbCols "x3" c.L).map ν = (limbCols "x1" c.L).map ν ∧
      (limbCols "y3" c.L).map ν = (limbCols "y1" c.L).map ν) := by
  have hcp := (c.ec_gates_split hg).2.2.2.2.2.1
  have gx : ∀ i < c.L, (evalZ ν (.mul [.add [col "fa", col "fb"], lc "x3" i]) -
      evalZ ν (.add [.mul [col "fa", lc "x2" i], .mul [col "fb", lc "x1" i]])) % (p61 : Int) = 0 :=
    fun i hi => hcp _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)
  have gy : ∀ i < c.L, (evalZ ν (.mul [.add [col "fa", col "fb"], lc "y3" i]) -
      evalZ ν (.add [.mul [col "fa", lc "y2" i], .mul [col "fb", lc "y1" i]])) % (p61 : Int) = 0 :=
    fun i hi => hcp _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  simp only [evalZ, evalZAdd, evalZMul, col, lc, Int.mul_one, Int.add_zero] at gx gy
  constructor
  · intro ha hb
    rw [ha, hb] at gx gy
    simp only [Int.zero_add, Int.one_mul, Int.zero_mul, Int.add_zero] at gx gy
    exact ⟨limbs_eq fun i hi => eq_of_gate (gx i hi) (hν _) (hν _),
      limbs_eq fun i hi => eq_of_gate (gy i hi) (hν _) (hν _)⟩
  · intro ha hb
    rw [ha, hb] at gx gy
    simp only [Int.zero_add, Int.one_mul, Int.zero_mul, Int.add_zero] at gx gy
    exact ⟨limbs_eq fun i hi => eq_of_gate (gx i hi) (hν _) (hν _),
      limbs_eq fun i hi => eq_of_gate (gy i hi) (hν _) (hν _)⟩

/-- **An `ec` row adds its inputs.** -/
theorem ec_add (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates) (hrg : c.RangeOk ν)
    (hkd : ν "kd" = 0 ∨ ν "kd" = 1) (hka : ν "ka" = 0 ∨ ν "ka" = 1) (hkg : ν "kg" = 0 ∨ ν "kg" = 1)
    (hx1 : (c.num "x1").Ok ν) (hy1 : (c.num "y1").Ok ν) (hx2 : (c.num "x2").Ok ν) (hy2 : (c.num "y2").Ok ν)
    {A B : Point} (hA : Rep c.C (ν "inf1") (c.val ν "x1") (c.val ν "y1") A)
    (hB : Rep c.C (ν "inf2") (c.val ν "x2") (c.val ν "y2") B) :
    Rep c.C (ν "inf3") (c.val ν "x3") (c.val ν "y3") (c.C.pointAdd A B) := by
  have hb := c.ec_basics hwf hν hg hrg
  have bf : ∀ k ∈ ecFlagCols, ν k = 0 ∨ ν k = 1 := hb.flags
  have hfa := bf "fa" (by decide)
  have hfb := bf "fb" (by decide)
  have hfc := bf "fc" (by decide)
  have hfd := bf "fd" (by decide)
  have hfe := bf "fe" (by decide)
  have hf := c.ec_flags hwf hν hg hkd hka hkg
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := c.ec_slots hwf hν hg hrg hx1 hy1 hx2 hy2
  have hcp := c.ec_copy hν hg
  have hcx : (ν "fa" + ν "fb") * c.val ν "x3" = ν "fa" * c.val ν "x2" + ν "fb" * c.val ν "x1" ∧
      (ν "fa" + ν "fb") * c.val ν "y3" = ν "fa" * c.val ν "y2" + ν "fb" * c.val ν "y1" := by
    have hone := hf.one
    rcases hfa with ha | ha <;> rcases hfb with hb' | hb'
    · rw [ha, hb']; simp
    · obtain ⟨ex, ey⟩ := hcp.2 ha hb'
      simp only [val, ex, ey, ha, hb']; simp
    · obtain ⟨ex, ey⟩ := hcp.1 ha hb'
      simp only [val, ex, ey, ha, hb']; simp
    · omega
  have hinv0 := c.val_nonneg hb.inv
  have one := hf.one
  refine add_rep (lam := c.val ν "lam") c.C hwf.hp hA hB hfa hfb hfc hfd hfe hf.one hinv0 hf.a hf.b1 hf.b2 hf.c1 hf.c2
    hf.inf3 hcx.1 hcx.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; rw [h] at h4; exact Cg.of_slot (by simpa using h4)
  · intro h
    have : ν "fd" = 0 := by omega
    rw [h, this] at h5; exact Cg.of_slot (by simpa using h5)
  · intro h
    have : ν "fc" = 0 := by omega
    rw [h, this] at h5; exact Cg.of_slot (by simpa using h5)
  · intro h
    have : ν "fd" = 0 := by omega
    rw [h, this] at h0; simpa using h0
  · intro h
    have : ν "fe" = 0 := by omega
    rw [h, this] at h0; simpa using h0
  · intro h
    have : ν "fd" = 0 := by omega
    rw [h, this] at h1; simpa using h1
  · intro h
    have : ν "fe" = 0 := by omega
    rw [h, this] at h1; simpa using h1
  · intro h; rw [h] at h2; simpa using h2
  · intro h; rw [h] at h3; simpa using h3
/-! ## `ec`: the second input, and the accumulators -/

theorem limbs_eq_digits {ν : String → Int} {nm : String} {B L x : Nat}
    (h : ∀ i < L, ν (limbCol nm i) = ((digits B L x).getD i 0 : Nat)) :
    (limbCols nm L).map ν = (digits B L x).map Int.ofNat := by
  apply List.ext_getElem
  · simp [limbCols, digits_length]
  · intro i h1 h2
    simp only [limbCols, List.length_map, List.length_range] at h1
    simp only [limbCols, List.getElem_map, List.getElem_range]
    rw [h i h1]
    have hl : i < (digits B L x).length := by rw [digits_length]; exact h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    simp

theorem digits_zero_getD (B : Nat) : ∀ L i : Nat, ((digits B L 0)[i]?).getD 0 = 0
  | 0, i => by simp [digits]
  | L + 1, 0 => by simp [digits]
  | L + 1, i + 1 => by simpa [digits] using digits_zero_getD B L i

theorem digit_range (hwf : c.WF) (x i : Nat) :
    0 ≤ (((digits c.B c.L x).getD i 0 : Nat) : Int) ∧
      (((digits c.B c.L x).getD i 0 : Nat) : Int) < 2287828610704211969 := by
  have hB : c.B < p61 := hwf.hB
  have : (digits c.B c.L x).getD i 0 < c.B := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (digits c.B c.L x)[i]? with
    | none => simp; exact hwf.hB0
    | some d => simp; exact digits_lt _ hwf.hB0 _ _ d (List.mem_of_getElem? h)
  have hp : p61 = 2287828610704211969 := rfl
  omega

theorem val_digits (hwf : c.WF) {ν : String → Int} {nm : String} {x : Nat} (hx : x < c.cfg.B ^ c.L)
    (h : (limbCols nm c.L).map ν = (digits c.B c.L x).map Int.ofNat) : c.val ν nm = x := by
  unfold val; rw [h, lval_cast]; exact congrArg _ (lvalN_digits _ _ _ hx)

theorem num_ok_digits {ν : String → Int} {nm : String} {x : Nat}
    (h : (limbCols nm c.L).map ν = (digits c.B c.L x).map Int.ofNat) : (c.num nm).Ok ν := by
  intro k hk
  have hm : ν k ∈ (digits c.B c.L x).map Int.ofNat := h ▸ List.mem_map_of_mem hk
  have := digits_bd (B := c.B) (Nat.two_pow_pos _) c.L x (ν k) hm
  exact this

theorem num_ok_congr {ν : String → Int} {a b : String} (h : (limbCols a c.L).map ν = (limbCols b c.L).map ν)
    (hb : (c.num b).Ok ν) : (c.num a).Ok ν := by
  intro k hk
  have hm : ν k ∈ (limbCols b c.L).map ν := h ▸ List.mem_map_of_mem hk
  obtain ⟨k', hk', e⟩ := List.mem_map.mp hm
  rw [← e]; exact hb k' hk'

/-- The `p2` gates, limb by limb. -/
theorem ec_p2_gates {ν : String → Int} (hg : GatesZ ν c.ecGates) :
    (∀ i < c.L, (ν (limbCol "x2" i) - (ν "kd" * ν (limbCol "x1" i) + ν "ka" * (ν "sg" *
      (((digits c.B c.L c.C.gx).getD i 0 : Nat) : Int) + ν "sq" * ν (limbCol "qx" i) +
      ν "sgq" * ν (limbCol "gqx" i)) + ν "kg" * ν (limbCol "qx" i))) % (p61 : Int) = 0) ∧
    (∀ i < c.L, (ν (limbCol "y2" i) - (ν "kd" * ν (limbCol "y1" i) + ν "ka" * (ν "sg" *
      (((digits c.B c.L c.C.gy).getD i 0 : Nat) : Int) + ν "sq" * ν (limbCol "qy" i) +
      ν "sgq" * ν (limbCol "gqy" i)) + ν "kg" * ν (limbCol "qy" i))) % (p61 : Int) = 0) := by
  have hp2 := (c.ec_gates_split hg).2.2.2.2.1
  constructor
  · intro i hi
    have := hp2 _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)
    simp only [eqG, p2Expr, evalZ, evalZAdd, evalZMul, col, lc, Int.mul_one, Int.add_zero] at this
    grind
  · intro i hi
    have := hp2 _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simp only [eqG, p2Expr, evalZ, evalZAdd, evalZMul, col, lc, Int.mul_one, Int.add_zero] at this
    grind

/-- A doubling row (`kd = 1`) has `P2 = P1`. -/
theorem ec_p2_dbl {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates) (hf : EcFlags ν)
    (hkd : ν "kd" = 1) (hka : ν "ka" = 0) (hkg : ν "kg" = 0) :
    ν "inf2" = ν "inf1" ∧ (limbCols "x2" c.L).map ν = (limbCols "x1" c.L).map ν ∧
      (limbCols "y2" c.L).map ν = (limbCols "y1" c.L).map ν := by
  obtain ⟨gx, gy⟩ := c.ec_p2_gates hg
  have hi := hf.p2inf
  simp only [hkd, hka, hkg, Int.one_mul, Int.zero_mul, Int.add_zero] at hi gx gy
  exact ⟨hi, limbs_eq fun i h => eq_of_gate (gx i h) (hν _) (hν _),
    limbs_eq fun i h => eq_of_gate (gy i h) (hν _) (hν _)⟩

/-- The base point as a specification point. -/
def gPt : Point := some (c.C.gx, c.C.gy)

/-- An addition row (`ka = 1`) has for `P2` the table entry its selector bits choose. -/
theorem ec_p2_add (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates)
    (hf : EcFlags ν) (hkd : ν "kd" = 0) (hka : ν "ka" = 1) (hkg : ν "kg" = 0) {Q GQ : Point}
    (hQ : Rep c.C 0 (c.val ν "qx") (c.val ν "qy") Q) (hqx : (c.num "qx").Ok ν) (hqy : (c.num "qy").Ok ν)
    (hGQ : Rep c.C (ν "gqinf") (c.val ν "gqx") (c.val ν "gqy") GQ) (hgx : (c.num "gqx").Ok ν)
    (hgy : (c.num "gqy").Ok ν) :
    (ν "sg" + ν "sgq" = 0 ∨ ν "sg" + ν "sgq" = 1) ∧ (ν "sq" + ν "sgq" = 0 ∨ ν "sq" + ν "sgq" = 1) ∧
    (c.num "x2").Ok ν ∧ (c.num "y2").Ok ν ∧
    Rep c.C (ν "inf2") (c.val ν "x2") (c.val ν "y2")
      (Curve.shamirSel c.gPt Q GQ (decide (ν "sg" + ν "sgq" = 1)) (decide (ν "sq" + ν "sgq" = 1))) := by
  have hb := c.ec_flagbits hν hg
  have bf : ∀ k ∈ ecFlagCols, 0 ≤ ν k ∧ ν k ≤ 1 := fun k hk => by
    rcases hb k hk with h | h <;> omega
  have := bf "so" (by decide); have := bf "sg" (by decide); have := bf "sq" (by decide)
  have := bf "sgq" (by decide)
  have hone := hf.sone hka
  obtain ⟨gx, gy⟩ := c.ec_p2_gates hg
  have hi := hf.p2inf
  simp only [hkd, hka, hkg, Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_zero] at hi gx gy
  have hcase : (ν "so" = 1 ∧ ν "sg" = 0 ∧ ν "sq" = 0 ∧ ν "sgq" = 0) ∨
      (ν "so" = 0 ∧ ν "sg" = 1 ∧ ν "sq" = 0 ∧ ν "sgq" = 0) ∨
      (ν "so" = 0 ∧ ν "sg" = 0 ∧ ν "sq" = 1 ∧ ν "sgq" = 0) ∨
      (ν "so" = 0 ∧ ν "sg" = 0 ∧ ν "sq" = 0 ∧ ν "sgq" = 1) := by omega
  rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [h1, h2, h3, h4, Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_zero, Int.mul_one,
      Int.mul_zero] at hi gx gy ⊢
  · have ex : (limbCols "x2" c.L).map ν = (digits c.B c.L 0).map Int.ofNat :=
      limbs_eq_digits fun i h => by
        have := eq_of_gate (gx i h) (hν _) (by decide)
        rw [this, List.getD_eq_getElem?_getD, digits_zero_getD]; rfl
    have ey : (limbCols "y2" c.L).map ν = (digits c.B c.L 0).map Int.ofNat :=
      limbs_eq_digits fun i h => by
        have := eq_of_gate (gy i h) (hν _) (by decide)
        rw [this, List.getD_eq_getElem?_getD, digits_zero_getD]; rfl
    exact ⟨by simp, by simp, c.num_ok_digits ex, c.num_ok_digits ey, .inl ⟨hi, rfl⟩⟩
  · have ex := limbs_eq_digits fun i h => eq_of_gate (gx i h) (hν _) (c.digit_range hwf _ i)
    have ey := limbs_eq_digits fun i h => eq_of_gate (gy i h) (hν _) (c.digit_range hwf _ i)
    refine ⟨by simp, by simp, c.num_ok_digits ex, c.num_ok_digits ey, .inr ⟨hi, c.C.gx, c.C.gy, rfl,
      hwf.hgx, hwf.hgy, ?_, ?_⟩⟩
    · rw [c.val_digits hwf (Nat.lt_trans hwf.hgx hwf.hpL) ex]; exact Cg.refl _
    · rw [c.val_digits hwf (Nat.lt_trans hwf.hgy hwf.hpL) ey]; exact Cg.refl _
  · have ex := limbs_eq fun i h => eq_of_gate (gx i h) (hν _) (hν _)
    have ey := limbs_eq fun i h => eq_of_gate (gy i h) (hν _) (hν _)
    refine ⟨by simp, by simp, c.num_ok_congr ex hqx, c.num_ok_congr ey hqy, ?_⟩
    have e1 : c.val ν "x2" = c.val ν "qx" := by unfold val; rw [ex]
    have e2 : c.val ν "y2" = c.val ν "qy" := by unfold val; rw [ey]
    rw [hi, e1, e2]; exact hQ
  · have ex := limbs_eq fun i h => eq_of_gate (gx i h) (hν _) (hν _)
    have ey := limbs_eq fun i h => eq_of_gate (gy i h) (hν _) (hν _)
    refine ⟨by simp, by simp, c.num_ok_congr ex hgx, c.num_ok_congr ey hgy, ?_⟩
    have e1 : c.val ν "x2" = c.val ν "gqx" := by unfold val; rw [ex]
    have e2 : c.val ν "y2" = c.val ν "gqy" := by unfold val; rw [ey]
    rw [hi, e1, e2]; exact hGQ

/-- Row `0` (`kg = 1`): `P1 = G` and `P2 = Q`. -/
theorem ec_row0 (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.ecGates)
    (hf : EcFlags ν) (hkd : ν "kd" = 0) (hka : ν "ka" = 0) (hkg : ν "kg" = 1) :
    ν "inf1" = 0 ∧ (limbCols "x1" c.L).map ν = (digits c.B c.L c.C.gx).map Int.ofNat ∧
      (limbCols "y1" c.L).map ν = (digits c.B c.L c.C.gy).map Int.ofNat ∧
    ν "inf2" = 0 ∧ (limbCols "x2" c.L).map ν = (limbCols "qx" c.L).map ν ∧
      (limbCols "y2" c.L).map ν = (limbCols "qy" c.L).map ν := by
  have hg1 := (c.ec_gates_split hg).2.2.2.1
  have g1x : ∀ i < c.L, ν (limbCol "x1" i) = (((digits c.B c.L c.C.gx).getD i 0 : Nat) : Int) := by
    intro i hi
    have := hg1 _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)
    simp only [evalZ, evalZMul, col, lc, Int.mul_one, hkg, Int.one_mul] at this
    exact eq_of_gate this (hν _) (c.digit_range hwf _ i)
  have g1y : ∀ i < c.L, ν (limbCol "y1" i) = (((digits c.B c.L c.C.gy).getD i 0 : Nat) : Int) := by
    intro i hi
    have := hg1 _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simp only [evalZ, evalZMul, col, lc, Int.mul_one, hkg, Int.one_mul] at this
    exact eq_of_gate this (hν _) (c.digit_range hwf _ i)
  obtain ⟨gx, gy⟩ := c.ec_p2_gates hg
  have hi := hf.p2inf
  have h1 := hf.g1inf hkg
  simp only [hkd, hka, hkg, Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_zero] at hi gx gy
  exact ⟨h1, limbs_eq_digits g1x, limbs_eq_digits g1y, hi,
    limbs_eq fun i h => eq_of_gate (gx i h) (hν _) (hν _), limbs_eq fun i h => eq_of_gate (gy i h) (hν _) (hν _)⟩

/-- The scalar accumulators: `uan_j ≡ ua_j + (sg + sgq) wa_j`, `ubn_j ≡ ub_j + (sq + sgq) wa_j`. -/
theorem ec_acc {ν : String → Int} (hg : GatesZ ν c.ecGates) (j : Nat) (hj : j < c.UL) :
    Cg p61 (ν s!"uan{j}") (ν s!"ua{j}" + (ν "sg" + ν "sgq") * ν s!"wa{j}") ∧
    Cg p61 (ν s!"ubn{j}") (ν s!"ub{j}" + (ν "sq" + ν "sgq") * ν s!"wa{j}") := by
  have hacc := (c.ec_gates_split hg).2.2.2.2.2.2.1
  have ga := hacc _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩)
  have gb := hacc _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  simp only [eqG, evalZ, evalZAdd, evalZMul, col, Int.mul_one, Int.add_zero] at ga gb
  exact ⟨Int.dvd_iff_emod_eq_zero.mpr ga, Int.dvd_iff_emod_eq_zero.mpr gb⟩

/-! ## `fin` and `key` -/

theorem lval_inj {B : Int} (hB : 0 < B) : ∀ xs ys : List Int, xs.length = ys.length →
    (∀ x ∈ xs, 0 ≤ x ∧ x < B) → (∀ y ∈ ys, 0 ≤ y ∧ y < B) → lval B xs = lval B ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: xs, y :: ys, hl, hx, hy, h => by
    simp only [lval] at h
    have hx0 := hx x List.mem_cons_self
    have hy0 := hy y List.mem_cons_self
    have e1 : (x + B * lval B xs) % B = x := by
      rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hx0.1 hx0.2
    have e2 : (y + B * lval B ys) % B = y := by
      rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hy0.1 hy0.2
    have hxy : x = y := by rw [← e1, ← e2, h]
    subst hxy
    have : B * lval B xs = B * lval B ys := by omega
    have := Int.eq_of_mul_eq_mul_left (by omega) this
    rw [lval_inj hB xs ys (by simpa using hl) (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) this]

theorem lval_zeros (B : Int) : ∀ xs : List Int, (∀ x ∈ xs, x = 0) → lval B xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [lval, h x List.mem_cons_self, lval_zeros B xs (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp

theorem B_cast : (c.cfg.B : Int) = (2 : Int) ^ c.cfg.W := by
  unfold LimbCfg.B; rw [Int.natCast_pow]; rfl

theorem finSlots_cdig : ∀ S ∈ c.finSlots, S.cdig = 1 := by
  simp [finSlots, n1, n2, n3, ltSlot, fx]

theorem keySlots_cdig : ∀ S ∈ c.keySlots, S.cdig = 1 := by
  simp [keySlots, ltSlot, c1, c2]

/-- The integer content of row `0` of `fin`. -/
structure FinFacts (ν : String → Int) : Prop where
  n1 : c.val ν "s" * c.val ν "w" = 1 + c.valQ ν "qa" * c.C.n
  n2 : c.val ν "e" * c.val ν "w" = c.val ν "u1" + c.valQ ν "qb" * c.C.n
  n3 : c.val ν "xc" * c.val ν "w" = c.val ν "u2" + c.valQ ν "qc" * c.C.n
  r1 : c.val ν "u1" + c.val ν "zu1" + 1 = c.C.n
  r2 : c.val ν "u2" + c.val ν "zu2" + 1 = c.C.n
  fx : c.val ν "xr" = c.val ν "xc" + ν (limbCol "kf" 0) * c.C.p
  s0 : 0 ≤ c.val ν "s"
  w0 : 0 ≤ c.val ν "w"
  u10 : 0 ≤ c.val ν "u1"
  u20 : 0 ≤ c.val ν "u2"
  zu10 : 0 ≤ c.val ν "zu1"
  zu20 : 0 ≤ c.val ν "zu2"
  qa0 : 0 ≤ c.valQ ν "qa"
  kf0 : 0 ≤ ν (limbCol "kf" 0)
  bits1 : ∀ k ∈ bitCols "u1" c.nbits, ν k = 0 ∨ ν k = 1
  bits2 : ∀ k ∈ bitCols "u2" c.nbits, ν k = 0 ∨ ν k = 1
  pack1 : c.val ν "u1" = lval 2 ((bitCols "u1" c.nbits).map ν)
  pack2 : c.val ν "u2" = lval 2 ((bitCols "u2" c.nbits).map ν)

theorem fin_row (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.finGates)
    (he : (c.num "e").Ok ν) (hxr : (c.num "xr").Ok ν) (hxc : (c.num "xc").Ok ν) : c.FinFacts ν := by
  unfold finGates at hg
  have hbool := hg.left.left
  have hnum := hg.left.right
  have hslots := hg.right
  have hbits := bool_sound hν hbool
  have nb : ∀ {nm : String} {l n : Nat}, (nm, l, n) ∈ c.finNums →
      (∀ k ∈ bitCols nm n, ν k = 0 ∨ ν k = 1) ∧ (∀ k ∈ limbCols nm l, 0 ≤ ν k ∧ ν k < 2 ^ c.cfg.W) ∧
      (n ≤ c.cfg.W * l → lval ((2 : Int) ^ c.cfg.W) ((limbCols nm l).map ν) = lval 2 ((bitCols nm n).map ν)) :=
    fun {nm l n} hmem =>
      have hb : ∀ k ∈ bitCols nm n, ν k = 0 ∨ ν k = 1 := fun k hk =>
        hbits k (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(nm, l, n), hmem, hk⟩))
      ⟨hb, c.num_of_bits hwf hν hmem hb hnum⟩
  have m : ∀ nm, (nm, c.L, c.nbits) ∈ c.finNums → (c.num nm).Ok ν := fun nm hm =>
    c.num_ok_of_lt (nb hm).2.1
  have mq : ∀ nm, (nm, c.Lq, c.qbits) ∈ c.finNums → (c.numQ nm).Ok ν := fun nm hm =>
    c.num_ok_of_lt (nb hm).2.1
  have hs := m "s" (by simp [finNums])
  have hw := m "w" (by simp [finNums])
  have hu1 := m "u1" (by simp [finNums])
  have hu2 := m "u2" (by simp [finNums])
  have hz1 := m "zu1" (by simp [finNums])
  have hz2 := m "zu2" (by simp [finNums])
  have hqa := mq "qa" (by simp [finNums])
  have hqb := mq "qb" (by simp [finNums])
  have hqc := mq "qc" (by simp [finNums])
  have hkf : (c.small "kf").Ok ν := by
    have hmem : ("kf", 1, c.kBits) ∈ c.finNums := by simp [finNums]
    have h := (nb hmem).2.2 (by have := hwf.hkBits; simp; omega)
    have hl := lval_bits_lt (bitCols "kf" c.kBits) (nb hmem).1
    simp only [limbCols, List.range_one, List.map_cons, List.map_nil, lval, Int.mul_zero,
      Int.add_zero, bitCols, List.length_map, List.length_range, List.map_map] at h hl
    have h1 : 1 ≤ 2 ^ c.kBits := Nat.one_le_two_pow
    refine ⟨?_, ?_⟩
    · show 0 ≤ ν (limbCol "kf" 0)
      rw [h]; exact hl.1
    · show ν (limbCol "kf" 0) ≤ ((2 ^ c.kBits - 1 : Nat) : Int)
      have hp : (2 : Int) ^ c.kBits = ((2 ^ c.kBits : Nat) : Int) := by norm_cast
      rw [h]; omega
  have sl : ∀ S ∈ c.finSlots, S.lhs.Ok ν → S.rhs.Ok ν → lval c.cfg.B (S.lhs.ev ν) = lval c.cfg.B (S.rhs.ev ν) :=
    fun S hS hl hr => slot_sound c.cfg S finT ν (hwf.hfitF S hS) hl hr
      (fun k hk => by
        rw [c.finSlots_cdig S hS]
        exact bit_digit (hbits k (List.mem_append_right _ (List.mem_flatMap.mpr ⟨S, hS, hk⟩))))
      (gatesZ_of_mem hslots (c.slotGates_sub hS))
  have h1 := sl c.n1 (by simp [finSlots]) ⟨hs, hw⟩ ⟨trivial, hqa, trivial⟩
  have h2 := sl c.n2 (by simp [finSlots]) ⟨he, hw⟩ ⟨hu1, hqb, trivial⟩
  have h3 := sl c.n3 (by simp [finSlots]) ⟨hxc, hw⟩ ⟨hu2, hqc, trivial⟩
  have h4 := sl (c.ltSlot "ru1" "u1" "zu1" c.pN) (by simp [finSlots]) ⟨⟨hu1, hz1⟩, trivial⟩ trivial
  have h5 := sl (c.ltSlot "ru2" "u2" "zu2" c.pN) (by simp [finSlots]) ⟨⟨hu2, hz2⟩, trivial⟩ trivial
  have h6 := sl c.fx (by simp [finSlots]) hxr ⟨hxc, hkf, trivial⟩
  simp only [n1, n2, n3, ltSlot, fx, PX.ev, SX.ev, small, lval_ladd, lval_lmul, lval_lscale,
    lval_num, lval_numQ, pP_val c hwf, pN_val c hwf, lval_one] at h1 h2 h3 h4 h5 h6
  have pk : ∀ nm, (nm, c.L, c.nbits) ∈ c.finNums → c.val ν nm = lval 2 ((bitCols nm c.nbits).map ν) :=
    fun nm hm => by
      unfold val; rw [B_cast]; exact (nb hm).2.2 (by unfold nbits; omega)
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, c.val_nonneg hs, c.val_nonneg hw,
    c.val_nonneg hu1, c.val_nonneg hu2, c.val_nonneg hz1, c.val_nonneg hz2, c.valQ_nonneg hqa, hkf.1,
    (nb (show ("u1", c.L, c.nbits) ∈ c.finNums by simp [finNums])).1,
    (nb (show ("u2", c.L, c.nbits) ∈ c.finNums by simp [finNums])).1,
    pk "u1" (by simp [finNums]), pk "u2" (by simp [finNums])⟩

/-- The integer content of row `0` of `key`. -/
structure KeyFacts (ν : String → Int) : Prop where
  rxc : c.val ν "xc" + c.val ν "zxc" + 1 = c.C.p
  rqx : c.val ν "qx" + c.val ν "zqx" + 1 = c.C.p
  rqy : c.val ν "qy" + c.val ν "zqy" + 1 = c.C.p
  c1 : c.val ν "qx" * c.val ν "qx" = c.val ν "t" + c.valQ ν "qd" * c.C.p
  c2 : c.val ν "qy" * c.val ν "qy" + c.offQ * c.C.p =
    c.val ν "t" * c.val ν "qx" + c.C.a * c.val ν "qx" + c.C.b + c.valQ ν "qe" * c.C.p
  ne0 : c.val ν "xc" ≠ 0
  nen : c.val ν "xc" ≠ c.C.n
  xc : (c.num "xc").Ok ν
  xc0 : 0 ≤ c.val ν "xc"
  zxc0 : 0 ≤ c.val ν "zxc"
  zqx0 : 0 ≤ c.val ν "zqx"
  zqy0 : 0 ≤ c.val ν "zqy"
  t0 : 0 ≤ c.val ν "t"

theorem key_ne (hwf : c.WF) {ν : String → Int} (hν : InRange ν) {nm wit : String} {m : Nat}
    (hm : m < c.cfg.B ^ c.L) (hlive : ν "live" = 1) (hxc : (c.num "xc").Ok ν)
    (hg : evalZ ν (c.neGate nm wit m).expr % (p61 : Int) = 0) : c.val ν "xc" ≠ m := by
  intro he
  have hl : (limbCols "xc" c.L).map ν = (digits c.B c.L m).map Int.ofNat := by
    have hB : (0 : Int) < c.cfg.B := by have := hwf.hB0; omega
    refine lval_inj hB _ _ (by simp [limbCols, digits_length]) (fun x hx => ?_) (fun y hy => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have := hxc k hk
      have h1 : 1 ≤ c.cfg.B := hwf.hB0
      exact ⟨this.1, by unfold B at this; omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      have : k < c.cfg.B := digits_lt _ hwf.hB0 _ _ k hk
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr this⟩
    · unfold val at he; rw [he, lval_cast]; exact congrArg _ (lvalN_digits c.cfg.B c.L m hm).symm
  have hz : ∀ i < c.L, ν (limbCol "xc" i) = (((digits c.B c.L m).getD i 0 : Nat) : Int) := by
    intro i hi
    have h1 := congrArg (fun l => l[i]?) hl
    simp only [limbCols, List.getElem?_map, List.getElem?_range hi] at h1
    have hl' : i < (digits c.B c.L m).length := by rw [digits_length]; exact hi
    rw [List.getElem?_eq_getElem hl'] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; rfl
  have hS : evalZ ν (elval 1 ((List.range c.L).map fun i =>
      .mul [.sub (lc "xc" i) (.const ((digits c.B c.L m).getD i 0)), lc wit i])) = 0 := by
    rw [evalZ_elval]
    apply lval_zeros
    intro x hx
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he'
    simp only [evalZ, evalZMul, lc, hz i (List.mem_range.mp hi), Int.sub_self, Int.zero_mul]
  simp only [neGate, evalZ, evalZMul, col, hlive, hS] at hg
  rw [p61_cast] at hg
  omega

theorem key_row (hwf : c.WF) {ν : String → Int} (hν : InRange ν) (hg : GatesZ ν c.keyGates)
    (hlive : ν "live" = 1) (hqx : (c.num "qx").Ok ν) (hqy : (c.num "qy").Ok ν) : c.KeyFacts ν := by
  unfold keyGates at hg
  have hbool := hg.left.left.left
  have hnum := hg.left.left.right
  have hne := hg.left.right
  have hslots := hg.right
  have hbits := bool_sound hν hbool
  have nb : ∀ {nm : String} {l n : Nat}, (nm, l, n) ∈ c.keyNums →
      (∀ k ∈ limbCols nm l, 0 ≤ ν k ∧ ν k < 2 ^ c.cfg.W) :=
    fun {nm l n} hmem =>
      (c.num_of_bits hwf hν hmem (fun k hk =>
        hbits k (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(nm, l, n), hmem, hk⟩))) hnum).1
  have m : ∀ nm, (nm, c.L, c.nbits) ∈ c.keyNums → (c.num nm).Ok ν := fun nm hm => c.num_ok_of_lt (nb hm)
  have mq : ∀ nm, (nm, c.Lq, c.qbits) ∈ c.keyNums → (c.numQ nm).Ok ν := fun nm hm => c.num_ok_of_lt (nb hm)
  have hxc := m "xc" (by simp [keyNums])
  have hzxc := m "zxc" (by simp [keyNums])
  have ht := m "t" (by simp [keyNums])
  have hzqx := m "zqx" (by simp [keyNums])
  have hzqy := m "zqy" (by simp [keyNums])
  have hqd := mq "qd" (by simp [keyNums])
  have hqe := mq "qe" (by simp [keyNums])
  have sl : ∀ S ∈ c.keySlots, S.lhs.Ok ν → S.rhs.Ok ν → lval c.cfg.B (S.lhs.ev ν) = lval c.cfg.B (S.rhs.ev ν) :=
    fun S hS hl hr => slot_sound c.cfg S keyT ν (hwf.hfitK S hS) hl hr
      (fun k hk => by
        rw [c.keySlots_cdig S hS]
        exact bit_digit (hbits k (List.mem_append_right _ (List.mem_flatMap.mpr ⟨S, hS, hk⟩))))
      (gatesZ_of_mem hslots (c.slotGates_sub hS))
  have h1 := sl (c.ltSlot "rxc" "xc" "zxc" c.pP) (by simp [keySlots]) ⟨⟨hxc, hzxc⟩, trivial⟩ trivial
  have h2 := sl (c.ltSlot "rqx" "qx" "zqx" c.pP) (by simp [keySlots]) ⟨⟨hqx, hzqx⟩, trivial⟩ trivial
  have h3 := sl (c.ltSlot "rqy" "qy" "zqy" c.pP) (by simp [keySlots]) ⟨⟨hqy, hzqy⟩, trivial⟩ trivial
  have h4 := sl c.c1 (by simp [keySlots]) ⟨hqx, hqx⟩ ⟨ht, hqd, trivial⟩
  have h5 := sl c.c2 (by simp [keySlots]) ⟨⟨hqy, hqy⟩, trivial⟩ ⟨⟨⟨⟨ht, hqx⟩, trivial, hqx⟩, trivial⟩, hqe, trivial⟩
  simp only [c1, c2, ltSlot, PX.ev, lval_ladd, lval_lmul, lval_num, lval_numQ, pP_val c hwf, lval_one,
    offP_val c hwf, lval_constN c ν (Nat.lt_trans hwf.ha hwf.hpL),
    lval_constN c ν (Nat.lt_trans hwf.hb hwf.hpL)] at h1 h2 h3 h4 h5
  have g0 := hne _ (List.mem_cons_self)
  have gn := hne _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨by grind, by grind, by grind, by grind, by grind,
    by exact_mod_cast c.key_ne hwf hν (Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.hpL) hlive hxc g0,
    c.key_ne hwf hν hwf.hnL hlive hxc gn, hxc, c.val_nonneg hxc, c.val_nonneg hzxc, c.val_nonneg hzqx,
    c.val_nonneg hzqy, c.val_nonneg ht⟩

end ECfg

end Dsig.Emit.P256

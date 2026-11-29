import Dsig.Ir.LogUpBridge

/-!
# `Dsig.Ir.IntReflect`: descriptor expressions over the integers

`evalZ env e` evaluates an `EmitExpr` over `Int`. `evalEmitExpr_ofInt` says the field evaluation
is its residue, so a gate that holds on a row gives a congruence modulo `p61` between integers
(`polyGate_rowZ`), and a tuple of a bus or pull is the list of residues of its integer
evaluations (`evalEmitTuple_ofInt`). With range facts on the columns the congruence becomes an
equation over `ℤ` (`eq_of_emod_eq`), which is how a soundness proof leaves the field.

`rowZ` is the canonical integer environment of a row: each column's canonical representative.
`bit_of_bool` turns a satisfied booleanity gate into `0 ∨ 1`.
-/

namespace Dsig.Ir.IntReflect

open Dsig.Piop Dsig.Ir

set_option autoImplicit false

theorem p61_cast : ((p61 : Nat) : Int) = 2287828610704211969 := rfl

/-- The residue of an integer modulo `p61`. -/
def ofInt (z : Int) : Fp61 := Fp61.ofNat (z % (p61 : Int)).toNat

theorem ofInt_val (z : Int) : (((ofInt z).val : Nat) : Int) = z % (p61 : Int) := by
  have h0 : 0 ≤ z % (p61 : Int) := Int.emod_nonneg z (by rw [p61_cast]; decide)
  have h1 : z % (p61 : Int) < (p61 : Int) := Int.emod_lt_of_pos z (by rw [p61_cast]; decide)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have hk' : k < p61 := by rw [hk] at h1; exact Int.ofNat_lt.mp h1
  simp only [ofInt, Fp61.ofNat, hk, Int.toNat_natCast, Nat.mod_eq_of_lt hk']

theorem eq_ofInt_iff (x : Fp61) (z : Int) : x = ofInt z ↔ ((x.val : Nat) : Int) = z % (p61 : Int) := by
  constructor
  · intro h; rw [h]; exact ofInt_val z
  · intro h
    apply Fp61.ext
    have := ofInt_val z
    rw [← h] at this
    exact (Int.ofNat_inj.mp this).symm

theorem ofInt_eq_iff (a b : Int) : ofInt a = ofInt b ↔ a % (p61 : Int) = b % (p61 : Int) := by
  rw [eq_ofInt_iff, ofInt_val]

/-- Every field element is the residue of its canonical representative. -/
theorem ofInt_val_self (x : Fp61) : x = ofInt ((x.val : Nat) : Int) := by
  rw [eq_ofInt_iff]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr x.isLt)).symm

theorem ofNat_eq_ofInt (n : Nat) : Fp61.ofNat n = ofInt (n : Int) := by
  rw [eq_ofInt_iff]
  simp only [Fp61.ofNat]
  exact Int.natCast_emod n p61

theorem zero_eq_ofInt : (CommRingOps.zero : Fp61) = ofInt 0 := by
  rw [eq_ofInt_iff]; rfl

theorem one_eq_ofInt : (CommRingOps.one : Fp61) = ofInt 1 := by
  rw [eq_ofInt_iff]; rfl

theorem add_ofInt (a b : Int) : CommRingOps.add (ofInt a) (ofInt b) = ofInt (a + b) := by
  rw [eq_ofInt_iff]
  show (((Fp61.add (ofInt a) (ofInt b)).val : Nat) : Int) = _
  rw [Fp61.add_val, Int.natCast_emod, Int.natCast_add, ofInt_val, ofInt_val]
  exact (Int.add_emod a b _).symm

theorem mul_ofInt (a b : Int) : CommRingOps.mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  rw [eq_ofInt_iff]
  show (((Fp61.mul (ofInt a) (ofInt b)).val : Nat) : Int) = _
  rw [Fp61.mul_val, Int.natCast_emod, Int.natCast_mul, ofInt_val, ofInt_val]
  exact (Int.mul_emod a b _).symm

theorem sub_ofInt (a b : Int) : CommRingOps.sub (ofInt a) (ofInt b) = ofInt (a - b) := by
  rw [eq_ofInt_iff]
  show (((Fp61.sub (ofInt a) (ofInt b)).val : Nat) : Int) = _
  have hb : (ofInt b).val ≤ (ofInt a).val + p61 := Nat.le_trans (Nat.le_of_lt (ofInt b).isLt) (Nat.le_add_left _ _)
  rw [Fp61.sub_val, Int.natCast_emod, Int.ofNat_sub hb, Int.natCast_add, ofInt_val, ofInt_val]
  have e : a % (p61 : Int) + (p61 : Int) - b % (p61 : Int) =
      (a % (p61 : Int) - b % (p61 : Int)) + (p61 : Int) := by omega
  rw [e, Int.add_emod_right]
  exact (Int.sub_emod a b _).symm

theorem neg_ofInt (a : Int) : CommRingOps.neg (ofInt a) = ofInt (-a) := by
  have h : CommRingOps.neg (ofInt a) = CommRingOps.sub (CommRingOps.zero : Fp61) (ofInt a) := rfl
  rw [h, zero_eq_ofInt, sub_ofInt, Int.zero_sub]

theorem ringPow_ofInt (a : Int) : ∀ k : Nat, ringPow (ofInt a) k = ofInt (a ^ k)
  | 0 => by rw [ringPow, one_eq_ofInt, Int.pow_zero]
  | k + 1 => by rw [ringPow, ringPow_ofInt a k, mul_ofInt, Int.pow_succ, Int.mul_comm]

/-! ## Integer evaluation -/

mutual
def evalZ (env : String → Int) : EmitExpr → Int
  | .col n => env n
  | .const v => (v : Int)
  | .add xs => evalZAdd env xs
  | .mul xs => evalZMul env xs
  | .sub a b => evalZ env a - evalZ env b
  | .neg a => -evalZ env a
  | .pow a k => evalZ env a ^ k

def evalZAdd (env : String → Int) : List EmitExpr → Int
  | [] => 0
  | e :: es => evalZ env e + evalZAdd env es

def evalZMul (env : String → Int) : List EmitExpr → Int
  | [] => 1
  | e :: es => evalZ env e * evalZMul env es
end

mutual
theorem evalEmitExpr_ofInt (envF : String → Fp61) (envZ : String → Int)
    (h : ∀ c, envF c = ofInt (envZ c)) : ∀ e : EmitExpr, evalEmitExpr envF e = ofInt (evalZ envZ e)
  | .col n => by rw [evalEmitExpr, evalZ]; exact h n
  | .const v => by rw [evalEmitExpr, evalZ]; exact ofNat_eq_ofInt v
  | .add xs => by rw [evalEmitExpr, evalZ]; exact evalEmitAdd_ofInt envF envZ h xs
  | .mul xs => by rw [evalEmitExpr, evalZ]; exact evalEmitMul_ofInt envF envZ h xs
  | .sub a b => by
    rw [evalEmitExpr, evalZ, evalEmitExpr_ofInt envF envZ h a, evalEmitExpr_ofInt envF envZ h b,
      sub_ofInt]
  | .neg a => by rw [evalEmitExpr, evalZ, evalEmitExpr_ofInt envF envZ h a, neg_ofInt]
  | .pow a k => by rw [evalEmitExpr, evalZ, evalEmitExpr_ofInt envF envZ h a, ringPow_ofInt]

theorem evalEmitAdd_ofInt (envF : String → Fp61) (envZ : String → Int)
    (h : ∀ c, envF c = ofInt (envZ c)) :
    ∀ xs : List EmitExpr, evalEmitAdd envF xs = ofInt (evalZAdd envZ xs)
  | [] => by rw [evalEmitAdd, evalZAdd]; exact zero_eq_ofInt
  | e :: es => by
    rw [evalEmitAdd, evalZAdd, evalEmitExpr_ofInt envF envZ h e, evalEmitAdd_ofInt envF envZ h es,
      add_ofInt]

theorem evalEmitMul_ofInt (envF : String → Fp61) (envZ : String → Int)
    (h : ∀ c, envF c = ofInt (envZ c)) :
    ∀ xs : List EmitExpr, evalEmitMul envF xs = ofInt (evalZMul envZ xs)
  | [] => by rw [evalEmitMul, evalZMul]; exact one_eq_ofInt
  | e :: es => by
    rw [evalEmitMul, evalZMul, evalEmitExpr_ofInt envF envZ h e, evalEmitMul_ofInt envF envZ h es,
      mul_ofInt]
end

theorem evalEmitTuple_ofInt (envF : String → Fp61) (envZ : String → Int)
    (h : ∀ c, envF c = ofInt (envZ c)) (tup : List EmitExpr) :
    evalEmitTuple envF tup = tup.map fun e => ofInt (evalZ envZ e) := by
  simp only [evalEmitTuple]
  exact List.map_congr_left fun e _ => evalEmitExpr_ofInt envF envZ h e

/-! ## Rows -/

/-- The integer environment of row `r` of table `t`: canonical representatives. -/
def rowZ {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d) (t : EmitTable)
    (r : Nat) (c : String) : Int :=
  (((evalEmitColAt pub w t r c).val : Nat) : Int)

theorem rowZ_spec {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (c : String) :
    evalEmitColAt pub w t r c = ofInt (rowZ pub w t r c) :=
  ofInt_val_self _

theorem rowZ_nonneg {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (c : String) : 0 ≤ rowZ pub w t r c :=
  Int.natCast_nonneg _

theorem rowZ_lt {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (c : String) : rowZ pub w t r c < 2287828610704211969 := by
  rw [← p61_cast]; exact Int.ofNat_lt.mpr (evalEmitColAt pub w t r c).isLt

/-- The field evaluation of an expression on a row is the residue of its integer evaluation. -/
theorem evalEmitExpr_row {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (e : EmitExpr) :
    evalEmitExpr (evalEmitColAt pub w t r) e = ofInt (evalZ (rowZ pub w t r) e) :=
  evalEmitExpr_ofInt _ _ (rowZ_spec pub w t r) e

theorem evalEmitTuple_row {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (tup : List EmitExpr) :
    evalEmitTuple (evalEmitColAt pub w t r) tup = tup.map fun e => ofInt (evalZ (rowZ pub w t r) e) :=
  evalEmitTuple_ofInt _ _ (rowZ_spec pub w t r) tup

/-- A satisfied gate is a congruence modulo `p61` on every row of its table. -/
theorem polyGate_rowZ {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {g : EmitPolyGate} {t : EmitTable}
    (ht : d.tables.find? (fun t => t.name == g.table) = some t)
    (hs : polyGateSat d pub w g = true) (r : Nat) (hr : r < 1 <<< t.logRows) :
    evalZ (rowZ pub w t r) g.expr % (p61 : Int) = 0 := by
  unfold polyGateSat at hs
  rw [ht] at hs
  have h := List.all_eq_true.mp hs r (List.mem_range.mpr hr)
  have h' : evalEmitExpr (evalEmitColAt pub w t r) g.expr = Fp61.ofNat 0 := eq_of_beq h
  rw [evalEmitExpr_row, ofNat_eq_ofInt, ofInt_eq_iff] at h'
  simpa using h'

/-! ## Leaving the field -/

/-- Congruent integers less than `p61` apart are equal. -/
theorem eq_of_emod_eq {a b : Int} (h : a % (p61 : Int) = b % (p61 : Int))
    (h1 : a - b < 2287828610704211969) (h2 : b - a < 2287828610704211969) : a = b := by
  rw [p61_cast] at h
  omega

theorem eq_zero_of_emod_eq_zero {a : Int} (h : a % (p61 : Int) = 0)
    (h1 : a < 2287828610704211969) (h2 : -2287828610704211969 < a) : a = 0 := by
  rw [p61_cast] at h
  omega

/-- A canonical representative `z` with `z (1 - z) ≡ 0` is a bit. -/
theorem bit_of_bool {z : Int} (h0 : 0 ≤ z) (h1 : z < 2287828610704211969)
    (h : (z * ((1 - z) * 1)) % (p61 : Int) = 0) : z = 0 ∨ z = 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  by_cases hk : k = 0
  · left; rw [hk]; rfl
  · right
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hdvd : (p61 : Int) ∣ (k : Int) * ((1 - (k : Int)) * 1) := Int.dvd_of_emod_eq_zero h
    have e : (k : Int) * ((1 - (k : Int)) * 1) = -(((k * (k - 1) : Nat)) : Int) := by
      rw [Int.natCast_mul, Int.ofNat_sub hk1, Int.mul_one, Int.natCast_one, ← Int.mul_neg, Int.neg_sub]
    rw [e, Int.dvd_neg] at hdvd
    have hn : p61 ∣ k * (k - 1) := Int.natCast_dvd_natCast.mp hdvd
    have hlt : k < p61 := by
      have : (k : Int) < (p61 : Int) := by rw [p61_cast]; exact h1
      exact Int.ofNat_lt.mp this
    rcases p61_dvd_mul hn with hd | hd
    · exact absurd (Nat.le_of_dvd hk1 hd) (Nat.not_le.mpr hlt)
    · rcases Nat.eq_zero_or_pos (k - 1) with hz | hpos
      · have : k = 1 := by omega
        rw [this]; rfl
      · exact absurd (Nat.le_of_dvd hpos hd) (by omega)

/-! ## LinMem buses -/

/-- The tuples a term contributes: one per row whose multiplicity is `1`. -/
theorem linmemTermCollect_mem {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {term : EmitLinMemTerm} {tups : List (List Fp61)}
    (h : linmemTermCollect d pub w term = some tups) :
    ∃ t, d.tables.find? (fun t => t.name == term.table) = some t ∧
      ∀ tup, tup ∈ tups ↔ ∃ r, r < 1 <<< t.logRows ∧
        evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1 ∧
        tup = evalEmitTuple (evalEmitColAt pub w t r) term.tuple := by
  unfold linmemTermCollect at h
  cases ht : d.tables.find? (fun t => t.name == term.table) with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    refine ⟨t, rfl, fun tup => ?_⟩
    simp only at h
    split at h
    · injection h with h
      subst h
      simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨r, ⟨hr, hm⟩, rfl⟩; exact ⟨r, hr, hm, rfl⟩
      · rintro ⟨r, hr, hm, rfl⟩; exact ⟨r, ⟨hr, hm⟩, rfl⟩
    · cases h

theorem collectLinMemOp_mem {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    (op : String) : ∀ (terms : List EmitLinMemTerm) (all : List (List Fp61)),
      collectLinMemOp d pub w op terms = some all →
      (∀ term ∈ terms, ∃ tups, linmemTermCollect d pub w term = some tups) ∧
      ∀ tup, tup ∈ all ↔ ∃ term ∈ terms, term.op = op ∧
        ∃ tups, linmemTermCollect d pub w term = some tups ∧ tup ∈ tups
  | [], all, h => by
    simp only [collectLinMemOp, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hm => absurd hm List.not_mem_nil, fun tup => by simp⟩
  | term :: rest, all, h => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w term with
    | none => rw [h1] at h; cases h
    | some tups =>
      cases h2 : collectLinMemOp d pub w op rest with
      | none => rw [h1, h2] at h; cases h
      | some restTups =>
        rw [h1, h2] at h
        obtain ⟨ihSome, ihMem⟩ := collectLinMemOp_mem op rest restTups h2
        refine ⟨fun tm hm => ?_, fun tup => ?_⟩
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨tups, h1⟩
          · exact ihSome tm hm
        · by_cases hop : term.op = op
          · have hb : (term.op == op) = true := beq_iff_eq.mpr hop
            simp only [hb, ite_true, Option.some.injEq] at h
            subst h
            rw [List.mem_append, ihMem tup]
            constructor
            · rintro (ht | ⟨tm, hm, ho, tu, hc, hi⟩)
              · exact ⟨term, List.mem_cons_self, hop, tups, h1, ht⟩
              · exact ⟨tm, List.mem_cons_of_mem _ hm, ho, tu, hc, hi⟩
            · rintro ⟨tm, hm, ho, tu, hc, hi⟩
              rcases List.mem_cons.mp hm with rfl | hm
              · rw [h1] at hc; injection hc with hc; subst hc; exact Or.inl hi
              · exact Or.inr ⟨tm, hm, ho, tu, hc, hi⟩
          · have hb : (term.op == op) = false := beq_eq_false_iff_ne.mpr hop
            simp only [hb, Bool.false_eq_true, ite_false, Option.some.injEq] at h
            subst h
            rw [ihMem tup]
            constructor
            · rintro ⟨tm, hm, ho, tu, hc, hi⟩
              exact ⟨tm, List.mem_cons_of_mem _ hm, ho, tu, hc, hi⟩
            · rintro ⟨tm, hm, ho, tu, hc, hi⟩
              rcases List.mem_cons.mp hm with rfl | hm
              · exact absurd ho hop
              · exact ⟨tm, hm, ho, tu, hc, hi⟩

/-- **Every popped tuple was pushed.** On a satisfied bus, a row of a pop term with multiplicity
`1` has the tuple of some row of some push term with multiplicity `1`. -/
theorem linmemBus_pop_pushed {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {b : EmitLinMemBus} (hs : linmemBusSat d pub w b = true)
    {popT : EmitLinMemTerm} (hmem : popT ∈ b.terms) (hop : popT.op = "pop") {t : EmitTable}
    (ht : d.tables.find? (fun t => t.name == popT.table) = some t) (r : Nat)
    (hr : r < 1 <<< t.logRows)
    (hm : evalEmitExpr (evalEmitColAt pub w t r) popT.multiplicity = Fp61.ofNat 1) :
    ∃ pushT ∈ b.terms, pushT.op = "push" ∧
      ∃ t', d.tables.find? (fun t => t.name == pushT.table) = some t' ∧
        ∃ r', r' < 1 <<< t'.logRows ∧
          evalEmitExpr (evalEmitColAt pub w t' r') pushT.multiplicity = Fp61.ofNat 1 ∧
          evalEmitTuple (evalEmitColAt pub w t r) popT.tuple =
            evalEmitTuple (evalEmitColAt pub w t' r') pushT.tuple := by
  obtain ⟨pushes, pops, hpush, hpopc, hcnt, _⟩ := linmemBusSat_sound_counts hs
  obtain ⟨hsome, hpops⟩ := collectLinMemOp_mem "pop" b.terms pops hpopc
  obtain ⟨_, hpushes⟩ := collectLinMemOp_mem "push" b.terms pushes hpush
  obtain ⟨tups, htups⟩ := hsome popT hmem
  obtain ⟨t0, ht0, hmemT⟩ := linmemTermCollect_mem htups
  rw [ht] at ht0
  injection ht0 with ht0
  subst ht0
  let tup := evalEmitTuple (evalEmitColAt pub w t r) popT.tuple
  have hin : tup ∈ pops :=
    (hpops tup).mpr ⟨popT, hmem, hop, tups, htups, (hmemT tup).mpr ⟨r, hr, hm, rfl⟩⟩
  have hin' : tup ∈ pushes := by
    have h1 : 0 < pops.count tup := List.count_pos_iff.mpr hin
    rw [← hcnt tup] at h1
    exact List.count_pos_iff.mp h1
  obtain ⟨pushT, hpm, hpo, ptups, hpc, hpi⟩ := (hpushes tup).mp hin'
  obtain ⟨t', ht', hmemP⟩ := linmemTermCollect_mem hpc
  obtain ⟨r', hr', hm', he⟩ := (hmemP tup).mp hpi
  exact ⟨pushT, hpm, hpo, t', ht', r', hr', hm', he⟩

end Dsig.Ir.IntReflect

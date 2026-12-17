import Dsig.Emit.P256.EcdsaRows
import Dsig.Emit.P256.Scalar

/-! # The tables of `ecdsaDescriptor`, read row by row, and what the buses connect

`E r`, `F`, `Kr` are the integer environments of row `r` of `ec`, row `0` of `fin` and row `0`
of `key` (`rowZ`). This file proves, from `Sat`:

* every gate of each table holds on those rows over `ℤ` modulo `p61` (`ec_gatesZ`, ...);
* `ec_state`: the inputs of row `r ≥ 2` are the outputs of row `r - 1`, row `1` starts from
  `(O, 0, 0)`, and `fin` reads the outputs of the last row (`state_pop`, `state_fin`);
* `ec_gq`: every addition row reads the output of row `0` as its `G + Q` (`gq_pull`);
* `fin_xc`: `fin` and `key` hold the same `xc` (`xc_bus`).

`ECfg.Pre` collects the closed facts about preprocessed and public columns. The preprocessed
columns of `ec` hold on every configuration (`pre_i` .. `pre_chl`, `pre_wa` from one lookup per
accumulator limb); the rest are checked for P-256 by evaluation in the kernel.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

namespace ECfg

variable (c : ECfg)

/-- Closed facts about the preprocessed and public columns. -/
structure Pre : Prop where
  i : ∀ r < c.rows, preVal c.ecTable r "i" = some r
  kd : ∀ r < c.rows, preVal c.ecTable r "kd" = some (if 2 ≤ r ∧ r % 2 = 0 then 1 else 0)
  ka : ∀ r < c.rows, preVal c.ecTable r "ka" = some (if r % 2 = 1 then 1 else 0)
  kg : ∀ r < c.rows, preVal c.ecTable r "kg" = some (if r = 0 then 1 else 0)
  chl : ∀ r < c.rows, preVal c.ecTable r "chl" = some (if 1 ≤ r then 1 else 0)
  wa : ∀ j < c.UL, ∀ r < c.rows, preVal c.ecTable r s!"wa{j}" = some (c.waVal j r)
  finLive : preVal c.finTable 0 "live" = some 1
  keyLive : preVal c.keyTable 0 "live" = some 1
  keyLive1 : preVal c.keyTable 1 "live" = some 0
  pubEc : ∀ k ∈ c.ecPubCols, isPubCol c.ecTable k = true
  pubFin : ∀ k ∈ limbCols "e" c.L, isPubCol c.finTable k = true
  pubKey : ∀ k ∈ limbCols "qx" c.L ++ limbCols "qy" c.L, isPubCol c.keyTable k = true

/-- A preprocessed column that `t` finds as `c.pre name f` reads `f r` on each row below `c.rows`. -/
theorem preVal_of_find {t : EmitTable} {name : String} {f : Nat → Nat}
    (h : t.columns.find? (fun k => k.name == name) = some (c.pre name f)) {r : Nat} (hr : r < c.rows) :
    preVal t r name = some (f r) := by
  simp only [preVal, h, ECfg.pre, List.getElem?_map, List.getElem?_range hr, Option.map_some,
    Option.getD_some]

/-! The first five columns of `ec` (`ecPreCols`) are `Pre`'s first five facts on every
configuration; `pre_wa` reduces the accumulator weights to one column lookup per limb. -/

theorem pre_i : ∀ r < c.rows, preVal c.ecTable r "i" = some r := fun _ _ => rfl

theorem pre_kd : ∀ r < c.rows, preVal c.ecTable r "kd" = some (if 2 ≤ r ∧ r % 2 = 0 then 1 else 0) :=
  fun _ hr => c.preVal_of_find (f := fun r => if 2 ≤ r ∧ r % 2 = 0 then 1 else 0) rfl hr

theorem pre_ka : ∀ r < c.rows, preVal c.ecTable r "ka" = some (if r % 2 = 1 then 1 else 0) :=
  fun _ hr => c.preVal_of_find (f := fun r => if r % 2 = 1 then 1 else 0) rfl hr

theorem pre_kg : ∀ r < c.rows, preVal c.ecTable r "kg" = some (if r = 0 then 1 else 0) :=
  fun _ hr => c.preVal_of_find (f := fun r => if r = 0 then 1 else 0) rfl hr

theorem pre_chl : ∀ r < c.rows, preVal c.ecTable r "chl" = some (if 1 ≤ r then 1 else 0) :=
  fun _ hr => c.preVal_of_find (f := fun r => if 1 ≤ r then 1 else 0) rfl hr

theorem pre_wa (h : ∀ j < c.UL, c.ecTable.columns.find? (fun k => k.name == s!"wa{j}") =
      some (c.pre s!"wa{j}" (c.waVal j))) :
    ∀ j < c.UL, ∀ r < c.rows, preVal c.ecTable r s!"wa{j}" = some (c.waVal j r) :=
  fun j hj _ hr => c.preVal_of_find (h j hj) hr

theorem find_ec : (ecdsaDescriptor c).tables.find? (fun t => t.name == "ec") = some c.ecTable :=
  List.find?_cons_of_pos (by rfl)

theorem find_fin : (ecdsaDescriptor c).tables.find? (fun t => t.name == "fin") = some c.finTable := by
  show ([c.ecTable, c.finTable, c.keyTable] ++ _).find? _ = _
  rw [List.find?_append, List.find?_cons_of_neg (p := fun t => t.name == "fin") (a := c.ecTable)
    (by show ¬ ("ec" == "fin") = true; decide), List.find?_cons_of_pos (by rfl)]
  rfl

theorem find_key : (ecdsaDescriptor c).tables.find? (fun t => t.name == "key") = some c.keyTable := by
  show ([c.ecTable, c.finTable, c.keyTable] ++ _).find? _ = _
  rw [List.find?_append, List.find?_cons_of_neg (p := fun t => t.name == "key") (a := c.ecTable)
    (by show ¬ ("ec" == "key") = true; decide),
    List.find?_cons_of_neg (p := fun t => t.name == "key") (a := c.finTable)
    (by show ¬ ("fin" == "key") = true; decide), List.find?_cons_of_pos (by rfl)]
  rfl

theorem find_rng (hp : c.pull = true) :
    (ecdsaDescriptor c).tables.find? (fun t => t.name == "rng") = some c.rngTable := by
  show ([c.ecTable, c.finTable, c.keyTable] ++ (if c.pull then [c.rngTable] else [])).find? _ = _
  rw [if_pos hp, List.find?_append, List.find?_cons_of_neg (p := fun t => t.name == "rng") (a := c.ecTable)
    (by show ¬ ("ec" == "rng") = true; decide),
    List.find?_cons_of_neg (p := fun t => t.name == "rng") (a := c.finTable)
    (by show ¬ ("fin" == "rng") = true; decide),
    List.find?_cons_of_neg (p := fun t => t.name == "rng") (a := c.keyTable)
    (by show ¬ ("key" == "rng") = true; decide), List.find?_nil, List.find?_cons_of_pos (by rfl)]
  rfl

theorem rng_v (j : Nat) : preVal c.rngTable j "v" = some j := by
  unfold preVal ECfg.rngTable
  rw [List.cons_append, List.nil_append, List.find?_cons_of_pos (by rfl)]

theorem ecTable_rows : 1 <<< c.ecTable.logRows = c.rows := rfl

/-! ## Gate tables -/

theorem boolGates_table {tbl : String} {cols : List String} : ∀ g ∈ boolGates tbl cols, g.table = tbl := by
  intro g hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
  rfl

theorem packGates_table {W : Nat} {tbl nm : String} {l n : Nat} : ∀ g ∈ packGates W tbl nm l n, g.table = tbl := by
  intro g hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
  rfl

theorem numGates_table {tbl : String} {nums : List (String × Nat × Nat)} :
    ∀ g ∈ c.numGates tbl nums, g.table = tbl := by
  intro g hg
  obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
  exact packGates_table g hg

theorem slotGates_table {cfg : LimbCfg} {tbl : String} {Ss : List Slot} :
    ∀ g ∈ Ss.flatMap (slotGates cfg tbl), g.table = tbl := by
  intro g hg
  obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
  rfl

theorem ecGates_table : ∀ g ∈ c.ecGates, g.table = "ec" := by
  intro g hg
  simp only [ecGates, List.mem_append] at hg
  rcases hg with ((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact boolGates_table g hg
  · split at hg
    · simp at hg
    · exact c.numGates_table g hg
  · simp only [flagGates, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · exact slotGates_table g hg

theorem finGates_table : ∀ g ∈ c.finGates, g.table = "fin" := by
  intro g hg
  simp only [finGates, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact boolGates_table g hg
  · exact c.numGates_table g hg
  · exact slotGates_table g hg

theorem keyGates_table : ∀ g ∈ c.keyGates, g.table = "key" := by
  intro g hg
  simp only [keyGates, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact boolGates_table g hg
  · exact c.numGates_table g hg
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · exact slotGates_table g hg

variable {c} {pub w : TableAssignment}

/-- Row `r` of `ec`. -/
abbrev E (c : ECfg) (pub w : TableAssignment) (r : Nat) : String → Int :=
  rowZ (d := ecdsaDescriptor c) pub w c.ecTable r

/-- Row `0` of `fin`. -/
abbrev F (c : ECfg) (pub w : TableAssignment) : String → Int :=
  rowZ (d := ecdsaDescriptor c) pub w c.finTable 0

/-- Row `0` of `key`. -/
abbrev Kr (c : ECfg) (pub w : TableAssignment) : String → Int :=
  rowZ (d := ecdsaDescriptor c) pub w c.keyTable 0

theorem E_range (r : Nat) : InRange (E c pub w r) := rowZ_range _ _ _ _
theorem F_range : InRange (F c pub w) := rowZ_range _ _ _ _
theorem K_range : InRange (Kr c pub w) := rowZ_range _ _ _ _

theorem ec_gatesZ (h : Sat (ecdsaDescriptor c) pub w) {r : Nat} (hr : r < c.rows) :
    GatesZ (E c pub w r) c.ecGates := fun g hg =>
  sat_gateZ h (List.mem_append_left _ (List.mem_append_left _ hg))
    (by rw [c.ecGates_table g hg]; exact c.find_ec) r hr

theorem fin_gatesZ (h : Sat (ecdsaDescriptor c) pub w) : GatesZ (F c pub w) c.finGates := fun g hg =>
  sat_gateZ h (List.mem_append_left _ (List.mem_append_right _ hg))
    (by rw [c.finGates_table g hg]; exact c.find_fin) 0 (show 0 < 2 by decide)

theorem key_gatesZ (h : Sat (ecdsaDescriptor c) pub w) : GatesZ (Kr c pub w) c.keyGates := fun g hg =>
  sat_gateZ h (List.mem_append_right _ hg)
    (by rw [c.keyGates_table g hg]; exact c.find_key) 0 (show 0 < 2 by decide)

/-! ## Preprocessed and public columns -/

theorem pre_int {t : EmitTable} {r : Nat} {k : String} {v : Nat} (h : preVal t r k = some v) (hv : v < p61) :
    rowZ (d := ecdsaDescriptor c) pub w t r k = v :=
  rowZ_ofNat pub w (evalEmitColAt_pre pub w h) hv

theorem small_lt (hwf : c.WF) {v : Nat} (h : v ≤ 1) : v < p61 := by
  have := hwf.hp; unfold p61; omega

theorem E_i (hwf : c.WF) (hpre : c.Pre) {r : Nat} (hr : r < c.rows) : E c pub w r "i" = r :=
  pre_int (hpre.i r hr) (Nat.lt_trans hr hwf.hrowsP)

theorem E_kd (hwf : c.WF) (hpre : c.Pre) {r : Nat} (hr : r < c.rows) :
    E c pub w r "kd" = if 2 ≤ r ∧ r % 2 = 0 then 1 else 0 := by
  rw [show E c pub w r "kd" = ((if 2 ≤ r ∧ r % 2 = 0 then 1 else 0 : Nat) : Int) from
    pre_int (hpre.kd r hr) (c.small_lt hwf (by split <;> omega))]
  split <;> rfl

theorem E_ka (hwf : c.WF) (hpre : c.Pre) {r : Nat} (hr : r < c.rows) :
    E c pub w r "ka" = if r % 2 = 1 then 1 else 0 := by
  rw [show E c pub w r "ka" = ((if r % 2 = 1 then 1 else 0 : Nat) : Int) from
    pre_int (hpre.ka r hr) (c.small_lt hwf (by split <;> omega))]
  split <;> rfl

theorem E_kg (hwf : c.WF) (hpre : c.Pre) {r : Nat} (hr : r < c.rows) :
    E c pub w r "kg" = if r = 0 then 1 else 0 := by
  rw [show E c pub w r "kg" = ((if r = 0 then 1 else 0 : Nat) : Int) from
    pre_int (hpre.kg r hr) (c.small_lt hwf (by split <;> omega))]
  split <;> rfl

theorem E_chl (hwf : c.WF) (hpre : c.Pre) {r : Nat} (hr : r < c.rows) :
    E c pub w r "chl" = if 1 ≤ r then 1 else 0 := by
  rw [show E c pub w r "chl" = ((if 1 ≤ r then 1 else 0 : Nat) : Int) from
    pre_int (hpre.chl r hr) (c.small_lt hwf (by split <;> omega))]
  split <;> rfl

theorem waVal_lt (hwf : c.WF) (j r : Nat) : c.waVal j r < 2 ^ c.UW := by
  unfold waVal
  split
  · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hwf.hUW)
  · exact Nat.two_pow_pos _

theorem E_wa (hwf : c.WF) (hpre : c.Pre) {j r : Nat} (hj : j < c.UL) (hr : r < c.rows) :
    E c pub w r s!"wa{j}" = c.waVal j r :=
  pre_int (hpre.wa j hj r hr) (Nat.lt_trans (c.waVal_lt hwf j r) hwf.hUWp)

theorem F_live (hwf : c.WF) (hpre : c.Pre) : F c pub w "live" = 1 :=
  pre_int hpre.finLive (c.small_lt hwf (Nat.le_refl 1))

theorem K_live (hwf : c.WF) (hpre : c.Pre) : Kr c pub w "live" = 1 :=
  pre_int hpre.keyLive (c.small_lt hwf (Nat.le_refl 1))

/-- The verifier's public columns: `Q` on every row of `ec` (unless `ec` pulls it from `key`)
and on `key`, `e` on `fin`. -/
def PubOk (c : ECfg) (pub : TableAssignment) (qx qy e : Nat) : Prop :=
  (c.keyPull = false → ∀ r < c.rows, PubNum pub "ec" "qx" c.B c.L r qx ∧ PubNum pub "ec" "qy" c.B c.L r qy) ∧
  PubNum pub "key" "qx" c.B c.L 0 qx ∧ PubNum pub "key" "qy" c.B c.L 0 qy ∧
  PubNum pub "fin" "e" c.B c.L 0 e

theorem digits_p61 (hwf : c.WF) (x : Nat) : ∀ k ∈ digits c.B c.L x, k < p61 := fun k hk =>
  Nat.lt_trans (digits_lt _ hwf.hB0 _ _ k hk) hwf.hB

theorem E_pub (hwf : c.WF) (hpre : c.Pre) {r : Nat} {nm : String} {x : Nat}
    (hnm : ∀ k ∈ limbCols nm c.L, isPubCol c.ecTable k = true) (h : PubNum pub "ec" nm c.B c.L r x) :
    (limbCols nm c.L).map (E c pub w r) = (digits c.B c.L x).map Int.ofNat :=
  pub_rowZ pub w r hnm h (digits_p61 hwf x)

theorem F_pub (hwf : c.WF) (hpre : c.Pre) {x : Nat} (h : PubNum pub "fin" "e" c.B c.L 0 x) :
    (limbCols "e" c.L).map (F c pub w) = (digits c.B c.L x).map Int.ofNat :=
  pub_rowZ pub w 0 hpre.pubFin h (digits_p61 hwf x)

theorem K_pub (hwf : c.WF) {nm : String} {x : Nat}
    (hnm : ∀ k ∈ limbCols nm c.L, isPubCol c.keyTable k = true) (h : PubNum pub "key" nm c.B c.L 0 x) :
    (limbCols nm c.L).map (Kr c pub w) = (digits c.B c.L x).map Int.ofNat :=
  pub_rowZ pub w 0 hnm h (digits_p61 hwf x)

/-! ## Tuples -/

theorem ofInt_list_inj : ∀ xs ys : List Int, xs.map ofInt = ys.map ofInt →
    (∀ x ∈ xs, 0 ≤ x ∧ x < 2287828610704211969) → (∀ y ∈ ys, 0 ≤ y ∧ y < 2287828610704211969) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, hx, hy => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx0 := hx x List.mem_cons_self
    have hy0 := hy y List.mem_cons_self
    have e := (ofInt_eq_iff x y).mp h.1
    rw [ofInt_list_inj xs ys h.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz))]
    rw [eq_of_emod_eq e (by omega) (by omega)]

/-- Integer tuples of two rows whose field tuples agree. -/
theorem tuple_eq {t t' : EmitTable} {r r' : Nat} {tp tq : List EmitExpr}
    (h : evalEmitTuple (evalEmitColAt (d := ecdsaDescriptor c) pub w t r) tp =
      evalEmitTuple (evalEmitColAt (d := ecdsaDescriptor c) pub w t' r') tq)
    (hp : ∀ e ∈ tp, 0 ≤ evalZ (rowZ (d := ecdsaDescriptor c) pub w t r) e ∧
      evalZ (rowZ (d := ecdsaDescriptor c) pub w t r) e < 2287828610704211969)
    (hq : ∀ e ∈ tq, 0 ≤ evalZ (rowZ (d := ecdsaDescriptor c) pub w t' r') e ∧
      evalZ (rowZ (d := ecdsaDescriptor c) pub w t' r') e < 2287828610704211969) :
    tp.map (evalZ (rowZ (d := ecdsaDescriptor c) pub w t r)) =
      tq.map (evalZ (rowZ (d := ecdsaDescriptor c) pub w t' r')) := by
  rw [evalEmitTuple_row, evalEmitTuple_row] at h
  refine ofInt_list_inj _ _ (by rw [List.map_map, List.map_map]; exact h) ?_ ?_
  · intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hp e he
  · intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hq e he

theorem mult_one {t : EmitTable} {r : Nat} {k : String} :
    evalEmitExpr (evalEmitColAt (d := ecdsaDescriptor c) pub w t r) (.col k) = Fp61.ofNat 1 ↔
      rowZ (d := ecdsaDescriptor c) pub w t r k = 1 := by
  rw [evalEmitExpr_row, ofNat_eq_ofInt, ofInt_eq_iff]
  have := rowZ_range (d := ecdsaDescriptor c) pub w t r k
  simp only [evalZ]
  constructor
  · intro h; exact eq_of_emod_eq h (by omega) (by omega)
  · intro h; rw [h]; rfl

/-! ## `ec_state` -/

/-- What row `r` pops: its first input and accumulators. -/
def popVals (c : ECfg) (ν : String → Int) : List Int :=
  [ν "inf1"] ++ (limbCols "x1" c.L).map ν ++ (limbCols "y1" c.L).map ν ++ (c.uaCols "ua").map ν ++
    (c.uaCols "ub").map ν

/-- What row `r` pushes: its output and accumulators. -/
def pushVals (c : ECfg) (ν : String → Int) : List Int :=
  [ν "inf3"] ++ (limbCols "x3" c.L).map ν ++ (limbCols "y3" c.L).map ν ++ (c.uaCols "uan").map ν ++
    (c.uaCols "ubn").map ν

def seedVals (c : ECfg) : List Int :=
  [1] ++ List.replicate c.L 0 ++ List.replicate c.L 0 ++ List.replicate c.UL 0 ++ List.replicate c.UL 0

theorem map_cols (ν : String → Int) (cols : List String) :
    (cols.map EmitExpr.col).map (evalZ ν) = cols.map ν := by
  simp [List.map_map, Function.comp_def, evalZ]

theorem map_zeros (ν : String → Int) (n : Nat) : (zeros n).map (evalZ ν) = List.replicate n 0 := by
  simp [zeros, evalZ]

theorem mem_tuple_range {ν : String → Int} (hν : InRange ν) {cols : List String} {e : EmitExpr}
    (h : e ∈ cols.map EmitExpr.col) : 0 ≤ evalZ ν e ∧ evalZ ν e < 2287828610704211969 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact hν k

theorem mem_zeros_range {ν : String → Int} {n : Nat} {e : EmitExpr} (h : e ∈ zeros n) :
    0 ≤ evalZ ν e ∧ evalZ ν e < 2287828610704211969 := by
  simp only [zeros, List.mem_replicate] at h
  rw [h.2]; simp [evalZ]

theorem stateBus_sat (h : Sat (ecdsaDescriptor c) pub w) : linmemBusSat (ecdsaDescriptor c) pub w c.stateBus = true :=
  h.2.2.1 _ List.mem_cons_self

/-- **The ladder's chain.** Row `1` starts from `(O, 0, 0)`; row `r ≥ 2` starts from the output of
row `r - 1`. -/
theorem state_pop (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {r : Nat} (hr1 : 1 ≤ r)
    (hr : r < c.rows) :
    (r = 1 ∧ c.popVals (E c pub w r) = c.seedVals) ∨
    (2 ≤ r ∧ c.popVals (E c pub w r) = c.pushVals (E c pub w (r - 1))) := by
  have hrp := hwf.hrowsP
  have hm : evalEmitExpr (evalEmitColAt (d := ecdsaDescriptor c) pub w c.ecTable r) (.col "chl") = Fp61.ofNat 1 :=
    mult_one.mpr (show E c pub w r "chl" = 1 by rw [E_chl hwf hpre hr]; simp; omega)
  obtain ⟨pushT, hpm, hop, t', ht', r', hr', hm', he⟩ :=
    linmemBus_pop_pushed (stateBus_sat h) (popT := c.statePop) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      c.find_ec r hr hm
  have hpop : (c.statePop).tuple = [col "i", col "inf1"] ++ (limbCols "x1" c.L ++ limbCols "y1" c.L ++
      c.uaCols "ua" ++ c.uaCols "ub").map EmitExpr.col := rfl
  have hpopv : (c.statePop).tuple.map (evalZ (E c pub w r)) =
      (r : Int) :: c.popVals (E c pub w r) := by
    rw [hpop]
    simp only [List.map_append, List.map_cons, List.map_nil, map_cols, popVals, col, evalZ,
      E_i hwf hpre hr]
    simp
  have hpoprange : ∀ e ∈ (c.statePop).tuple, 0 ≤ evalZ (E c pub w r) e ∧
      evalZ (E c pub w r) e < 2287828610704211969 := by
    rw [hpop]; intro e he
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with (rfl | rfl) | he
    · exact E_range r "i"
    · exact E_range r "inf1"
    · exact mem_tuple_range (E_range r) he
  have hcases : pushT = c.stateSeed ∨ pushT = c.statePop ∨ pushT = c.statePush ∨
      pushT = c.stateFin := by
    have : pushT ∈ c.stateBus.terms := hpm
    simpa [stateBus] using this
  rcases hcases with rfl | rfl | rfl | rfl
  · -- the seed of row `0`
    have e : t' = c.ecTable := by
      have : some c.ecTable = some t' := by rw [← ht']; exact c.find_ec.symm
      injection this with this; exact this.symm
    subst e
    have hr0 : r' = 0 := by
      have : E c pub w r' "kg" = 1 := (mult_one (c := c)).mp hm'
      rw [E_kg hwf hpre hr'] at this
      split at this <;> omega
    subst hr0
    have ht := c.tuple_eq he hpoprange (by
      intro e he
      simp only [stateSeed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with ((((rfl | rfl) | he) | he) | he) | he
      all_goals first
        | (simp [evalZ])
        | exact mem_zeros_range he)
    rw [hpopv] at ht
    simp only [stateSeed, List.map_append, List.map_cons, List.map_nil, map_zeros, evalZ] at ht
    left
    simp only [List.cons_append, List.cons.injEq, List.nil_append] at ht
    refine ⟨by omega, ?_⟩
    rw [ht.2]; simp [seedVals]
  · exact absurd hop (by simp [statePop])
  · -- the chain push of row `r'`
    have e : t' = c.ecTable := by
      have : some c.ecTable = some t' := by rw [← ht']; exact c.find_ec.symm
      injection this with this; exact this.symm
    subst e
    have hr0 : 1 ≤ r' := by
      have : E c pub w r' "chl" = 1 := (mult_one (c := c)).mp hm'
      rw [E_chl hwf hpre hr'] at this
      split at this <;> omega
    have hpush : (c.statePush).tuple = [.add [col "i", .const 1], col "inf3"] ++
        (limbCols "x3" c.L ++ limbCols "y3" c.L ++ c.uaCols "uan" ++ c.uaCols "ubn").map EmitExpr.col := rfl
    have ht := c.tuple_eq he hpoprange (by
      rw [hpush]; intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with (rfl | rfl) | he
      · have : r' < c.rows := hr'
        have hp : p61 = 2287828610704211969 := rfl
        simp only [evalZ, evalZAdd, col, E_i hwf hpre hr']; omega
      · exact E_range r' "inf3"
      · exact mem_tuple_range (E_range r') he)
    rw [hpopv, hpush] at ht
    simp only [List.map_append, List.map_cons, List.map_nil, map_cols, col, evalZ, evalZAdd,
      E_i hwf hpre hr', List.cons_append, List.nil_append, List.cons.injEq] at ht
    right
    have hrr : r = r' + 1 := by omega
    subst hrr
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    simpa [popVals, pushVals, List.append_assoc] using ht.2
  · exact absurd hop (by simp [stateFin])

theorem fin_bits {nm : String} (h : Sat (ecdsaDescriptor c) pub w) (hnm : nm = "u1" ∨ nm = "u2") :
    ∀ k ∈ bitCols nm c.nbits, F c pub w k = 0 ∨ F c pub w k = 1 := by
  have hb := bool_sound F_range (fin_gatesZ h).left.left
  intro k hk
  refine hb k (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(nm, c.L, c.nbits), ?_, hk⟩))
  rcases hnm with rfl | rfl <;> simp [finNums]

theorem packU_eval (ν : String → Int) (nm : String) :
    (c.packU nm).map (evalZ ν) = (chunks c.UW c.nbits ((bitCols nm c.nbits).map ν)).map (lval 2) := by
  simp only [packU, List.map_map, chunks_map]
  apply List.map_congr_left
  intro ch _
  simp [Function.comp_def, evalZ_elval, List.map_map, evalZ]

theorem packU_range (hwf : c.WF) {ν : String → Int} {nm : String} (hb : ∀ k ∈ bitCols nm c.nbits, ν k = 0 ∨ ν k = 1) :
    ∀ e ∈ c.packU nm, 0 ≤ evalZ ν e ∧ evalZ ν e < 2287828610704211969 := by
  intro e he
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp he
  obtain ⟨hlen, hsub⟩ := mem_chunks _ _ _ ch hch
  rw [evalZ_elval, List.map_map, show ((2 : Nat) : Int) = 2 from rfl]
  have h := lval_bits_lt (ν := ν) ch (fun k hk => hb k (hsub k hk))
  have h1 : (2 : Int) ^ ch.length ≤ 2 ^ c.UW := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hlen
    exact_mod_cast this
  have h2 : (2 : Int) ^ c.UW < 2287828610704211969 := by
    have := hwf.hUWp
    have h' : ((2 ^ c.UW : Nat) : Int) < ((p61 : Nat) : Int) := Int.ofNat_lt.mpr this
    rw [Int.natCast_pow] at h'
    exact h'
  have e : (evalZ ν ∘ EmitExpr.col) = ν := by funext k; rfl
  rw [e]
  omega

theorem append4 {a b c d a' b' c' d' : List Int} (h : a ++ b ++ c ++ d = a' ++ b' ++ c' ++ d')
    (ha : a.length = a'.length) (hb : b.length = b'.length) (hc : c.length = c'.length) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [ha, hb, hc])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [ha, hb])
  obtain ⟨h5, h6⟩ := List.append_inj h3 ha
  exact ⟨h5, h6, h4, h2⟩

/-- **`fin` reads the last row.** -/
theorem state_fin (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) :
    E c pub w (c.rows - 1) "inf3" = 0 ∧
    (limbCols "xr" c.L).map (F c pub w) = (limbCols "x3" c.L).map (E c pub w (c.rows - 1)) ∧
    (c.packU "u1").map (evalZ (F c pub w)) = (c.uaCols "uan").map (E c pub w (c.rows - 1)) ∧
    (c.packU "u2").map (evalZ (F c pub w)) = (c.uaCols "ubn").map (E c pub w (c.rows - 1)) := by
  have hrp := hwf.hrowsP
  have hp : p61 = 2287828610704211969 := rfl
  have hK := hwf.hK
  have hrows := hwf.hrows
  have hm : evalEmitExpr (evalEmitColAt (d := ecdsaDescriptor c) pub w c.finTable 0) (.col "live") = Fp61.ofNat 1 :=
    mult_one.mpr (F_live hwf hpre)
  obtain ⟨pushT, hpm, hop, t', ht', r', hr', hm', he⟩ :=
    linmemBus_pop_pushed (stateBus_sat h) (popT := c.stateFin)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
      c.find_fin 0 (show 0 < 2 by decide) hm
  have hfin : c.stateFin.tuple = [.const c.rows, .const 0] ++ (limbCols "xr" c.L ++ limbCols "yr" c.L).map .col ++
      c.packU "u1" ++ c.packU "u2" := rfl
  have hfinrange : ∀ e ∈ c.stateFin.tuple, 0 ≤ evalZ (F c pub w) e ∧ evalZ (F c pub w) e < 2287828610704211969 := by
    rw [hfin]; intro e he
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with (((rfl | rfl) | he) | he) | he
    · simp only [evalZ]; omega
    · simp [evalZ]
    · exact mem_tuple_range F_range he
    · exact c.packU_range hwf (fin_bits h (.inl rfl)) e he
    · exact c.packU_range hwf (fin_bits h (.inr rfl)) e he
  have hcases : pushT = c.stateSeed ∨ pushT = c.statePop ∨ pushT = c.statePush ∨ pushT = c.stateFin := by
    have : pushT ∈ c.stateBus.terms := hpm
    simpa [stateBus] using this
  rcases hcases with rfl | rfl | rfl | rfl
  · exfalso
    have e : t' = c.ecTable := by
      have : some c.ecTable = some t' := by rw [← ht']; exact c.find_ec.symm
      injection this with this; exact this.symm
    subst e
    have ht := c.tuple_eq he hfinrange (by
      intro e he
      simp only [stateSeed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with ((((rfl | rfl) | he) | he) | he) | he
      all_goals first
        | (simp [evalZ])
        | exact mem_zeros_range he)
    rw [hfin] at ht
    simp only [stateSeed, List.map_append, List.map_cons, List.cons_append, List.cons.injEq, evalZ] at ht
    omega
  · exact absurd hop (by simp [statePop])
  · have e : t' = c.ecTable := by
      have : some c.ecTable = some t' := by rw [← ht']; exact c.find_ec.symm
      injection this with this; exact this.symm
    subst e
    have hr'' : r' < c.rows := hr'
    have hpush : c.statePush.tuple = [.add [col "i", .const 1], col "inf3"] ++
        (limbCols "x3" c.L ++ limbCols "y3" c.L ++ c.uaCols "uan" ++ c.uaCols "ubn").map EmitExpr.col := rfl
    have ht := c.tuple_eq he hfinrange (by
      rw [hpush]; intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with (rfl | rfl) | he
      · simp only [evalZ, evalZAdd, col, E_i hwf hpre hr'']; omega
      · exact E_range r' "inf3"
      · exact mem_tuple_range (E_range r') he)
    rw [hfin, hpush] at ht
    simp only [List.map_append, List.map_cons, List.map_nil, map_cols, col, evalZ, evalZAdd,
      E_i hwf hpre hr'', List.cons_append, List.nil_append, List.cons.injEq] at ht
    obtain ⟨hidx, hinf, hrest⟩ := ht
    have hr1 : r' = c.rows - 1 := by omega
    subst hr1
    refine ⟨hinf.symm, ?_⟩
    have l1 : ((limbCols "xr" c.L).map (F c pub w)).length = ((limbCols "x3" c.L).map (E c pub w (c.rows - 1))).length := by
      simp [limbCols]
    have l2 : ((limbCols "yr" c.L).map (F c pub w)).length = ((limbCols "y3" c.L).map (E c pub w (c.rows - 1))).length := by
      simp [limbCols]
    have l3 : ((c.packU "u1").map (evalZ (F c pub w))).length = ((c.uaCols "uan").map (E c pub w (c.rows - 1))).length := by
      have := congrArg List.length hrest
      simp only [List.length_append, List.length_map] at this
      simp only [List.length_map, limbCols, List.length_map, List.length_range] at this
      have h1 : (c.packU "u1").length = (c.packU "u2").length := by
        simp only [packU, List.length_map]
        exact chunks_length_congr _ _ _ _ (by simp [bitCols])
      simp only [List.length_map, uaCols, List.length_range] at this ⊢
      omega
    obtain ⟨hx, -, hu, hv⟩ := append4 hrest l1 l2 l3
    exact ⟨hx, hu, hv⟩
  · exact absurd hop (by simp [stateFin])

/-! ## `ec_key` -/

/-- **With `keyPull`, every row of `ec` holds `key`'s `Q`**: the limbs of `qx`, `qy` on row `r`
of `ec` are those on row `0` of `key`. -/
theorem ec_key (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) (hp : c.keyPull = true)
    {r : Nat} (hr : r < c.rows) :
    (limbCols "qx" c.L).map (E c pub w r) = (limbCols "qx" c.L).map (Kr c pub w) ∧
    (limbCols "qy" c.L).map (E c pub w r) = (limbCols "qy" c.L).map (Kr c pub w) := by
  have hmem : c.keyPullE ∈ (ecdsaDescriptor c).logupPulls :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hp]))
  obtain ⟨j, hj, ht, _⟩ := logupPullSat_sound_row (p := c.keyPullE) c.find_ec c.find_key hwf.hrowsP
    (h.2.1 _ hmem) r hr rfl
  have hj2 : j < 2 := by simpa [ECfg.keyTable, Nat.one_shiftLeft] using hj
  have he := c.tuple_eq ht
    (by intro e he
        simp only [ECfg.keyPullE, List.mem_cons] at he
        rcases he with rfl | he
        · exact rowZ_range _ _ _ _ _
        · exact mem_tuple_range (rowZ_range _ _ _ _) he)
    (by intro e he
        simp only [ECfg.keyPullE, List.mem_cons] at he
        rcases he with rfl | he
        · simp [evalZ]
        · exact mem_tuple_range (E_range r) he)
  simp only [ECfg.keyPullE, ECfg.ecQCols, List.map_cons, List.map_append, map_cols, col, evalZ,
    List.cons.injEq] at he
  obtain ⟨hlive, hrest⟩ := he
  have hj0 : j = 0 := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · have : rowZ (d := ecdsaDescriptor c) pub w c.keyTable 1 "live" = 0 :=
        pre_int (v := 0) hpre.keyLive1 (c.small_lt hwf (Nat.zero_le 1))
      omega
  subst hj0
  have l1 : ((limbCols "qx" c.L).map (Kr c pub w)).length = ((limbCols "qx" c.L).map (E c pub w r)).length := by
    simp [limbCols]
  obtain ⟨hx, hy⟩ := List.append_inj hrest l1
  exact ⟨hx.symm, hy.symm⟩

/-! ## `rng` -/

/-- **Every row of `ec` has its range-checked columns in `[0, 2^W)`**, from the pulls into
`rng` (vacuous without `pull`). -/
theorem ec_range (hwf : c.WF) (h : Sat (ecdsaDescriptor c) pub w) {r : Nat} (hr : r < c.rows) :
    c.RangeOk (E c pub w r) := by
  intro k hk
  cases hp : c.pull
  · simp [ECfg.ecRangeCols, hp] at hk
  · -- a target row `j` of `rng` whose `v` is `E r k`
    have hfin : ∀ {p : EmitLogUpPull} {j : Nat}, p.target = "rng" → p.targetTuple = [col "v"] →
        j < 1 <<< c.rngTable.logRows →
        evalEmitTuple (evalEmitColAt (d := ecdsaDescriptor c) pub w c.rngTable j) p.targetTuple =
          evalEmitTuple (evalEmitColAt (d := ecdsaDescriptor c) pub w c.ecTable r) [col k] →
        0 ≤ E c pub w r k ∧ E c pub w r k < 2 ^ c.cfg.W := by
      intro p j _ htt hj ht
      rw [htt] at ht
      have hjW : j < 2 ^ c.cfg.W := by simpa [ECfg.rngTable, Nat.one_shiftLeft] using hj
      have hjp : j < p61 := Nat.lt_trans hjW hwf.hB
      have he := c.tuple_eq ht
        (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
            subst he; exact rowZ_range _ _ _ _ _)
        (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
            subst he; exact E_range r k)
      simp only [List.map_cons, List.map_nil, col, evalZ, List.cons.injEq, and_true] at he
      have hv : rowZ (d := ecdsaDescriptor c) pub w c.rngTable j "v" = j := pre_int (c.rng_v j) hjp
      have hkj : E c pub w r k = j := he.symm.trans hv
      rw [hkj]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast hjW⟩
    cases hs : c.sharedRng
    · have hmem : ECfg.rngPull k ∈ (ecdsaDescriptor c).logupPulls :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (by
          simp only [ECfg.rangePulls, hs, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_map.mpr ⟨k, hk, rfl⟩))
      obtain ⟨j, hj, ht, _⟩ := logupPullSat_sound_row (p := ECfg.rngPull k) c.find_ec (c.find_rng hp)
        hwf.hrowsP (h.2.1 _ hmem) r hr rfl
      exact hfin rfl rfl hj ht
    · obtain ⟨k0, ks, hks⟩ : ∃ k0 ks, c.ecRangeCols = k0 :: ks := by
        cases hc : c.ecRangeCols with
        | nil => rw [hc] at hk; cases hk
        | cons k0 ks => exact ⟨k0, ks, rfl⟩
      have hmem : ECfg.rngShared k0 ks ∈ (ecdsaDescriptor c).logupPulls :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [ECfg.rangePulls, hs, hks]))
      have hsrcs : (ECfg.rngShared k0 ks).sources = (k0 :: ks).map ECfg.rngSrc := rfl
      have hrows : pullSourceRows (ecdsaDescriptor c) (ECfg.rngShared k0 ks) < p61 := by
        have hcount : ∀ s ∈ (k0 :: ks).map ECfg.rngSrc, pullSourceRowCount (ecdsaDescriptor c) s = c.rows := by
          intro s hs'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs'
          unfold pullSourceRowCount
          rw [show findTable (ecdsaDescriptor c) (ECfg.rngSrc _).table = some c.ecTable from c.find_ec]
          rfl
        have hsum : ∀ (l : List EmitPullSource), (∀ s ∈ l, pullSourceRowCount (ecdsaDescriptor c) s = c.rows) →
            (l.map (pullSourceRowCount (ecdsaDescriptor c))).sum = l.length * c.rows := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.map_cons, List.sum_cons, hl a List.mem_cons_self,
              ih fun s hs' => hl s (List.mem_cons_of_mem _ hs'), List.length_cons, Nat.succ_mul]
            omega
        unfold pullSourceRows
        rw [hsrcs, hsum _ hcount, List.length_map, ← hks]
        exact hwf.hRngRows
      obtain ⟨j, hj, ht, _⟩ := logupPullSat_sound_source_row (p := ECfg.rngShared k0 ks) (c.find_rng hp) hrows
        (h.2.1 _ hmem) (s := ECfg.rngSrc k) (by rw [hsrcs]; exact List.mem_map.mpr ⟨k, hks ▸ hk, rfl⟩)
        c.find_ec r hr rfl
      exact hfin rfl rfl hj ht

/-! ## `ec_gq` and `fin_xc` -/

theorem gqPull_sat (h : Sat (ecdsaDescriptor c) pub w) : logupPullSat (ecdsaDescriptor c) pub w c.gqPull = true :=
  h.2.1 _ List.mem_cons_self

/-- **Addition rows read row `0`'s output as `G + Q`.** -/
theorem gq_pull (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) {r : Nat} (hr : r < c.rows)
    (hka : E c pub w r "ka" = 1) :
    E c pub w r "gqinf" = E c pub w 0 "inf3" ∧
    (limbCols "gqx" c.L).map (E c pub w r) = (limbCols "x3" c.L).map (E c pub w 0) ∧
    (limbCols "gqy" c.L).map (E c pub w r) = (limbCols "y3" c.L).map (E c pub w 0) := by
  have hrp := hwf.hrowsP
  obtain ⟨j, hj, ht, _⟩ := logupPullSat_sound_row (p := c.gqPull) c.find_ec c.find_ec hrp (gqPull_sat h) r hr
    (mult_one.mpr hka)
  have hj' : j < c.rows := hj
  have hsrc : c.gqPull.sourceTuple = [.const 1, col "gqinf"] ++ (limbCols "gqx" c.L ++ limbCols "gqy" c.L).map .col := rfl
  have htgt : c.gqPull.targetTuple = [col "kg", col "inf3"] ++ (limbCols "x3" c.L ++ limbCols "y3" c.L).map .col := rfl
  have he := c.tuple_eq ht (by
      rw [htgt]; intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with (rfl | rfl) | he
      · exact E_range j "kg"
      · exact E_range j "inf3"
      · exact mem_tuple_range (E_range j) he)
    (by
      rw [hsrc]; intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with (rfl | rfl) | he
      · simp [evalZ]
      · exact E_range r "gqinf"
      · exact mem_tuple_range (E_range r) he)
  rw [hsrc, htgt] at he
  simp only [List.map_append, List.map_cons, List.map_nil, map_cols, col, evalZ, List.cons_append,
    List.nil_append, List.cons.injEq] at he
  obtain ⟨hkg, hinf, hrest⟩ := he
  have hj0 : j = 0 := by
    have hkg : E c pub w j "kg" = 1 := by simpa using hkg
    rw [E_kg hwf hpre hj'] at hkg
    split at hkg <;> omega
  subst hj0
  have l1 : ((limbCols "x3" c.L).map (E c pub w 0)).length = ((limbCols "gqx" c.L).map (E c pub w r)).length := by
    simp [limbCols]
  obtain ⟨hx, hy⟩ := List.append_inj hrest l1
  exact ⟨hinf.symm, hx.symm, hy.symm⟩

theorem xcBus_sat (h : Sat (ecdsaDescriptor c) pub w) : linmemBusSat (ecdsaDescriptor c) pub w c.xcBus = true :=
  h.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **`fin` and `key` hold the same `xc`.** -/
theorem xc_bus (hwf : c.WF) (hpre : c.Pre) (h : Sat (ecdsaDescriptor c) pub w) :
    (limbCols "xc" c.L).map (F c pub w) = (limbCols "xc" c.L).map (Kr c pub w) := by
  have hm : evalEmitExpr (evalEmitColAt (d := ecdsaDescriptor c) pub w c.finTable 0) (.col "live") = Fp61.ofNat 1 :=
    mult_one.mpr (F_live hwf hpre)
  obtain ⟨pushT, hpm, hop, t', ht', r', hr', hm', he⟩ :=
    linmemBus_pop_pushed (xcBus_sat h) (popT := c.xcPop) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      c.find_fin 0 (show 0 < 2 by decide) hm
  have hcases : pushT = c.xcPush ∨ pushT = c.xcPop := by
    have : pushT ∈ c.xcBus.terms := hpm
    simpa [xcBus] using this
  rcases hcases with rfl | rfl
  · have e : t' = c.keyTable := by
      have : some c.keyTable = some t' := by rw [← ht']; exact c.find_key.symm
      injection this with this; exact this.symm
    subst e
    have hr0 : r' = 0 := by
      have hr2 : r' < 2 := hr'
      have hl : rowZ (d := ecdsaDescriptor c) pub w c.keyTable r' "live" = 1 := (mult_one (c := c)).mp hm'
      rcases (show r' = 0 ∨ r' = 1 by omega) with h0 | h1
      · exact h0
      · subst h1
        rw [pre_int hpre.keyLive1 (c.small_lt hwf (Nat.zero_le 1))] at hl
        omega
    subst hr0
    have ht := c.tuple_eq he (fun e he => mem_tuple_range F_range he) (fun e he => mem_tuple_range K_range he)
    simp only [xcPop, xcPush, map_cols] at ht
    exact ht
  · exact absurd hop (by simp [xcPop])

end ECfg

end Dsig.Emit.P256

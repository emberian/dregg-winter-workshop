import Dsig.Emit.P256.Gadgets

/-! # The modular multiplication row

`modmulDescriptor c` is one table `mm` with one row per modulus in `c.moduli`. On the row of
modulus `m` the public limb columns `a_l*`, `b_l*`, `r_l*` hold `a`, `b`, `r`, and the prover
commits the bits of a quotient `q` and of a slack `z` with

  `a · b = q · m + r`   (slot `mul`)   and   `r + z + 1 = m`   (slot `rng`)

over `ℤ`, each checked limb-wise with committed carry bits (`Gadgets.slot_sound`). The second
identity is the range check `r < m`; without it `r + m` with `q - 1` is accepted
(`falsifier_modmul_range_dropped`).

`modmul_sound`: a satisfying assignment whose public columns hold the digits of `a`, `b`, `r`
has `r = a · b mod m`.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-! ## Digits -/

/-- The `L` low base-`B` digits of `x`, least significant first. -/
def digits (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | L + 1, x => x % B :: digits B L (x / B)

def lvalN (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + B * lvalN B as

theorem lval_cast (B : Nat) : ∀ xs : List Nat, lval B (xs.map Int.ofNat) = (lvalN B xs : Nat)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, lval, lvalN, lval_cast B xs, Int.natCast_add, Int.natCast_mul]
    rfl

theorem lvalN_digits (B : Nat) : ∀ (L x : Nat), x < B ^ L → lvalN B (digits B L x) = x
  | 0, x, h => by simp at h; simp [digits, lvalN, h]
  | L + 1, x, h => by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · simp at h
      · exact hB
    have hdiv : x / B < B ^ L := by
      rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]; exact h
    simp only [digits, lvalN, lvalN_digits B L (x / B) hdiv]
    exact Nat.mod_add_div x B

theorem digits_lt (B : Nat) (hB : 0 < B) : ∀ (L x : Nat), ∀ d ∈ digits B L x, d < B
  | 0, _, d, h => by simp [digits] at h
  | L + 1, x, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.mod_lt _ hB
    · exact digits_lt B hB L _ d h

theorem digits_length (B : Nat) : ∀ (L x : Nat), (digits B L x).length = L
  | 0, _ => rfl
  | L + 1, x => by simp [digits, digits_length B L]

/-! ## Columns of a table, read on a row -/

def isPubCol (t : EmitTable) (c : String) : Bool :=
  t.columns.find? (fun k => k.name == c) == some (.pubCol c)

/-- The value of preprocessed column `c` on row `r`, when `c` is one. -/
def preVal (t : EmitTable) (r : Nat) (c : String) : Option Nat :=
  match t.columns.find? (fun k => k.name == c) with
  | some (.preprocessedValues _ vs) => some (vs[r]?.getD 0)
  | some (.preprocessedIndex _) => some r
  | _ => none

theorem evalEmitColAt_pub {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    {t : EmitTable} {c : String} (h : isPubCol t c = true) (r : Nat) :
    evalEmitColAt pub w t r c = pub t.name c r := by
  have h' := eq_of_beq h
  simp only [evalEmitColAt, h']

theorem evalEmitColAt_pre {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    {t : EmitTable} {c : String} {r v : Nat} (h : preVal t r c = some v) :
    evalEmitColAt pub w t r c = Fp61.ofNat v := by
  unfold preVal at h
  unfold evalEmitColAt
  split at h <;> simp_all

theorem rowZ_ofNat {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    {t : EmitTable} {c : String} {r v : Nat} (h : evalEmitColAt pub w t r c = Fp61.ofNat v)
    (hv : v < p61) : rowZ pub w t r c = v := by
  simp only [rowZ, h, Fp61.ofNat, Nat.mod_eq_of_lt hv]

theorem rowZ_range {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (r : Nat) (c : String) :
    0 ≤ rowZ pub w t r c ∧ rowZ pub w t r c < 2287828610704211969 :=
  ⟨rowZ_nonneg pub w t r c, rowZ_lt pub w t r c⟩

/-- Every gate of a satisfied descriptor vanishes modulo `p61` on every row of its table. -/
theorem sat_gateZ {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    (h : Sat d pub w) {g : EmitPolyGate} (hg : g ∈ d.polyGates) {t : EmitTable}
    (ht : d.tables.find? (fun t => t.name == g.table) = some t) (r : Nat) (hr : r < 1 <<< t.logRows) :
    evalZ (rowZ pub w t r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ ht (h.1 g hg) r hr

/-! ## Column and gate families -/

def limbCol (nm : String) (i : Nat) : String := s!"{nm}_l{i}"
def bitCol (nm : String) (j : Nat) : String := s!"{nm}_b{j}"
def limbCols (nm : String) (L : Nat) : List String := (List.range L).map (limbCol nm)
def bitCols (nm : String) (n : Nat) : List String := (List.range n).map (bitCol nm)

def boolGates (tbl : String) (cols : List String) : List EmitPolyGate :=
  cols.map fun c => mkBoolGate s!"bool_{c}" tbl c

/-- `nm_l*` are the limbs of the number with bits `nm_b*`. -/
def packGates (W : Nat) (tbl nm : String) (L nbits : Nat) : List EmitPolyGate :=
  (packEqs W (limbCols nm L) (bitCols nm nbits)).zipIdx.map fun (e, k) =>
    { name := s!"{nm}_p{k}", table := tbl, expr := e }

/-- Gates of a row, read over `ℤ`. -/
def GatesZ (ν : String → Int) (gs : List EmitPolyGate) : Prop :=
  ∀ g ∈ gs, evalZ ν g.expr % (p61 : Int) = 0

theorem GatesZ.left {ν : String → Int} {a b : List EmitPolyGate} (h : GatesZ ν (a ++ b)) : GatesZ ν a :=
  fun g hg => h g (List.mem_append_left _ hg)

theorem GatesZ.right {ν : String → Int} {a b : List EmitPolyGate} (h : GatesZ ν (a ++ b)) : GatesZ ν b :=
  fun g hg => h g (List.mem_append_right _ hg)

theorem bool_sound {ν : String → Int} (hν : ∀ c, 0 ≤ ν c ∧ ν c < 2287828610704211969)
    {tbl : String} {cols : List String} (h : GatesZ ν (boolGates tbl cols)) :
    ∀ c ∈ cols, ν c = 0 ∨ ν c = 1 := by
  intro c hc
  have := h (mkBoolGate s!"bool_{c}" tbl c) (List.mem_map_of_mem hc)
  exact bit_of_bool (hν c).1 (hν c).2 (by simpa [mkBoolGate, evalZ, evalZMul] using this)

/-- The limbs of a packed number are `W`-bit and recompose its bits. -/
theorem pack_sound {ν : String → Int} (hν : ∀ c, 0 ≤ ν c ∧ ν c < 2287828610704211969)
    {W : Nat} (hW : (2 : Int) ^ W < 2287828610704211969) {tbl nm : String} {L nbits : Nat}
    (hb : ∀ c ∈ bitCols nm nbits, ν c = 0 ∨ ν c = 1) (h : GatesZ ν (packGates W tbl nm L nbits)) :
    (∀ l ∈ limbCols nm L, 0 ≤ ν l ∧ ν l < 2 ^ W) ∧
    (nbits ≤ W * L → lval ((2 : Int) ^ W) ((limbCols nm L).map ν) = lval 2 ((bitCols nm nbits).map ν)) := by
  have := packEqs_sound ν W hW hν (limbCols nm L) (bitCols nm nbits) hb (by
    intro e he
    obtain ⟨j, hj⟩ := mem_zipIdx_map
      (fun (q : EmitExpr × Nat) => ({ name := s!"{nm}_p{q.2}", table := tbl, expr := q.1 } : EmitPolyGate))
      _ 0 e he
    exact h _ hj)
  simpa [limbCols, bitCols] using this

/-! ## The descriptor -/

structure MMCfg where
  cfg : LimbCfg
  /-- Limbs of `a`, `b`, `r`, `m`, `z`. -/
  L : Nat
  /-- Limbs of the quotient. -/
  Lq : Nat
  cbMul : Nat
  cbRng : Nat
  logRows : Nat
  /-- One modulus per row. -/
  moduli : List Nat

namespace MMCfg

def tbl : String := "mm"

def num (c : MMCfg) (nm : String) (L : Nat) : PX := .num (limbCols nm L) (c.cfg.B - 1)

def mulSlot (c : MMCfg) : Slot :=
  { name := "mul"
    lhs := .mul (c.num "a" c.L) (c.num "b" c.L)
    rhs := .add (.mul (c.num "q" c.Lq) (c.num "m" c.L)) (c.num "r" c.L)
    cb := c.cbMul }

def rngSlot (c : MMCfg) : Slot :=
  { name := "rng"
    lhs := .add (.add (c.num "r" c.L) (c.num "z" c.L)) (.const [1])
    rhs := c.num "m" c.L
    cb := c.cbRng }

def qBits (c : MMCfg) : Nat := c.cfg.W * c.Lq
def zBits (c : MMCfg) : Nat := c.cfg.W * c.L

def bitColumns (c : MMCfg) : List String :=
  bitCols "q" c.qBits ++ bitCols "z" c.zBits ++
  slotCarryCols c.cfg c.mulSlot ++ slotCarryCols c.cfg c.rngSlot

def columns (c : MMCfg) : List EmitColumn :=
  (List.range c.L).map (fun i =>
    .preprocessedValues (limbCol "m" i) (c.moduli.map fun m => (digits c.cfg.B c.L m).getD i 0)) ++
  (limbCols "a" c.L ++ limbCols "b" c.L ++ limbCols "r" c.L).map .pubCol ++
  (limbCols "q" c.Lq ++ limbCols "z" c.L ++ c.bitColumns).map .committed

def table (c : MMCfg) : EmitTable := { name := tbl, logRows := c.logRows, columns := c.columns }

def rangeGates (c : MMCfg) : List EmitPolyGate :=
  packGates c.cfg.W tbl "z" c.L c.zBits ++ slotGates c.cfg tbl c.rngSlot

def coreGates (c : MMCfg) : List EmitPolyGate :=
  boolGates tbl c.bitColumns ++ (packGates c.cfg.W tbl "q" c.Lq c.qBits ++ slotGates c.cfg tbl c.mulSlot)

def gates (c : MMCfg) : List EmitPolyGate := c.coreGates ++ c.rangeGates

end MMCfg

def modmulDescriptor (c : MMCfg) : CanonicalDescriptor :=
  { tables := [c.table], polyGates := c.gates, logupPulls := [], linmemBuses := [], beforeBounds := [],
    keccakCalls := [] }

/-- `modmulDescriptor` without the range check `r + z + 1 = m`. -/
def modmulNoRangeDescriptor (c : MMCfg) : CanonicalDescriptor :=
  { modmulDescriptor c with polyGates := c.coreGates }

/-! ## Soundness of a row -/

theorem num_ok {ν : String → Int} {B : Nat} {cols : List String} {xs : List Int}
    (h : cols.map ν = xs) (hb : Bd ((B - 1 : Nat) : Int) xs) : (PX.num cols (B - 1)).Ok ν :=
  fun _ hc => hb _ (h ▸ List.mem_map_of_mem hc)

theorem lt_pow_le_pred {W : Nat} {x : Int} (h : x < (2 : Int) ^ W) : x ≤ ((2 ^ W - 1 : Nat) : Int) := by
  have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have h2 : (2 : Int) ^ W = ((2 ^ W : Nat) : Int) := by norm_cast
  omega

/-- The integer content of a satisfied `mm` row. -/
theorem MMCfg.row_sound (c : MMCfg) (ν : String → Int)
    (hν : ∀ k, 0 ≤ ν k ∧ ν k < 2287828610704211969)
    (hW : (2 : Int) ^ c.cfg.W < 2287828610704211969)
    (hfm : slotFits c.cfg c.mulSlot = true) (hfr : slotFits c.cfg c.rngSlot = true)
    (hg : GatesZ ν c.gates) {aL bL rL mL : List Int}
    (ha : (limbCols "a" c.L).map ν = aL) (hb : (limbCols "b" c.L).map ν = bL)
    (hr : (limbCols "r" c.L).map ν = rL) (hm : (limbCols "m" c.L).map ν = mL)
    (hab : Bd ((c.cfg.B - 1 : Nat) : Int) aL) (hbb : Bd ((c.cfg.B - 1 : Nat) : Int) bL)
    (hrb : Bd ((c.cfg.B - 1 : Nat) : Int) rL) (hmb : Bd ((c.cfg.B - 1 : Nat) : Int) mL) :
    ∃ q : Int, 0 ≤ q ∧ lval c.cfg.B aL * lval c.cfg.B bL = q * lval c.cfg.B mL + lval c.cfg.B rL ∧
      lval c.cfg.B rL < lval c.cfg.B mL := by
  have hcore : GatesZ ν c.coreGates := hg.left
  have hrange : GatesZ ν c.rangeGates := hg.right
  have hbits := bool_sound hν hcore.left
  have hB0 : (0 : Int) ≤ (c.cfg.B : Int) := Int.natCast_nonneg _
  have hq := pack_sound hν hW (nm := "q") (L := c.Lq) (nbits := c.qBits)
    (fun x hx => hbits x (by simp only [MMCfg.bitColumns, List.mem_append]; exact .inl (.inl (.inl hx))))
    hcore.right.left
  have hz := pack_sound hν hW (nm := "z") (L := c.L) (nbits := c.zBits)
    (fun x hx => hbits x (by simp only [MMCfg.bitColumns, List.mem_append]; exact .inl (.inl (.inr hx))))
    hrange.left
  have hqok : (c.num "q" c.Lq).Ok ν := fun x hx => ⟨(hq.1 x hx).1, lt_pow_le_pred (hq.1 x hx).2⟩
  have hzok : (c.num "z" c.L).Ok ν := fun x hx => ⟨(hz.1 x hx).1, lt_pow_le_pred (hz.1 x hx).2⟩
  have haok : (c.num "a" c.L).Ok ν := num_ok ha hab
  have hbok : (c.num "b" c.L).Ok ν := num_ok hb hbb
  have hrok : (c.num "r" c.L).Ok ν := num_ok hr hrb
  have hmok : (c.num "m" c.L).Ok ν := num_ok hm hmb
  have h1 := slot_sound c.cfg c.mulSlot MMCfg.tbl ν hfm ⟨haok, hbok⟩ ⟨⟨hqok, hmok⟩, hrok⟩
    (fun x hx => bit_digit (hbits x (by simp only [MMCfg.bitColumns, List.mem_append]; exact .inl (.inr hx))))
    hcore.right.right
  have h2 := slot_sound c.cfg c.rngSlot MMCfg.tbl ν hfr ⟨⟨hrok, hzok⟩, trivial⟩ hmok
    (fun x hx => bit_digit (hbits x (by simp only [MMCfg.bitColumns, List.mem_append]; exact .inr hx)))
    hrange.right
  simp only [MMCfg.mulSlot, MMCfg.rngSlot, MMCfg.num, PX.ev, lval_ladd, lval_lmul, ha, hb, hr, hm,
    List.map_cons, List.map_nil, lval] at h1 h2
  have hq0 := (lval_bd (c := ((c.cfg.B - 1 : Nat) : Int)) hB0 _ (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hqok k hk : Bd _ ((limbCols "q" c.Lq).map ν))).1
  have hz0 := (lval_bd (c := ((c.cfg.B - 1 : Nat) : Int)) hB0 _ (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hzok k hk : Bd _ ((limbCols "z" c.L).map ν))).1
  refine ⟨_, hq0, h1, ?_⟩
  have e : (Int.ofNat 1 + (c.cfg.B : Int) * 0) = 1 := by simp
  rw [e] at h2
  omega

/-! ## Soundness of the descriptor -/

/-- The public limb columns `nm_l*` of `tbl` hold the base-`B` digits of `x` on row `row`. -/
def PubNum (pub : TableAssignment) (tbl nm : String) (B L row x : Nat) : Prop :=
  (limbCols nm L).map (fun c => pub tbl c row) = (digits B L x).map Fp61.ofNat

theorem pub_rowZ {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d) {t : EmitTable}
    (row : Nat) : ∀ {cols : List String} {ds : List Nat}, (∀ c ∈ cols, isPubCol t c = true) →
      cols.map (fun c => pub t.name c row) = ds.map Fp61.ofNat → (∀ x ∈ ds, x < p61) →
      cols.map (rowZ pub w t row) = ds.map Int.ofNat
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | c :: cols, x :: ds, hp, h, hd => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    refine ⟨?_, pub_rowZ pub w row (fun k hk => hp k (List.mem_cons_of_mem _ hk)) h.2
      (fun k hk => hd k (List.mem_cons_of_mem _ hk))⟩
    exact rowZ_ofNat pub w (by rw [evalEmitColAt_pub pub w (hp c List.mem_cons_self), h.1])
      (hd x List.mem_cons_self)

theorem pre_rowZ {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d) {t : EmitTable}
    (row : Nat) : ∀ {cols : List String} {ds : List Nat},
      cols.map (preVal t row) = ds.map some → (∀ x ∈ ds, x < p61) →
      cols.map (rowZ pub w t row) = ds.map Int.ofNat
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | c :: cols, x :: ds, h, hd => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨rowZ_ofNat pub w (evalEmitColAt_pre pub w h.1) (hd x List.mem_cons_self),
      pre_rowZ pub w row h.2 (fun k hk => hd k (List.mem_cons_of_mem _ hk))⟩

theorem digits_bd {B : Nat} (hB : 0 < B) (L x : Nat) :
    Bd ((B - 1 : Nat) : Int) ((digits B L x).map Int.ofNat) := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have := digits_lt B hB L x k hk
  exact ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr (by omega)⟩

theorem MMCfg.gates_table (c : MMCfg) : ∀ g ∈ c.gates, g.table = MMCfg.tbl := by
  intro g hg
  simp only [MMCfg.gates, MMCfg.coreGates, MMCfg.rangeGates, boolGates, packGates, slotGates,
    List.mem_append, List.mem_map] at hg
  rcases hg with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- The side conditions of `MMCfg.sound`; a closed check for a concrete configuration. -/
def MMCfg.wellFormed (c : MMCfg) : Bool :=
  decide (c.cfg.B < p61) && slotFits c.cfg c.mulSlot && slotFits c.cfg c.rngSlot &&
  (limbCols "a" c.L ++ limbCols "b" c.L ++ limbCols "r" c.L).all (isPubCol c.table) &&
  (List.range (1 <<< c.logRows)).all fun row =>
    decide (c.moduli.getD row 0 < c.cfg.B ^ c.L) &&
    (limbCols "m" c.L).map (preVal c.table row) == (digits c.cfg.B c.L (c.moduli.getD row 0)).map some

/-- A satisfying assignment of `modmulDescriptor c` whose public columns on a row hold `a`, `b`
and `r` has `r = a · b mod m` for that row's modulus `m`. -/
theorem MMCfg.sound (c : MMCfg) (hwf : c.wellFormed = true) (pub w : TableAssignment)
    (h : Sat (modmulDescriptor c) pub w) (row : Nat) (hrow : row < 1 <<< c.logRows) (a b r : Nat)
    (ha : a < c.cfg.B ^ c.L) (hb : b < c.cfg.B ^ c.L) (hr : r < c.cfg.B ^ c.L)
    (hpa : PubNum pub MMCfg.tbl "a" c.cfg.B c.L row a) (hpb : PubNum pub MMCfg.tbl "b" c.cfg.B c.L row b)
    (hpr : PubNum pub MMCfg.tbl "r" c.cfg.B c.L row r) :
    r = a * b % c.moduli.getD row 0 := by
  unfold MMCfg.wellFormed at hwf
  obtain ⟨hwf, hpre⟩ := Bool.and_eq_true_iff.mp hwf
  obtain ⟨hwf, hpub⟩ := Bool.and_eq_true_iff.mp hwf
  obtain ⟨hwf, hfr⟩ := Bool.and_eq_true_iff.mp hwf
  obtain ⟨hBp, hfm⟩ := Bool.and_eq_true_iff.mp hwf
  have hBp : c.cfg.B < p61 := of_decide_eq_true hBp
  have hpub : ∀ k ∈ limbCols "a" c.L ++ limbCols "b" c.L ++ limbCols "r" c.L, isPubCol c.table k = true :=
    List.all_eq_true.mp hpub
  obtain ⟨hm, hpre⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hpre row (List.mem_range.mpr hrow))
  have hm : c.moduli.getD row 0 < c.cfg.B ^ c.L := of_decide_eq_true hm
  have hpre := eq_of_beq hpre
  have hB : 0 < c.cfg.B := Nat.two_pow_pos _
  have hW : (2 : Int) ^ c.cfg.W < 2287828610704211969 := by
    have : c.cfg.B < 2287828610704211969 := hBp
    unfold LimbCfg.B at this
    have h2 : ((2 ^ c.cfg.W : Nat) : Int) < ((2287828610704211969 : Nat) : Int) := Int.ofNat_lt.mpr this
    rw [Int.natCast_pow] at h2
    exact h2
  have hdl : ∀ x, ∀ k ∈ digits c.cfg.B c.L x, k < p61 :=
    fun x k hk => Nat.lt_trans (digits_lt _ hB _ _ k hk) hBp
  have ht : (modmulDescriptor c).tables.find? (fun t => t.name == MMCfg.tbl) = some c.table := by
    exact List.find?_cons_of_pos (l := []) (by simp [MMCfg.table])
  have hg : GatesZ (rowZ pub w c.table row) c.gates := fun g hg =>
    sat_gateZ h hg (by rw [c.gates_table g hg]; exact ht) row hrow
  obtain ⟨q, hq0, hmul, hlt⟩ := c.row_sound _ (rowZ_range pub w c.table row) hW hfm hfr hg
    (pub_rowZ pub w row (fun k hk => hpub k (by simp only [List.mem_append]; exact .inl (.inl hk))) hpa (hdl a))
    (pub_rowZ pub w row (fun k hk => hpub k (by simp only [List.mem_append]; exact .inl (.inr hk))) hpb (hdl b))
    (pub_rowZ pub w row (fun k hk => hpub k (by simp only [List.mem_append]; exact .inr hk)) hpr (hdl r))
    (pre_rowZ pub w row hpre (hdl _))
    (digits_bd hB _ _) (digits_bd hB _ _) (digits_bd hB _ _) (digits_bd hB _ _)
  rw [lval_cast, lval_cast, lval_cast, lval_cast, lvalN_digits _ _ _ ha, lvalN_digits _ _ _ hb,
    lvalN_digits _ _ _ hr, lvalN_digits _ _ _ hm] at hmul
  rw [lval_cast, lval_cast, lvalN_digits _ _ _ hr, lvalN_digits _ _ _ hm] at hlt
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
  have hmulN : a * b = k * c.moduli.getD row 0 + r := by exact_mod_cast hmul
  have hltN : r < c.moduli.getD row 0 := by exact_mod_cast hlt
  rw [hmulN, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltN]

/-! ## P-256 instance -/

/-- The P-256 base field prime. -/
def p256P : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
/-- The order of the P-256 group. -/
def p256N : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- 13-bit limbs, carries every 3 limbs. -/
def cfg13 : LimbCfg := { W := 13, g := 3 }

/-- Row 0 multiplies modulo `p`, row 1 modulo `n`; operands are 20 limbs (260 bits). -/
def p256ModmulCfg : MMCfg :=
  { cfg := cfg13, L := 20, Lq := 21, cbMul := 19, cbRng := 2, logRows := 1, moduli := [p256P, p256N] }

def p256ModmulDescriptor : CanonicalDescriptor := modmulDescriptor p256ModmulCfg

#guard (validateDescriptor p256ModmulDescriptor).isOk

theorem p256ModmulCfg_wellFormed : p256ModmulCfg.wellFormed = true := by decide +kernel

set_option exponentiation.threshold 300 in
/-- `p256_modmul`: `r = a · b mod p` on row 0 and `mod n` on row 1, for 260-bit `a`, `b`. -/
theorem p256Modmul_sound (pub w : TableAssignment) (h : Sat p256ModmulDescriptor pub w)
    (row : Nat) (hrow : row < 2) (a b r : Nat) (ha : a < 2 ^ 260) (hb : b < 2 ^ 260) (hr : r < 2 ^ 260)
    (hpa : PubNum pub "mm" "a" 8192 20 row a) (hpb : PubNum pub "mm" "b" 8192 20 row b)
    (hpr : PubNum pub "mm" "r" 8192 20 row r) :
    r = a * b % [p256P, p256N].getD row 0 :=
  p256ModmulCfg.sound p256ModmulCfg_wellFormed pub w h row hrow a b r ha hb hr hpa hpb hpr

/-- Read a public limb from the receiver's two-row modular multiplication statement.
Each row selects its own operands and result. -/
private def parseLimb (col : String) : String × Nat :=
  let names := ["a", "b", "r"].flatMap fun nm => (List.range 20).map fun i => (nm, i)
  (names.find? fun p => limbCol p.1 p.2 == col).getD ("", 0)

def modmulColumns (a b r : Nat → Nat) : TableAssignment := fun tbl col row =>
  let k := parseLimb col
  let x := if k.1 = "a" then a row else if k.1 = "b" then b row else if k.1 = "r" then r row else 0
  if tbl = "mm" then Fp61.ofNat ((digits 8192 20 x).getD k.2 0) else Fp61.zero

set_option maxRecDepth 4096 in
private theorem parseLimb_ok : ∀ i : Fin 20,
    parseLimb (limbCol "a" i.val) = ("a", i.val) ∧
    parseLimb (limbCol "b" i.val) = ("b", i.val) ∧
    parseLimb (limbCol "r" i.val) = ("r", i.val) := by decide +kernel

private theorem pubNum_of_limbs {pub : TableAssignment} {row x : Nat} {nm : String}
    (h : ∀ i < 20, pub "mm" (limbCol nm i) row = Fp61.ofNat ((digits 8192 20 x).getD i 0)) :
    PubNum pub "mm" nm 8192 20 row x := by
  unfold PubNum limbCols
  apply List.ext_getElem (by simp [digits_length])
  intro i hi hi'
  have hit : i < 20 := by simpa using hi
  have hd : i < (digits 8192 20 x).length := by rw [digits_length]; exact hit
  simpa [List.getD_eq_getElem?_getD, hd] using h i hit

theorem modmulColumns_encoded (a b r : Nat → Nat) (row : Nat) :
    PubNum (modmulColumns a b r) "mm" "a" 8192 20 row (a row) ∧
    PubNum (modmulColumns a b r) "mm" "b" 8192 20 row (b row) ∧
    PubNum (modmulColumns a b r) "mm" "r" 8192 20 row (r row) := by
  refine ⟨pubNum_of_limbs ?_, pubNum_of_limbs ?_, pubNum_of_limbs ?_⟩
  · intro i hi
    have hp : parseLimb (limbCol "a" i) = ("a", i) := (parseLimb_ok ⟨i, hi⟩).1
    simp [modmulColumns, hp]
  · intro i hi
    have hp : parseLimb (limbCol "b" i) = ("b", i) := (parseLimb_ok ⟨i, hi⟩).2.1
    simp [modmulColumns, hp]
  · intro i hi
    have hp : parseLimb (limbCol "r" i) = ("r", i) := (parseLimb_ok ⟨i, hi⟩).2.2
    simp [modmulColumns, hp]

set_option exponentiation.threshold 300 in
theorem modmulColumns_sound (a b r : Nat → Nat) (w : TableAssignment)
    (h : Sat p256ModmulDescriptor (modmulColumns a b r) w) (row : Nat) (hrow : row < 2)
    (ha : a row < 2 ^ 260) (hb : b row < 2 ^ 260) (hr : r row < 2 ^ 260) :
    r row = a row * b row % [p256P, p256N].getD row 0 := by
  obtain ⟨pa, pb, pr⟩ := modmulColumns_encoded a b r row
  exact p256Modmul_sound _ w h row hrow _ _ _ ha hb hr pa pb pr

/-! ## Falsifiers, on 4-bit operands modulo 13 and 11 -/

def toyModmulCfg : MMCfg :=
  { cfg := { W := 2, g := 2 }, L := 2, Lq := 2, cbMul := 4, cbRng := 2, logRows := 1, moduli := [13, 11] }

/-- Columns `(name, row 0, row 1)`; every other cell is `0`. -/
def assignOf (cells : List (String × Nat × Nat)) : TableAssignment := fun _ col r =>
  match cells.find? (fun e => e.1 == col) with
  | some (_, v0, v1) => Fp61.ofNat (if r = 0 then v0 else v1)
  | none => Fp61.ofNat 0

/-- Row 0 claims `3 · 9 mod 13 = 14`; row 1 claims `0 · 0 mod 11 = 0`. -/
def forgedRangePub : TableAssignment :=
  assignOf [("a_l0", 3, 0), ("b_l0", 1, 0), ("b_l1", 2, 0), ("r_l0", 2, 0), ("r_l1", 3, 0)]

/-- `27 = 1 · 13 + 14`: the quotient is one less and the remainder is `r + m`. -/
def forgedRangeWit : TableAssignment :=
  assignOf [("q_l0", 1, 0), ("q_b0", 1, 0), ("mul_c0_3", 1, 1)]

/-- Without `r + z + 1 = m` the remainder `r + m` with quotient `q - 1` is accepted; the full
descriptor rejects it (and by `MMCfg.sound` every assignment with these public columns). -/
theorem falsifier_modmul_range_dropped :
    Sat (modmulNoRangeDescriptor toyModmulCfg) forgedRangePub forgedRangeWit ∧
      ¬ Sat (modmulDescriptor toyModmulCfg) forgedRangePub forgedRangeWit ∧
      3 * 9 % 13 ≠ 14 :=
  ⟨by decide +kernel, by decide +kernel, by decide⟩

/-- `modmulDescriptor` without the booleanity gates. -/
def modmulNoBoolDescriptor (c : MMCfg) : CanonicalDescriptor :=
  { modmulDescriptor c with
    polyGates := packGates c.cfg.W MMCfg.tbl "q" c.Lq c.qBits ++ slotGates c.cfg MMCfg.tbl c.mulSlot ++
      c.rangeGates }

/-- Row 0 claims `3 · 9 mod 13 = 2`. -/
def forgedBoolPub : TableAssignment :=
  assignOf [("a_l0", 3, 0), ("b_l0", 1, 0), ("b_l1", 2, 0), ("r_l0", 2, 0)]

/-- The "bit" `q_b0` is the field element `25 / 13`, so `q · 13 + 2 = 27` holds in `Fp61` only. -/
def forgedBoolWit : TableAssignment :=
  assignOf [("q_l0", 1759868162080163055, 0), ("q_b0", 1759868162080163055, 0), ("mul_c0_3", 1, 1),
    ("z_l0", 2, 2), ("z_l1", 2, 2), ("z_b1", 1, 1), ("z_b3", 1, 1)]

/-- Without booleanity a quotient "bit" is any field element and a false product is accepted. -/
theorem falsifier_modmul_bool_dropped :
    Sat (modmulNoBoolDescriptor toyModmulCfg) forgedBoolPub forgedBoolWit ∧
      ¬ Sat (modmulDescriptor toyModmulCfg) forgedBoolPub forgedBoolWit ∧
      3 * 9 % 13 ≠ 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide⟩

end Dsig.Emit.P256

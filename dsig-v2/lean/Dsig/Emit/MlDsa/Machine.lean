import Dsig.Ir.IntReflect
import Dsig.Ir.LogUpBridge
import Dsig.Emit.MlDsa.Spec

/-! # The mod-`q` row machine

One table `m` in which every row holds a 23-bit value `[v]` and is one of:

* a **free** row: `[v]` is any 23-bit number (a witness input);
* a **fixed** row (`fx`): `[v] = kc`, a preprocessed constant;
* a **computed** row (`op`): `[v] + q [k] = x + (zp + sa · pub + sc · u) · y`, where
  `x`, `y`, `u` are the values of the rows `ax`, `ay`, `au` (read through LogUp pulls against the
  row index, so no committed value chooses what is read), `zp` is a preprocessed multiplier,
  `pub` a public one and `[k]` a 24-bit quotient. With `ex` the quotient is zero and the row is
  an exact integer equation; with `zr` the value is zero and the row asserts
  `x + m · y ≡ 0 (mod q)`.

Which row is which, and every address, is a preprocessed column given by a program
`prog : Nat → MemRow`. All quantities are below `2^49 < p61`, so the gate is an equation over `ℕ`
(`mem_op`).
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-! ## Bit packing -/

/-- `2^s c_0, 2^(s+1) c_1, ...` for bit columns `c_0, c_1, ...`. -/
def packFrom : Nat → List String → List EmitExpr
  | _, [] => []
  | s, c :: cs => .mul [.const (2 ^ s), .col c] :: packFrom (s + 1) cs

/-- `Σ 2^j c_j`. -/
def packL (cs : List String) : EmitExpr := .add (packFrom 0 cs)

theorem packFrom_bounds (e : String → Int) : ∀ (cs : List String) (s : Nat),
    (∀ c ∈ cs, e c = 0 ∨ e c = 1) →
    0 ≤ evalZAdd e (packFrom s cs) ∧
      evalZAdd e (packFrom s cs) + ((2 ^ s : Nat) : Int) ≤ ((2 ^ (s + cs.length) : Nat) : Int)
  | [], s, _ => by simp [packFrom, evalZAdd]
  | c :: cs, s, h => by
    have ih := packFrom_bounds e cs (s + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc := h c (List.mem_cons_self ..)
    have e1 : s + (c :: cs).length = s + 1 + cs.length := by simp only [List.length_cons]; omega
    have e2 : (2 ^ (s + 1) : Nat) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [e1]
    rw [e2] at ih
    simp only [packFrom, evalZAdd, evalZ, evalZMul, Int.mul_one]
    rcases hc with hc | hc <;> rw [hc] <;> omega

theorem packL_bounds (e : String → Int) (cs : List String) (h : ∀ c ∈ cs, e c = 0 ∨ e c = 1) :
    0 ≤ evalZ e (packL cs) ∧ evalZ e (packL cs) < ((2 ^ cs.length : Nat) : Int) := by
  have := packFrom_bounds e cs 0 h
  simp only [Nat.pow_zero, Nat.zero_add] at this
  simp only [packL, evalZ]
  omega

/-! ## The table -/

structure MemRow where
  op : Nat := 0
  fx : Nat := 0
  ex : Nat := 0
  zr : Nat := 0
  sa : Nat := 0
  sc : Nat := 0
  ax : Nat := 0
  ay : Nat := 0
  au : Nat := 0
  zp : Nat := 0
  kc : Nat := 0
  deriving Repr, DecidableEq

def vBits : List String := ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10",
  "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22"]

def kBits : List String := ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7", "k8", "k9", "k10",
  "k11", "k12", "k13", "k14", "k15", "k16", "k17", "k18", "k19", "k20", "k21", "k22", "k23"]

def memBitCols : List String := vBits ++ kBits

/-- `x`, `y`, `u`: the values read by a computed row. `mx`, `my`, `mu`: multiplicities of those
    reads. `m1`, `m2`, `m3`: multiplicities for reads of `(i, [v])` from other tables. -/
def memValueCols : List String := ["x", "y", "u", "mx", "my", "mu", "m1", "m2", "m3"]

def memCommitted : List EmitColumn := (memValueCols ++ memBitCols).map .committed

def memPre (T : Nat) (prog : Nat → MemRow) (f : MemRow → Nat) : List Nat :=
  (List.range T).map fun r => f (prog r)

def memPreCols (T : Nat) (prog : Nat → MemRow) : List EmitColumn :=
  [.pubCol "pub", .preprocessedIndex "i",
   .preprocessedValues "op" (memPre T prog (·.op)),
   .preprocessedValues "fx" (memPre T prog (·.fx)),
   .preprocessedValues "ex" (memPre T prog (·.ex)),
   .preprocessedValues "zr" (memPre T prog (·.zr)),
   .preprocessedValues "sa" (memPre T prog (·.sa)),
   .preprocessedValues "sc" (memPre T prog (·.sc)),
   .preprocessedValues "ax" (memPre T prog (·.ax)),
   .preprocessedValues "ay" (memPre T prog (·.ay)),
   .preprocessedValues "au" (memPre T prog (·.au)),
   .preprocessedValues "zp" (memPre T prog (·.zp)),
   .preprocessedValues "kc" (memPre T prog (·.kc))]

def memTable (L : Nat) (prog : Nat → MemRow) : EmitTable :=
  { name := "m", logRows := L, columns := memCommitted ++ memPreCols (1 <<< L) prog }

def valE : EmitExpr := packL vBits
def quoE : EmitExpr := packL kBits

/-- `op · ([v] + q [k] - x - (zp + sa · pub + sc · u) · y) = 0`. -/
def opGate : EmitPolyGate :=
  { name := "m_op", table := "m",
    expr := .mul [.col "op", .sub (.add [valE, .mul [.const q, quoE]])
      (.add [.col "x", .mul [.add [.col "zp", .mul [.col "sa", .col "pub"],
        .mul [.col "sc", .col "u"]], .col "y"]])] }

def fxGate : EmitPolyGate :=
  { name := "m_fx", table := "m", expr := .mul [.col "fx", .sub valE (.col "kc")] }

def exGate : EmitPolyGate := { name := "m_ex", table := "m", expr := .mul [.col "ex", quoE] }

def zrGate : EmitPolyGate := { name := "m_zr", table := "m", expr := .mul [.col "zr", valE] }

def memBoolGates : List EmitPolyGate := memBitCols.map fun c => mkBoolGate ("mb_" ++ c) "m" c

def memGates : List EmitPolyGate := memBoolGates ++ [opGate, fxGate, exGate, zrGate]

/-- Rows selected by `sel` read `(addr, val)` from `(i, [v])`. -/
def memPull (name sel mult addr val : String) : EmitLogUpPull :=
  { name := name, source := "m", target := "m", selector := .col sel, multiplicity := mult,
    sourceTuple := [.col addr, .col val], targetTuple := [.col "i", valE] }

def pullX : EmitLogUpPull := memPull "m_x" "op" "mx" "ax" "x"
def pullY : EmitLogUpPull := memPull "m_y" "op" "my" "ay" "y"
def pullU : EmitLogUpPull := memPull "m_u" "sc" "mu" "au" "u"

def memPulls : List EmitLogUpPull := [pullX, pullY, pullU]

/-- The machine alone, as a descriptor. -/
def memDescriptor (L : Nat) (prog : Nat → MemRow) : CanonicalDescriptor :=
  { tables := [memTable L prog], polyGates := memGates, logupPulls := memPulls,
    linmemBuses := [], beforeBounds := [], keccakCalls := [] }

/-! ## Program well-formedness -/

structure MemRowWf (T : Nat) (row : MemRow) : Prop where
  op : row.op ≤ 1
  fx : row.fx ≤ 1
  ex : row.ex ≤ 1
  zr : row.zr ≤ 1
  sa : row.sa ≤ 1
  sc : row.sc ≤ 1
  ax : row.ax < T
  ay : row.ay < T
  au : row.au < T
  zp : row.zp < 2 ^ 23
  kc : row.kc < 2 ^ 23

instance (T : Nat) (row : MemRow) : Decidable (MemRowWf T row) :=
  decidable_of_iff (row.op ≤ 1 ∧ row.fx ≤ 1 ∧ row.ex ≤ 1 ∧ row.zr ≤ 1 ∧ row.sa ≤ 1 ∧ row.sc ≤ 1 ∧
      row.ax < T ∧ row.ay < T ∧ row.au < T ∧ row.zp < 2 ^ 23 ∧ row.kc < 2 ^ 23)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

/-! ## Row facts of a satisfying assignment -/

section Sound

variable {d : CanonicalDescriptor} {pub wit : TableAssignment} {L : Nat} {prog : Nat → MemRow}

/-- The integer environment of row `r` of `m`. -/
abbrev menv (d : CanonicalDescriptor) (pub wit : TableAssignment) (L : Nat) (prog : Nat → MemRow)
    (r : Nat) : String → Int :=
  rowZ (d := d) pub wit (memTable L prog) r

/-- The value `[v]` of row `r`. -/
def memVal (d : CanonicalDescriptor) (pub wit : TableAssignment) (L : Nat) (prog : Nat → MemRow)
    (r : Nat) : Nat :=
  (evalZ (menv d pub wit L prog r) valE).toNat

/-- The public multiplier of row `r`. -/
def memPub (pub : TableAssignment) (r : Nat) : Nat := (pub "m" "pub" r).val

theorem shift_lt_p61 {L : Nat} (hL : L ≤ 24) : (1 <<< L) < p61 := by
  have h1 : 1 <<< L ≤ 2 ^ 24 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_le_pow_right (by decide) hL
  have h2 : 2 ^ 24 < p61 := by decide
  omega

theorem find_committed {c : String} (hc : c ∈ memValueCols ++ memBitCols) :
    (memTable L prog).columns.find? (fun x => x.name == c) = some (.committed c) := by
  have hall : ((memValueCols ++ memBitCols).all fun c =>
      memCommitted.find? (fun x => x.name == c) == some (.committed c)) = true := by decide
  have h := eq_of_beq (List.all_eq_true.mp hall c hc)
  simp only [memTable, List.find?_append, h, Option.some_or]

theorem col_committed (r : Nat) {c : String} (hc : c ∈ memValueCols ++ memBitCols) :
    evalEmitColAt (d := d) pub wit (memTable L prog) r c = wit "m" c r := by
  unfold evalEmitColAt
  rw [find_committed hc]
  rfl

theorem col_pre (r : Nat) (hr : r < 1 <<< L) {c : String} {f : MemRow → Nat}
    (h : (memTable L prog).columns.find? (fun x => x.name == c) =
      some (.preprocessedValues c (memPre (1 <<< L) prog f))) :
    evalEmitColAt (d := d) pub wit (memTable L prog) r c = Fp61.ofNat (f (prog r)) := by
  unfold evalEmitColAt
  rw [h]
  simp [memPre, hr]

theorem menv_pre (r : Nat) (hr : r < 1 <<< L) {c : String} {f : MemRow → Nat}
    (h : (memTable L prog).columns.find? (fun x => x.name == c) =
      some (.preprocessedValues c (memPre (1 <<< L) prog f)))
    (hlt : f (prog r) < 2 ^ 24) : menv d pub wit L prog r c = (f (prog r) : Int) := by
  have h24 : 2 ^ 24 < p61 := by decide
  simp only [menv, rowZ, col_pre r hr h, Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt h24)]

theorem find_op : (memTable L prog).columns.find? (fun x => x.name == "op") =
    some (.preprocessedValues "op" (memPre (1 <<< L) prog (·.op))) := rfl
theorem find_fx : (memTable L prog).columns.find? (fun x => x.name == "fx") =
    some (.preprocessedValues "fx" (memPre (1 <<< L) prog (·.fx))) := rfl
theorem find_ex : (memTable L prog).columns.find? (fun x => x.name == "ex") =
    some (.preprocessedValues "ex" (memPre (1 <<< L) prog (·.ex))) := rfl
theorem find_zr : (memTable L prog).columns.find? (fun x => x.name == "zr") =
    some (.preprocessedValues "zr" (memPre (1 <<< L) prog (·.zr))) := rfl
theorem find_sa : (memTable L prog).columns.find? (fun x => x.name == "sa") =
    some (.preprocessedValues "sa" (memPre (1 <<< L) prog (·.sa))) := rfl
theorem find_sc : (memTable L prog).columns.find? (fun x => x.name == "sc") =
    some (.preprocessedValues "sc" (memPre (1 <<< L) prog (·.sc))) := rfl
theorem find_ax : (memTable L prog).columns.find? (fun x => x.name == "ax") =
    some (.preprocessedValues "ax" (memPre (1 <<< L) prog (·.ax))) := rfl
theorem find_ay : (memTable L prog).columns.find? (fun x => x.name == "ay") =
    some (.preprocessedValues "ay" (memPre (1 <<< L) prog (·.ay))) := rfl
theorem find_au : (memTable L prog).columns.find? (fun x => x.name == "au") =
    some (.preprocessedValues "au" (memPre (1 <<< L) prog (·.au))) := rfl
theorem find_zp : (memTable L prog).columns.find? (fun x => x.name == "zp") =
    some (.preprocessedValues "zp" (memPre (1 <<< L) prog (·.zp))) := rfl
theorem find_kc : (memTable L prog).columns.find? (fun x => x.name == "kc") =
    some (.preprocessedValues "kc" (memPre (1 <<< L) prog (·.kc))) := rfl

theorem menv_i (r : Nat) (hr : r < 1 <<< L) (hL : L ≤ 24) :
    menv d pub wit L prog r "i" = (r : Int) := by
  have h : evalEmitColAt (d := d) pub wit (memTable L prog) r "i" = Fp61.ofNat r := rfl
  simp only [menv, rowZ, h, Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hr (shift_lt_p61 hL))]

theorem menv_pub (r : Nat) : menv d pub wit L prog r "pub" = (memPub pub r : Int) := rfl

/-- The hypotheses under which a descriptor contains the machine. -/
structure HasMem (d : CanonicalDescriptor) (L : Nat) (prog : Nat → MemRow) : Prop where
  find : d.tables.find? (fun t => t.name == "m") = some (memTable L prog)
  gates : ∀ g ∈ memGates, g ∈ d.polyGates
  pulls : ∀ p ∈ memPulls, p ∈ d.logupPulls
  logRows : L ≤ 24

theorem memDescriptor_hasMem (L : Nat) (prog : Nat → MemRow) (hL : L ≤ 24) :
    HasMem (memDescriptor L prog) L prog :=
  ⟨rfl, fun _ h => h, fun _ h => h, hL⟩

variable (hm : HasMem d L prog) (hsat : Sat d pub wit)
include hm hsat

theorem mem_gate {g : EmitPolyGate} (hg : g ∈ memGates) (ht : g.table = "m") (r : Nat)
    (hr : r < 1 <<< L) : evalZ (menv d pub wit L prog r) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := memTable L prog) (by rw [ht]; exact hm.find) (hsat.1 g (hm.gates g hg)) r hr

theorem mem_bit {c : String} (hc : c ∈ memBitCols) (r : Nat) (hr : r < 1 <<< L) :
    menv d pub wit L prog r c = 0 ∨ menv d pub wit L prog r c = 1 := by
  have hg : mkBoolGate ("mb_" ++ c) "m" c ∈ memGates :=
    List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (mem_gate hm hsat hg rfl r hr)

theorem val_bounds (r : Nat) (hr : r < 1 <<< L) :
    0 ≤ evalZ (menv d pub wit L prog r) valE ∧ evalZ (menv d pub wit L prog r) valE < 8388608 :=
  packL_bounds _ vBits fun c hc => mem_bit hm hsat (List.mem_append_left _ hc) r hr

theorem quo_bounds (r : Nat) (hr : r < 1 <<< L) :
    0 ≤ evalZ (menv d pub wit L prog r) quoE ∧ evalZ (menv d pub wit L prog r) quoE < 16777216 :=
  packL_bounds _ kBits fun c hc => mem_bit hm hsat (List.mem_append_right _ hc) r hr

theorem memVal_cast (r : Nat) (hr : r < 1 <<< L) :
    ((memVal d pub wit L prog r : Nat) : Int) = evalZ (menv d pub wit L prog r) valE := by
  have := (val_bounds hm hsat r hr).1
  simp only [memVal]
  omega

/-- Every value is a 23-bit number. -/
theorem memVal_lt (r : Nat) (hr : r < 1 <<< L) : memVal d pub wit L prog r < 2 ^ 23 := by
  have h1 := memVal_cast hm hsat r hr
  have h2 := (val_bounds hm hsat r hr).2
  omega

/-- A selected row of a pull reads the value of the addressed row. -/
theorem mem_pull {name sel mult addr val : String} {fs fa : MemRow → Nat}
    (hp : memPull name sel mult addr val ∈ memPulls)
    (hsel : (memTable L prog).columns.find? (fun x => x.name == sel) =
      some (.preprocessedValues sel (memPre (1 <<< L) prog fs)))
    (haddr : (memTable L prog).columns.find? (fun x => x.name == addr) =
      some (.preprocessedValues addr (memPre (1 <<< L) prog fa)))
    (r : Nat) (hr : r < 1 <<< L) (hs : fs (prog r) = 1) (ha : fa (prog r) < 1 <<< L) :
    menv d pub wit L prog r val = (memVal d pub wit L prog (fa (prog r)) : Int) := by
  have hlt := shift_lt_p61 hm.logRows
  have hact : evalEmitExpr (evalEmitColAt (d := d) pub wit (memTable L prog) r)
      (memPull name sel mult addr val).selector = Fp61.ofNat 1 := by
    show evalEmitExpr _ (.col sel) = _
    rw [evalEmitExpr, col_pre r hr hsel, hs]
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (src := memTable L prog) (tgt := memTable L prog)
    hm.find hm.find hlt (hsat.2.1 _ (hm.pulls _ hp)) r hr hact
  change j < 1 <<< L at hj
  rw [evalEmitTuple_row, evalEmitTuple_row] at htup
  simp only [memPull, List.map_cons, List.map_nil, List.cons.injEq, and_true, ofInt_eq_iff,
    evalZ] at htup
  obtain ⟨h1, h2⟩ := htup
  have hA : menv d pub wit L prog r addr = (fa (prog r) : Int) :=
    menv_pre r hr haddr (by
      have : 1 <<< L ≤ 2 ^ 24 := by
        rw [Nat.one_shiftLeft]; exact Nat.pow_le_pow_right (by decide) hm.logRows
      omega)
  have hI := menv_i (d := d) (pub := pub) (wit := wit) (prog := prog) j hj hm.logRows
  change (menv d pub wit L prog j "i") % (p61 : Int) = (menv d pub wit L prog r addr) % (p61 : Int) at h1
  change evalZ (menv d pub wit L prog j) valE % (p61 : Int) =
    (menv d pub wit L prog r val) % (p61 : Int) at h2
  rw [hA, hI] at h1
  have hp61 : (p61 : Int) = 2287828610704211969 := p61_cast
  have hlt' : (1 <<< L : Nat) < 2287828610704211969 := by unfold p61 at hlt; exact hlt
  have hja : j = fa (prog r) := by rw [hp61] at h1; omega
  subst hja
  have hv := val_bounds hm hsat (fa (prog r)) hj
  have hc := memVal_cast hm hsat (fa (prog r)) hj
  have h0 : 0 ≤ menv d pub wit L prog r val := rowZ_nonneg (d := d) pub wit (memTable L prog) r val
  have h3 : menv d pub wit L prog r val < 2287828610704211969 :=
    rowZ_lt (d := d) pub wit (memTable L prog) r val
  rw [hp61] at h2
  omega

/-- **Fixed rows** hold their constant. -/
theorem mem_fx (hwf : ∀ r, r < 1 <<< L → MemRowWf (1 <<< L) (prog r)) (r : Nat) (hr : r < 1 <<< L)
    (hfx : (prog r).fx = 1) : memVal d pub wit L prog r = (prog r).kc := by
  have hg := mem_gate hm hsat (g := fxGate) (by simp [memGates]) rfl r hr
  have hv := val_bounds hm hsat r hr
  have hc := memVal_cast hm hsat r hr
  have w := hwf r hr
  have hkc := w.kc
  simp only [fxGate, evalZ, evalZMul, Int.mul_one] at hg
  rw [menv_pre r hr find_fx (by rw [hfx]; decide), hfx,
    menv_pre r hr find_kc (by omega)] at hg
  have := eq_zero_of_emod_eq_zero hg (by omega) (by omega)
  omega

/-- **Zero rows** hold zero. -/
theorem mem_zr (r : Nat) (hr : r < 1 <<< L) (hzr : (prog r).zr = 1) :
    memVal d pub wit L prog r = 0 := by
  have hg := mem_gate hm hsat (g := zrGate) (by simp [memGates]) rfl r hr
  have hv := val_bounds hm hsat r hr
  have hc := memVal_cast hm hsat r hr
  simp only [zrGate, evalZ, evalZMul, Int.mul_one] at hg
  rw [menv_pre r hr find_zr (by rw [hzr]; decide), hzr] at hg
  have := eq_zero_of_emod_eq_zero hg (by omega) (by omega)
  omega

/-- **Computed rows**: the modular multiply-add over `ℕ`. `[v] + q k = x + (zp + sa · pub +
    sc · u) · y` for the values `x`, `y`, `u` of the addressed rows and a quotient `k < 2^24`,
    which is zero on an exact row. -/
theorem mem_op (hwf : ∀ r, r < 1 <<< L → MemRowWf (1 <<< L) (prog r)) (r : Nat) (hr : r < 1 <<< L)
    (hop : (prog r).op = 1) (hpub : (prog r).sa = 1 → memPub pub r < 2 ^ 23) :
    ∃ k : Nat, k < 2 ^ 24 ∧ ((prog r).ex = 1 → k = 0) ∧
      memVal d pub wit L prog r + q * k =
        memVal d pub wit L prog (prog r).ax +
          ((prog r).zp + (prog r).sa * memPub pub r +
            (prog r).sc * memVal d pub wit L prog (prog r).au) *
          memVal d pub wit L prog (prog r).ay := by
  have w := hwf r hr
  have hg := mem_gate hm hsat (g := opGate) (by simp [memGates]) rfl r hr
  have hv := val_bounds hm hsat r hr
  have hc := memVal_cast hm hsat r hr
  have hk := quo_bounds hm hsat r hr
  have hx := mem_pull hm hsat (name := "m_x") (mult := "mx") (val := "x") (by simp [memPulls, pullX])
    find_op find_ax r hr hop w.ax
  have hy := mem_pull hm hsat (name := "m_y") (mult := "my") (val := "y") (by simp [memPulls, pullY])
    find_op find_ay r hr hop w.ay
  have hxl := memVal_lt hm hsat _ w.ax
  have hyl := memVal_lt hm hsat _ w.ay
  have hul := memVal_lt hm hsat _ w.au
  have hzp := w.zp
  have hsa := w.sa
  have hsc := w.sc
  -- the multiplier, as a natural number below `3 · 2^23`
  have hmul : ∃ m : Nat, m < 3 * 2 ^ 23 ∧
      m = (prog r).zp + (prog r).sa * memPub pub r +
        (prog r).sc * memVal d pub wit L prog (prog r).au ∧
      (menv d pub wit L prog r "zp" + (menv d pub wit L prog r "sa" *
        (menv d pub wit L prog r "pub" * 1) + (menv d pub wit L prog r "sc" *
        (menv d pub wit L prog r "u" * 1) + 0))) = (m : Int) := by
    refine ⟨_, ?_, rfl, ?_⟩
    · have h1 : (prog r).sa * memPub pub r < 2 ^ 23 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsa with h | h
        · rw [h]; simp
        · rw [h, Nat.one_mul]; exact hpub h
      have h2 : (prog r).sc * memVal d pub wit L prog (prog r).au < 2 ^ 23 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsc with h | h
        · rw [h]; simp
        · rw [h, Nat.one_mul]; exact hul
      omega
    · rw [menv_pre r hr find_zp (by omega), menv_pre r hr find_sa (by omega),
        menv_pre r hr find_sc (by omega), menv_pub]
      have hu : (((prog r).sc : Nat) : Int) * (menv d pub wit L prog r "u" * 1) =
          (((prog r).sc * memVal d pub wit L prog (prog r).au : Nat) : Int) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsc with h | h
        · rw [h]; simp
        · have := mem_pull hm hsat (name := "m_u") (mult := "mu") (val := "u")
            (by simp [memPulls, pullU]) find_sc find_au r hr h w.au
          rw [h, this]; simp
      rw [hu]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_one, Int.add_zero, Int.add_assoc]
  obtain ⟨m, hm3, hmeq, hmenv⟩ := hmul
  simp only [opGate, evalZ, evalZAdd, evalZMul] at hg
  rw [hmenv, hx, hy, menv_pre r hr find_op (by rw [hop]; decide), hop] at hg
  simp only [Int.mul_one, Int.add_zero, Int.one_mul, Int.natCast_one] at hg
  have hprod : (m : Int) * (memVal d pub wit L prog (prog r).ay : Int) ≤ 25165824 * 8388608 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hprod0 : 0 ≤ (m : Int) * (memVal d pub wit L prog (prog r).ay : Int) :=
    Int.mul_nonneg (by omega) (by omega)
  have hq : ((q : Nat) : Int) = 8380417 := rfl
  rw [hq] at hg
  have hz := eq_zero_of_emod_eq_zero hg (by omega) (by omega)
  refine ⟨(evalZ (menv d pub wit L prog r) quoE).toNat, by omega, ?_, ?_⟩
  · intro hex
    have hg2 := mem_gate hm hsat (g := exGate) (by simp [memGates]) rfl r hr
    simp only [exGate, evalZ, evalZMul, Int.mul_one] at hg2
    rw [menv_pre r hr find_ex (by rw [hex]; decide), hex] at hg2
    have := eq_zero_of_emod_eq_zero hg2 (by omega) (by omega)
    omega
  · rw [← hmeq]
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul]
    have : ((q : Nat) : Int) = 8380417 := rfl
    rw [this]
    omega

end Sound

end Dsig.Emit.MlDsa

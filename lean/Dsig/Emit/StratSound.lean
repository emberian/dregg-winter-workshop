import Dsig.Emit.StratDescriptor
import Dsig.Ir.LogUpBridge
import Dsig.Tooth
import Std.Data.String.ToNat

/-! # Soundness of the `stratified` descriptor generator

`compileStratDescriptor_sound`: for a well-formed circuit whose program is stratified, every
assignment satisfying `compileStratDescriptor c` puts its public goal in the perfect model of the
program over its public EDB (`Dsig.Datalog.Strat.perfectModel`).

The model bits define a database `model c w`. Closure (`close`, through the exact `fire` chain)
gives: everything derivable in the reduct by `model` is in `model`. Well-founded support (`need`,
`sup → fire`, `lt*` on range-checked ranks) gives, by induction on rank: everything in `model` is
derivable in that reduct. So `model` is a stable model of the ground program
(`model_stable`), and `perfect_unique` identifies it with the perfect model. -/
namespace Dsig.Emit.Strat.Sound

open Dsig.Piop Dsig.Ir Dsig.Datalog.Positive Dsig.Datalog.Strat Dsig.Datalog.SccStratification
  Dsig.Emit.Strat

set_option autoImplicit false

/-! ### Field facts -/

private theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x := Fp61.ext (Nat.mod_eq_of_lt x.isLt)
private theorem val_ofNat {n : Nat} (h : n < p61) : (Fp61.ofNat n).val = n := Nat.mod_eq_of_lt h
private theorem zero_eq : (Fp61.ofNat 0 : Fp61) = CommRingOps.zero := rfl
private theorem one_eq : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl
private theorem one_ne_zero : (Fp61.ofNat 1 : Fp61) ≠ Fp61.ofNat 0 := by decide
private theorem eq_of_sub {a b : Fp61} (h : CommRingOps.sub a b = Fp61.ofNat 0) : a = b :=
  LawfulCommRing.eq_of_sub_eq_zero h
private theorem ofNat_inj {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := by
  have := congrArg Fp61.val h; rwa [val_ofNat ha, val_ofNat hb] at this

private theorem bit_of_bool {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0) : x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · exact .inl h0
  · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm

private theorem mul_zero_l (a : Fp61) : CommRingOps.mul (Fp61.ofNat 0) a = Fp61.ofNat 0 :=
  (LawfulIntegralDomain.mul_eq_zero_iff _ _).mpr (.inl rfl)
private theorem mul_zero_r (a : Fp61) : CommRingOps.mul a (Fp61.ofNat 0) = Fp61.ofNat 0 :=
  (LawfulIntegralDomain.mul_eq_zero_iff _ _).mpr (.inr rfl)
private theorem mul_one_l (a : Fp61) : CommRingOps.mul (Fp61.ofNat 1) a = a := LawfulCommRing.one_mul a
private theorem mul_one_r (a : Fp61) : CommRingOps.mul a (Fp61.ofNat 1) = a := LawfulCommRing.mul_one a

private theorem pow_lt_p61 {n : Nat} (hn : n ≤ 24) : 1 <<< n < p61 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hn
  unfold p61; omega
private theorem pow_le {n : Nat} (hn : n ≤ 24) : 1 <<< n ≤ 2 ^ 24 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) hn

/-- `a - b - 1 = g` with `a, b, g` small naturals gives `b < a`. -/
private theorem lt_of_gap {a b : Fp61} {g B : Nat} (hB : B ≤ 2 ^ 24) (ha : a.val < B) (hb : b.val < B)
    (hg : g < B) (h : CommRingOps.sub (CommRingOps.sub a b) (Fp61.ofNat 1) = Fp61.ofNat g) :
    b.val < a.val := by
  have hv := congrArg Fp61.val h
  change (Fp61.sub (Fp61.sub a b) (Fp61.ofNat 1)).val = _ at hv
  rw [Fp61.sub_val, Fp61.sub_val] at hv
  have h1 : (Fp61.ofNat 1).val = 1 := rfl
  rw [h1, val_ofNat (by unfold p61; omega)] at hv
  unfold p61 at hv
  omega

/-! ### Column names -/

private theorem name_inj {fam : String} {i j : Nat} (h : fam ++ toString i = fam ++ toString j) : i = j := by
  have h1 : (toString i).toList = (toString j).toList := by
    have := congrArg String.toList h
    simp only [String.toList_append] at this
    exact List.append_cancel_left this
  have := congrArg String.toNat? (String.ext h1)
  simp only [Nat.toString_eq_repr, Nat.toNat?_repr] at this
  exact Option.some.inj this

private theorem name_take {fam : String} (n : Nat) (hf : fam.toList.length = n) (i : Nat) :
    (fam ++ toString i).toList.take n = fam.toList := by
  rw [String.toList_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Looking up a column of a family `F i` named `fam ++ toString i`, when every other column's
name starts differently. -/
private theorem find_fam {cols : List EmitColumn} {fam : String} {F : Nat → EmitColumn}
    (hF : ∀ i, (F i).name = fam ++ toString i) {i : Nat} (hmem : F i ∈ cols)
    (hother : ∀ x ∈ cols, (∃ j, x = F j) ∨ x.name.toList.take fam.toList.length ≠ fam.toList) :
    cols.find? (fun x => x.name == fam ++ toString i) = some (F i) := by
  suffices h : ∀ l : List EmitColumn, (∀ x ∈ l, x ∈ cols) → F i ∈ l →
      l.find? (fun x => x.name == fam ++ toString i) = some (F i) from h cols (fun _ h => h) hmem
  intro l
  induction l with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons x l ih =>
    intro hsub hm
    by_cases hx : x.name = fam ++ toString i
    · rw [List.find?_cons, show (x.name == fam ++ toString i) = true from beq_iff_eq.mpr hx]
      rcases hother x (hsub x List.mem_cons_self) with ⟨j, rfl⟩ | hne
      · rw [hF] at hx; rw [name_inj hx]
      · exact absurd (by rw [hx, name_take _ rfl]) hne
    · rw [List.find?_cons, show (x.name == fam ++ toString i) = false from beq_eq_false_iff_ne.mpr hx]
      refine ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) ?_
      rcases List.mem_cons.mp hm with h | h
      · exact absurd (h ▸ hF i) hx
      · exact h

/-! ### The tables -/

section Tables
variable (c : StratCircuit)

abbrev D : CanonicalDescriptor := compileStratDescriptor c

theorem find_h : (D c).tables.find? (fun t => t.name == "h") = some (hTable c) := rfl
theorem find_g : (D c).tables.find? (fun t => t.name == "g") = some (gTable c) := rfl
theorem find_goal : (D c).tables.find? (fun t => t.name == "goal") = some goalTable := rfl
theorem find_rng : (D c).tables.find? (fun t => t.name == "rng") = some (rngTable c) := rfl

def PK (s : Nat) : EmitColumn := .preprocessedValues (pkCol s) ((gRows c).map (pkVal c s))
def PS (s : Nat) : EmitColumn := .preprocessedValues (psCol s) ((gRows c).map (psVal c s))
def MB (s : Nat) : EmitColumn := .committed (mbCol s)
def QR (s : Nat) : EmitColumn := .committed (qrCol s)
def SP (s : Nat) : EmitColumn := .committed (spCol s)
def NK (l : Nat) : EmitColumn := .preprocessedValues (nkCol l) ((gRows c).map (nkVal c l))
def NS (l : Nat) : EmitColumn := .preprocessedValues (nsCol l) ((gRows c).map (nsVal c l))
def NB (l : Nat) : EmitColumn := .committed (nbCol l)
def CJ (t : Nat) : EmitColumn := .committed (cjCol t)

theorem g_columns : (gTable c).columns =
    [.preprocessedValues "live" ((gRows c).map (liveVal c)), .preprocessedValues "hk" ((gRows c).map (hkVal c)),
     .committed "fire", .committed "sup", .committed "hrank", .committed "ms"] ++
    (List.range c.pslots).flatMap (fun s => [PK c s, PS c s, MB s, QR s, SP s]) ++
    (List.range c.nslots).flatMap (fun l => [NK c l, NS c l, NB l]) ++
    (List.range (c.pslots + c.nslots)).map CJ := rfl

end Tables

/-- Every column of `g` is one of the six named columns or a member of a family. -/
theorem g_col_cases {c : StratCircuit} {x : EmitColumn} (hx : x ∈ (gTable c).columns) :
    x.name.toList.take 2 ∈ [['l', 'i'], ['h', 'k'], ['f', 'i'], ['s', 'u'], ['h', 'r'], ['m', 's']] ∨
    (∃ j, x = PK c j) ∨ (∃ j, x = PS c j) ∨ (∃ j, x = MB j) ∨ (∃ j, x = QR j) ∨ (∃ j, x = SP j) ∨
    (∃ j, x = NK c j) ∨ (∃ j, x = NS c j) ∨ (∃ j, x = NB j) ∨ (∃ j, x = CJ j) := by
  rw [g_columns] at hx
  simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with (((h | h | h | h | h | h) | ⟨j, _, h | h | h | h | h⟩) | ⟨j, _, h | h | h⟩) | ⟨j, _, h⟩
  all_goals first
    | (left; subst h; simp only [EmitColumn.name]; decide)
    | (right; left; exact ⟨_, h⟩)
    | (right; right; left; exact ⟨_, h⟩)
    | (right; right; right; left; exact ⟨_, h⟩)
    | (right; right; right; right; left; exact ⟨_, h⟩)
    | (right; right; right; right; right; left; exact ⟨_, h⟩)
    | (right; right; right; right; right; right; left; exact ⟨_, h⟩)
    | (right; right; right; right; right; right; right; left; exact ⟨_, h⟩)
    | (right; right; right; right; right; right; right; right; left; exact ⟨_, h⟩)
    | (right; right; right; right; right; right; right; right; right; exact ⟨_, h.symm⟩)

/-- For a family with two-letter prefix `fam`, every other column's name starts differently. -/
private theorem g_other {c : StratCircuit} {fam : String} {F : Nat → EmitColumn} (hlen : fam.toList.length = 2)
    (hown : ∀ x ∈ (gTable c).columns, (∃ j, x = F j) ∨
      (x.name.toList.take 2 ≠ fam.toList)) :
    ∀ x ∈ (gTable c).columns, (∃ j, x = F j) ∨ x.name.toList.take fam.toList.length ≠ fam.toList := by
  rw [hlen]; exact hown

/-- The names of family columns start with their prefix. -/
private theorem take_fam (fam : String) (h : fam.toList.length = 2) (j : Nat) :
    (fam ++ toString j).toList.take 2 = fam.toList := name_take 2 h j

section GEnv
variable {c : StratCircuit} (pub w : TableAssignment)

/-- The `g` row environment. -/
abbrev envG (r : Nat) : String → Fp61 := evalEmitColAt (d := D c) pub w (gTable c) r

set_option hygiene false in
local macro "fam_other" : tactic => `(tactic| (
  intro x hx
  rcases g_col_cases hx with hl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ |
    ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | (right; intro h; rw [h] at hl; revert hl; decide)
    | (right; simp only [EmitColumn.name, PK, PS, MB, QR, SP, NK, NS, NB, CJ, pkCol, psCol, mbCol,
        qrCol, spCol, nkCol, nsCol, nbCol, cjCol]
       rw [String.toList_append, List.take_append_of_le_length (by decide)]; decide)))

private theorem mem_fs {c : StratCircuit} {s : Nat} (hs : s < c.pslots) {x : EmitColumn}
    (hx : x ∈ [PK c s, PS c s, MB s, QR s, SP s]) : x ∈ (gTable c).columns := by
  rw [g_columns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, hx⟩)))

private theorem mem_fn {c : StratCircuit} {l : Nat} (hl : l < c.nslots) {x : EmitColumn}
    (hx : x ∈ [NK c l, NS c l, NB l]) : x ∈ (gTable c).columns := by
  rw [g_columns]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hx⟩))

private theorem mem_cj {c : StratCircuit} {t : Nat} (ht : t < c.pslots + c.nslots) : CJ t ∈ (gTable c).columns := by
  rw [g_columns]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)

private theorem rows_get {T : Nat} (f : Nat → Nat) {r : Nat} (hr : r < T) :
    ((List.range T).map f)[r]?.getD 0 = f r := by
  rw [List.getElem?_map, List.getElem?_range hr]; rfl

theorem envG_live {r : Nat} (hr : r < 1 <<< c.logG) : envG (c := c) pub w r "live" = Fp61.ofNat (liveVal c r) := by
  show Fp61.ofNat (((gRows c).map (liveVal c))[r]?.getD 0) = _
  unfold gRows; rw [rows_get _ hr]
theorem envG_hk {r : Nat} (hr : r < 1 <<< c.logG) : envG (c := c) pub w r "hk" = Fp61.ofNat (hkVal c r) := by
  show Fp61.ofNat (((gRows c).map (hkVal c))[r]?.getD 0) = _
  unfold gRows; rw [rows_get _ hr]
theorem envG_fire (r : Nat) : envG (c := c) pub w r "fire" = w "g" "fire" r := rfl
theorem envG_sup (r : Nat) : envG (c := c) pub w r "sup" = w "g" "sup" r := rfl
theorem envG_hrank (r : Nat) : envG (c := c) pub w r "hrank" = w "g" "hrank" r := rfl

theorem envG_pk {s : Nat} (hs : s < c.pslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    envG (c := c) pub w r (pkCol s) = Fp61.ofNat (pkVal c s r) := by
  unfold envG evalEmitColAt pkCol
  rw [find_fam (F := PK c) (fun _ => rfl) (mem_fs hs (by simp)) (g_other rfl (by fam_other))]
  show Fp61.ofNat (((gRows c).map (pkVal c s))[r]?.getD 0) = _
  unfold gRows; rw [rows_get _ hr]
theorem envG_ps {s : Nat} (hs : s < c.pslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    envG (c := c) pub w r (psCol s) = Fp61.ofNat (psVal c s r) := by
  unfold envG evalEmitColAt psCol
  rw [find_fam (F := PS c) (fun _ => rfl) (mem_fs hs (by simp)) (g_other rfl (by fam_other))]
  show Fp61.ofNat (((gRows c).map (psVal c s))[r]?.getD 0) = _
  unfold gRows; rw [rows_get _ hr]
theorem envG_nk {l : Nat} (hl : l < c.nslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    envG (c := c) pub w r (nkCol l) = Fp61.ofNat (nkVal c l r) := by
  unfold envG evalEmitColAt nkCol
  rw [find_fam (F := NK c) (fun _ => rfl) (mem_fn hl (by simp)) (g_other rfl (by fam_other))]
  show Fp61.ofNat (((gRows c).map (nkVal c l))[r]?.getD 0) = _
  unfold gRows; rw [rows_get _ hr]
theorem envG_ns {l : Nat} (hl : l < c.nslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    envG (c := c) pub w r (nsCol l) = Fp61.ofNat (nsVal c l r) := by
  unfold envG evalEmitColAt nsCol
  rw [find_fam (F := NS c) (fun _ => rfl) (mem_fn hl (by simp)) (g_other rfl (by fam_other))]
  show Fp61.ofNat (((gRows c).map (nsVal c l))[r]?.getD 0) = _
  unfold gRows; rw [rows_get _ hr]
theorem envG_mb {s : Nat} (hs : s < c.pslots) (r : Nat) : envG (c := c) pub w r (mbCol s) = w "g" (mbCol s) r := by
  unfold envG evalEmitColAt mbCol
  rw [find_fam (F := MB) (fun _ => rfl) (mem_fs hs (by simp)) (g_other rfl (by fam_other))]; rfl
theorem envG_qr {s : Nat} (hs : s < c.pslots) (r : Nat) : envG (c := c) pub w r (qrCol s) = w "g" (qrCol s) r := by
  unfold envG evalEmitColAt qrCol
  rw [find_fam (F := QR) (fun _ => rfl) (mem_fs hs (by simp)) (g_other rfl (by fam_other))]; rfl
theorem envG_sp {s : Nat} (hs : s < c.pslots) (r : Nat) : envG (c := c) pub w r (spCol s) = w "g" (spCol s) r := by
  unfold envG evalEmitColAt spCol
  rw [find_fam (F := SP) (fun _ => rfl) (mem_fs hs (by simp)) (g_other rfl (by fam_other))]; rfl
theorem envG_nb {l : Nat} (hl : l < c.nslots) (r : Nat) : envG (c := c) pub w r (nbCol l) = w "g" (nbCol l) r := by
  unfold envG evalEmitColAt nbCol
  rw [find_fam (F := NB) (fun _ => rfl) (mem_fn hl (by simp)) (g_other rfl (by fam_other))]; rfl
theorem envG_cj {t : Nat} (ht : t < c.pslots + c.nslots) (r : Nat) : envG (c := c) pub w r (cjCol t) = w "g" (cjCol t) r := by
  unfold envG evalEmitColAt cjCol
  rw [find_fam (F := CJ) (fun _ => rfl) (mem_cj ht) (g_other rfl (by fam_other))]; rfl

end GEnv

section HEnv
variable {c : StratCircuit} (pub w : TableAssignment)

abbrev envH (k : Nat) : String → Fp61 := evalEmitColAt (d := D c) pub w (hTable c) k

theorem envH_k (k : Nat) : envH (c := c) pub w k "k" = Fp61.ofNat k := rfl
theorem envH_valid {k : Nat} (hk : k < 1 <<< c.logH) : envH (c := c) pub w k "valid" = Fp61.ofNat (validVal c k) := by
  show Fp61.ofNat (((hRows c).map (validVal c))[k]?.getD 0) = _
  unfold hRows; rw [rows_get _ hk]
theorem envH_e (k : Nat) : envH (c := c) pub w k "e" = pub "h" "e" k := rfl
theorem envH_edbok {k : Nat} (hk : k < 1 <<< c.logH) : envH (c := c) pub w k "edbok" = Fp61.ofNat (edbOkVal c k) := by
  show Fp61.ofNat (((hRows c).map (edbOkVal c))[k]?.getD 0) = _
  unfold hRows; rw [rows_get _ hk]
theorem envH_m (k : Nat) : envH (c := c) pub w k "m" = w "h" "m" k := rfl
theorem envH_rank (k : Nat) : envH (c := c) pub w k "rank" = w "h" "rank" k := rfl
theorem envH_need (k : Nat) : envH (c := c) pub w k "need" = w "h" "need" k := rfl

end HEnv

/-! ### Gates as row equations -/

section Rows
variable {c : StratCircuit} {pub w : TableAssignment}

theorem gate_zero (h : Sat (D c) pub w) {g : EmitPolyGate} (hg : g ∈ (D c).polyGates) {T : EmitTable}
    (hT : (D c).tables.find? (fun t => t.name == g.table) = some T) {r : Nat} (hr : r < 1 <<< T.logRows) :
    evalEmitExpr (evalEmitColAt (d := D c) pub w T r) g.expr = Fp61.ofNat 0 := by
  have hs := h.1 g hg
  unfold polyGateSat at hs
  rw [hT] at hs
  exact eq_of_beq (List.all_eq_true.mp hs r (List.mem_range.mpr hr))

private theorem memH {g : EmitPolyGate} (hg : g ∈ hGates) : g ∈ (D c).polyGates := List.mem_append_left _ hg
private theorem memG {g : EmitPolyGate} (hg : g ∈ gGates c) : g ∈ (D c).polyGates := List.mem_append_right _ hg

private theorem bool_col {env : String → Fp61} {nm tb col : String}
    (h : evalEmitExpr env (mkBoolGate nm tb col).expr = Fp61.ofNat 0) :
    env col = Fp61.ofNat 0 ∨ env col = Fp61.ofNat 1 := bit_of_bool h

theorem m_bit (h : Sat (D c) pub w) {k : Nat} (hk : k < 1 <<< c.logH) :
    w "h" "m" k = Fp61.ofNat 0 ∨ w "h" "m" k = Fp61.ofNat 1 :=
  bool_col (gate_zero (g := mkBoolGate "bool_m" "h" "m") h (memH (by simp [hGates])) (find_h c) hk)

theorem e_bit (h : Sat (D c) pub w) {k : Nat} (hk : k < 1 <<< c.logH) :
    pub "h" "e" k = Fp61.ofNat 0 ∨ pub "h" "e" k = Fp61.ofNat 1 :=
  bool_col (gate_zero (g := mkBoolGate "bool_e" "h" "e") h (memH (by simp [hGates])) (find_h c) hk)

/-- `h_valid`: a model fact is a fact of the Herbrand base. -/
theorem m_valid (h : Sat (D c) pub w) {k : Nat} (hk : k < 1 <<< c.logH) (hm : w "h" "m" k = Fp61.ofNat 1) :
    k < (herbrand c.prog).length := by
  have hz := gate_zero (g := gate "h_valid" "h" (.mul [.sub (.const 1) (.col "valid"), .col "m"])) h
    (memH (by simp [hGates])) (find_h c) hk
  change CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (envH (c := c) pub w k "valid"))
    (CommRingOps.mul (envH (c := c) pub w k "m") CommRingOps.one) = _ at hz
  rw [envH_valid pub w hk, envH_m, hm, LawfulCommRing.mul_one, mul_one_r] at hz
  have := eq_of_sub hz
  unfold validVal at this
  split at this
  · assumption
  · exact absurd this one_ne_zero

/-- `h_edb`: the EDB lies in the model. -/
theorem edb_in (h : Sat (D c) pub w) {k : Nat} (hk : k < 1 <<< c.logH) (he : pub "h" "e" k = Fp61.ofNat 1) :
    w "h" "m" k = Fp61.ofNat 1 := by
  have hz := gate_zero (g := gate "h_edb" "h" (.mul [.col "e", .sub (.const 1) (.col "m")])) h
    (memH (by simp [hGates])) (find_h c) hk
  change CommRingOps.mul (envH (c := c) pub w k "e")
    (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (envH (c := c) pub w k "m")) CommRingOps.one) = _ at hz
  rw [envH_e, envH_m, he, LawfulCommRing.mul_one, mul_one_l] at hz
  exact (eq_of_sub hz).symm

/-- `h_edbok`: an EDB bit sits only on a fact of an input relation. -/
theorem edb_input (h : Sat (D c) pub w) {k : Nat} (hk : k < 1 <<< c.logH) (he : pub "h" "e" k = Fp61.ofNat 1) :
    edbOkVal c k = 1 := by
  have hz := gate_zero (g := gate "h_edbok" "h" (.mul [.col "e", .sub (.const 1) (.col "edbok")])) h
    (memH (by simp [hGates])) (find_h c) hk
  change CommRingOps.mul (envH (c := c) pub w k "e")
    (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (envH (c := c) pub w k "edbok")) CommRingOps.one) = _ at hz
  rw [envH_e, envH_edbok pub w hk, he, LawfulCommRing.mul_one, mul_one_l] at hz
  have := eq_of_sub hz
  have hb : edbOkVal c k = 0 ∨ edbOkVal c k = 1 := by
    unfold edbOkVal; split <;> (try split) <;> simp
  rcases hb with h0 | h1
  · rw [h0] at this; exact absurd this (by decide)
  · exact h1

/-- `h_need`: a model fact outside the EDB is needed. -/
theorem need_of (h : Sat (D c) pub w) {k : Nat} (hk : k < 1 <<< c.logH) (hm : w "h" "m" k = Fp61.ofNat 1)
    (he : pub "h" "e" k = Fp61.ofNat 0) : w "h" "need" k = Fp61.ofNat 1 := by
  have hz := gate_zero (g := gate "h_need" "h" (.sub (.col "need") (.mul [.col "m", .sub (.const 1) (.col "e")]))) h
    (memH (by simp [hGates])) (find_h c) hk
  change CommRingOps.sub (envH (c := c) pub w k "need") (CommRingOps.mul (envH (c := c) pub w k "m")
    (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (envH (c := c) pub w k "e")) CommRingOps.one)) = _ at hz
  rw [envH_need, envH_m, envH_e, hm, he, LawfulCommRing.mul_one, mul_one_l] at hz
  rw [eq_of_sub hz]; rfl

private theorem memG_s {s : Nat} (hs : s < c.pslots) {g : EmitPolyGate}
    (hg : g ∈ [mkBoolGate s!"bool_mb{s}" "g" (mbCol s), mkBoolGate s!"bool_sp{s}" "g" (spCol s),
      gate s!"g_sp{s}" "g" (.sub (.col (spCol s)) (.mul [.col "sup", .col (psCol s)]))]) :
    g ∈ (D c).polyGates :=
  memG (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, hg⟩))))

theorem fire_bit (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logG) :
    w "g" "fire" r = Fp61.ofNat 0 ∨ w "g" "fire" r = Fp61.ofNat 1 :=
  bool_col (gate_zero (g := mkBoolGate "bool_fire" "g" "fire") h (memG (by simp [gGates])) (find_g c) hr)

theorem mb_bit (h : Sat (D c) pub w) {s : Nat} (hs : s < c.pslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    w "g" (mbCol s) r = Fp61.ofNat 0 ∨ w "g" (mbCol s) r = Fp61.ofNat 1 := by
  have := bool_col (gate_zero (g := mkBoolGate s!"bool_mb{s}" "g" (mbCol s)) h (memG_s hs (by simp)) (find_g c) hr)
  rw [← envG_mb pub w hs]; exact this

theorem nb_bit (h : Sat (D c) pub w) {l : Nat} (hl : l < c.nslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    w "g" (nbCol l) r = Fp61.ofNat 0 ∨ w "g" (nbCol l) r = Fp61.ofNat 1 := by
  have := bool_col (gate_zero (g := mkBoolGate s!"bool_nb{l}" "g" (nbCol l)) h
    (memG (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))))
    (find_g c) hr)
  rw [← envG_nb pub w hl]; exact this

/-- `g_sup`: a supporting instance fires. -/
theorem sup_fire (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logG) (hs : w "g" "sup" r = Fp61.ofNat 1) :
    w "g" "fire" r = Fp61.ofNat 1 := by
  have hz := gate_zero (g := gate "g_sup" "g" (.mul [.col "sup", .sub (.const 1) (.col "fire")])) h
    (memG (by simp [gGates])) (find_g c) hr
  change CommRingOps.mul (envG (c := c) pub w r "sup")
    (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (envG (c := c) pub w r "fire")) CommRingOps.one) = _ at hz
  rw [envG_sup, envG_fire, hs, LawfulCommRing.mul_one, mul_one_l] at hz
  exact (eq_of_sub hz).symm

/-- `g_sp{s}`: `sp = sup · ps`. -/
theorem sp_eq (h : Sat (D c) pub w) {s : Nat} (hs : s < c.pslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    w "g" (spCol s) r = CommRingOps.mul (w "g" "sup" r) (Fp61.ofNat (psVal c s r)) := by
  have hz := gate_zero (g := gate s!"g_sp{s}" "g" (.sub (.col (spCol s)) (.mul [.col "sup", .col (psCol s)]))) h
    (memG_s hs (by simp)) (find_g c) hr
  change CommRingOps.sub (envG (c := c) pub w r (spCol s)) (CommRingOps.mul (envG (c := c) pub w r "sup")
    (CommRingOps.mul (envG (c := c) pub w r (psCol s)) CommRingOps.one)) = _ at hz
  rw [envG_sp pub w hs, envG_sup, envG_ps pub w hs hr, LawfulCommRing.mul_one] at hz
  exact eq_of_sub hz

/-! #### The fire chain -/

/-- The value the chain carries into position `t`. -/
def prevVal (c : StratCircuit) (pub w : TableAssignment) (r t : Nat) : Fp61 :=
  evalEmitExpr (envG (c := c) pub w r) (chainPrev t)
/-- The literal at chain position `t`. -/
def litVal (c : StratCircuit) (pub w : TableAssignment) (r t : Nat) : Fp61 :=
  evalEmitExpr (envG (c := c) pub w r) (chainLit c t)

theorem prev_zero {r : Nat} (hr : r < 1 <<< c.logG) : prevVal c pub w r 0 = Fp61.ofNat (liveVal c r) := by
  unfold prevVal chainPrev; rw [ite_eq_left rfl]; exact envG_live pub w hr

theorem prev_succ {t : Nat} (ht : t < c.pslots + c.nslots) (r : Nat) :
    prevVal c pub w r (t + 1) = w "g" (cjCol t) r := by
  unfold prevVal chainPrev; rw [ite_eq_right (by omega)]; exact envG_cj pub w ht r

theorem chain_step (h : Sat (D c) pub w) {t : Nat} (ht : t < c.pslots + c.nslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    prevVal c pub w r (t + 1) = CommRingOps.mul (prevVal c pub w r t) (litVal c pub w r t) := by
  have hz := gate_zero (g := gate s!"g_c{t}" "g" (.sub (.col (cjCol t)) (.mul [chainPrev t, chainLit c t]))) h
    (memG (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))) (find_g c) hr
  change CommRingOps.sub (envG (c := c) pub w r (cjCol t)) (CommRingOps.mul (prevVal c pub w r t)
    (CommRingOps.mul (litVal c pub w r t) CommRingOps.one)) = _ at hz
  rw [envG_cj pub w ht, LawfulCommRing.mul_one] at hz
  rw [prev_succ ht]; exact eq_of_sub hz

theorem fire_eq (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logG) :
    w "g" "fire" r = prevVal c pub w r (c.pslots + c.nslots) := by
  have hz := gate_zero (g := gate "g_fire" "g" (.sub (.col "fire") (chainPrev (c.pslots + c.nslots)))) h
    (memG (by simp [gGates])) (find_g c) hr
  change CommRingOps.sub (envG (c := c) pub w r "fire") (prevVal c pub w r (c.pslots + c.nslots)) = _ at hz
  rw [envG_fire] at hz; exact eq_of_sub hz

private theorem psVal_bit (s r : Nat) : psVal c s r = 0 ∨ psVal c s r = 1 := by
  unfold psVal; cases ruleAt c r <;> simp only [Option.map, Option.getD] <;> (try split) <;> simp
private theorem nsVal_bit (l r : Nat) : nsVal c l r = 0 ∨ nsVal c l r = 1 := by
  unfold nsVal; cases ruleAt c r <;> simp only [Option.map, Option.getD] <;> (try split) <;> simp
private theorem liveVal_bit (r : Nat) : liveVal c r = 0 ∨ liveVal c r = 1 := by
  unfold liveVal; split <;> simp

/-- A positive literal: `1` iff the slot is unused or its premise is in the model. -/
theorem lit_pos (h : Sat (D c) pub w) {s : Nat} (hs : s < c.pslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    (litVal c pub w r s = Fp61.ofNat 0 ∨ litVal c pub w r s = Fp61.ofNat 1) ∧
    (litVal c pub w r s = Fp61.ofNat 1 ↔ (psVal c s r = 1 → w "g" (mbCol s) r = Fp61.ofNat 1)) := by
  have hv : litVal c pub w r s = CommRingOps.add (CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat (psVal c s r)))
      (CommRingOps.add (CommRingOps.mul (Fp61.ofNat (psVal c s r)) (CommRingOps.mul (w "g" (mbCol s) r)
        CommRingOps.one)) CommRingOps.zero) := by
    unfold litVal chainLit; rw [ite_eq_left hs]
    show CommRingOps.add (CommRingOps.sub (Fp61.ofNat 1) (envG (c := c) pub w r (psCol s)))
      (CommRingOps.add (CommRingOps.mul (envG (c := c) pub w r (psCol s)) (CommRingOps.mul
        (envG (c := c) pub w r (mbCol s)) CommRingOps.one)) CommRingOps.zero) = _
    rw [envG_ps pub w hs hr, envG_mb pub w hs]
  rw [hv]
  rcases psVal_bit (c := c) s r with hp | hp <;> rcases mb_bit h hs hr with hm | hm <;> rw [hp, hm] <;> decide

/-- A negated literal: `1` iff the slot is unused or its premise is outside the model. -/
theorem lit_neg (h : Sat (D c) pub w) {l : Nat} (hl : l < c.nslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    (litVal c pub w r (c.pslots + l) = Fp61.ofNat 0 ∨ litVal c pub w r (c.pslots + l) = Fp61.ofNat 1) ∧
    (litVal c pub w r (c.pslots + l) = Fp61.ofNat 1 ↔ (nsVal c l r = 1 → w "g" (nbCol l) r = Fp61.ofNat 0)) := by
  have hv : litVal c pub w r (c.pslots + l) = CommRingOps.sub (Fp61.ofNat 1)
      (CommRingOps.mul (Fp61.ofNat (nsVal c l r)) (CommRingOps.mul (w "g" (nbCol l) r) CommRingOps.one)) := by
    unfold litVal chainLit; rw [ite_eq_right (by omega), show c.pslots + l - c.pslots = l by omega]
    show CommRingOps.sub (Fp61.ofNat 1) (CommRingOps.mul (envG (c := c) pub w r (nsCol l))
      (CommRingOps.mul (envG (c := c) pub w r (nbCol l)) CommRingOps.one)) = _
    rw [envG_ns pub w hl hr, envG_nb pub w hl]
  rw [hv]
  rcases nsVal_bit (c := c) l r with hp | hp <;> rcases nb_bit h hl hr with hm | hm <;> rw [hp, hm] <;> decide

theorem lit_bit (h : Sat (D c) pub w) {t : Nat} (ht : t < c.pslots + c.nslots) {r : Nat} (hr : r < 1 <<< c.logG) :
    litVal c pub w r t = Fp61.ofNat 0 ∨ litVal c pub w r t = Fp61.ofNat 1 := by
  rcases Nat.lt_or_ge t c.pslots with hs | hs
  · exact (lit_pos h hs hr).1
  · have := (lit_neg h (l := t - c.pslots) (by omega) hr).1
    rwa [show c.pslots + (t - c.pslots) = t by omega] at this

/-- The chain is the conjunction of `live` and the literals so far. -/
theorem chain_one (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logG) :
    ∀ t, t ≤ c.pslots + c.nslots → (prevVal c pub w r t = Fp61.ofNat 1 ↔
      liveVal c r = 1 ∧ ∀ t' < t, litVal c pub w r t' = Fp61.ofNat 1)
  | 0, _ => by
    rw [prev_zero hr]
    constructor
    · intro h1; refine ⟨?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      rcases liveVal_bit (c := c) r with h0 | h0
      · rw [h0] at h1; exact absurd h1 (by decide)
      · exact h0
    · rintro ⟨h0, _⟩; rw [h0]
  | t + 1, ht => by
    rw [chain_step h (by omega) hr]
    have ih := chain_one h hr t (by omega)
    rcases lit_bit h (t := t) (by omega) hr with hl | hl
    · rw [hl, mul_zero_r]
      constructor
      · intro h0; exact absurd h0 (by decide)
      · rintro ⟨_, hall⟩; rw [hall t (Nat.lt_succ_self t)] at hl; exact absurd hl (by decide)
    · rw [hl, mul_one_r, ih]
      constructor
      · rintro ⟨h0, hall⟩
        exact ⟨h0, fun t' ht' => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h' | rfl
          · exact hall t' h'
          · exact hl⟩
      · rintro ⟨h0, hall⟩; exact ⟨h0, fun t' ht' => hall t' (Nat.lt_succ_of_lt ht')⟩

/-- `fire` is exactly: the row is live, every used positive premise is in the model, and no used
negated premise is. -/
theorem fire_iff (h : Sat (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logG) :
    w "g" "fire" r = Fp61.ofNat 1 ↔ liveVal c r = 1 ∧
      (∀ s < c.pslots, psVal c s r = 1 → w "g" (mbCol s) r = Fp61.ofNat 1) ∧
      (∀ l < c.nslots, nsVal c l r = 1 → w "g" (nbCol l) r = Fp61.ofNat 0) := by
  rw [fire_eq h hr, chain_one h hr _ (Nat.le_refl _)]
  constructor
  · rintro ⟨h0, hall⟩
    exact ⟨h0, fun s hs => (lit_pos h hs hr).2.mp (hall s (by omega)),
      fun l hl => (lit_neg h hl hr).2.mp (hall (c.pslots + l) (by omega))⟩
  · rintro ⟨h0, hp, hn⟩
    refine ⟨h0, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t c.pslots with hs | hs
    · exact (lit_pos h hs hr).2.mpr (hp t hs)
    · have := (lit_neg h (l := t - c.pslots) (by omega) hr).2.mpr (hn _ (by omega))
      rwa [show c.pslots + (t - c.pslots) = t by omega] at this

/-! #### Pulls and bounds -/

private theorem idxOf_le (c : StratCircuit) (f : Fact) : keyOf c f ≤ (herbrand c.prog).length :=
  List.idxOf_le_length

theorem pkVal_le (s r : Nat) : pkVal c s r ≤ (herbrand c.prog).length := by
  unfold pkVal
  cases ruleAt c r with
  | none => exact Nat.zero_le _
  | some ru => cases hp : ru.pos[s]? <;> simp [hp, idxOf_le]
theorem nkVal_le (l r : Nat) : nkVal c l r ≤ (herbrand c.prog).length := by
  unfold nkVal
  cases ruleAt c r with
  | none => exact Nat.zero_le _
  | some ru => cases hp : ru.neg[l]? <;> simp [hp, idxOf_le]
theorem hkVal_le (r : Nat) : hkVal c r ≤ (herbrand c.prog).length := by
  unfold hkVal
  cases ruleAt c r with
  | none => exact Nat.zero_le _
  | some ru => exact idxOf_le c _

private theorem hb_lt (hwf : c.wf = true) : (herbrand c.prog).length ≤ 1 <<< c.logH ∧ c.logH ≤ 24 ∧
    (instances c.prog).length ≤ 1 <<< c.logG ∧ c.logG ≤ 24 ∧ c.logRange ≤ 24 := by
  simp only [StratCircuit.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨_, _⟩, hH⟩, hG⟩, _, hH24, _, hG24, _, hR24⟩ := hwf
  exact ⟨hH, hH24, hG, hG24, hR24⟩

private theorem tup3 {a b c' x y z : Fp61} (h : [a, b, c'] = [x, y, z]) : a = x ∧ b = y ∧ c' = z := by
  simp only [List.cons.injEq, and_true] at h; exact h
private theorem tup2 {a b x y : Fp61} (h : [a, b] = [x, y]) : a = x ∧ b = y := by
  simp only [List.cons.injEq, and_true] at h; exact h

/-- `pos{s}`: a used positive slot reads the model's bit and rank of its key. -/
theorem pos_pull (h : Sat (D c) pub w) (hwf : c.wf = true) {s : Nat} (hs : s < c.pslots) {r : Nat}
    (hr : r < 1 <<< c.logG) (hps : psVal c s r = 1) :
    w "g" (mbCol s) r = w "h" "m" (pkVal c s r) ∧ w "g" (qrCol s) r = w "h" "rank" (pkVal c s r) := by
  obtain ⟨hH, hH24, _, hG24, _⟩ := hb_lt hwf
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := posPull s) (find_g c) (find_h c)
    (pow_lt_p61 hG24) (h.2.1 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)))) r hr
    (by show envG (c := c) pub w r (psCol s) = _; rw [envG_ps pub w hs hr, hps])
  obtain ⟨hk, hm, hq⟩ := tup3 htup
  change Fp61.ofNat j = envG (c := c) pub w r (pkCol s) at hk
  change w "h" "m" j = envG (c := c) pub w r (mbCol s) at hm
  change w "h" "rank" j = envG (c := c) pub w r (qrCol s) at hq
  rw [envG_pk pub w hs hr] at hk
  rw [envG_mb pub w hs] at hm
  rw [envG_qr pub w hs] at hq
  have := ofNat_inj (Nat.lt_trans hj (pow_lt_p61 hH24))
    (Nat.lt_of_le_of_lt (Nat.le_trans (pkVal_le s r) hH) (pow_lt_p61 hH24)) hk
  subst this
  exact ⟨hm.symm, hq.symm⟩

/-- `neg{l}`: a used negated slot reads the model's bit of its key. -/
theorem neg_pull (h : Sat (D c) pub w) (hwf : c.wf = true) {l : Nat} (hl : l < c.nslots) {r : Nat}
    (hr : r < 1 <<< c.logG) (hns : nsVal c l r = 1) :
    w "g" (nbCol l) r = w "h" "m" (nkVal c l r) := by
  obtain ⟨hH, hH24, _, hG24, _⟩ := hb_lt hwf
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := negPull l) (find_g c) (find_h c)
    (pow_lt_p61 hG24) (h.2.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))) r hr
    (by show envG (c := c) pub w r (nsCol l) = _; rw [envG_ns pub w hl hr, hns])
  obtain ⟨hk, hm⟩ := tup2 htup
  change Fp61.ofNat j = envG (c := c) pub w r (nkCol l) at hk
  change w "h" "m" j = envG (c := c) pub w r (nbCol l) at hm
  rw [envG_nk pub w hl hr] at hk
  rw [envG_nb pub w hl] at hm
  have := ofNat_inj (Nat.lt_trans hj (pow_lt_p61 hH24))
    (Nat.lt_of_le_of_lt (Nat.le_trans (nkVal_le l r) hH) (pow_lt_p61 hH24)) hk
  subst this
  exact hm.symm

/-- `close`: the head of a firing instance is in the model. -/
theorem close_pull (h : Sat (D c) pub w) (hwf : c.wf = true) {r : Nat} (hr : r < 1 <<< c.logG)
    (hf : w "g" "fire" r = Fp61.ofNat 1) : w "h" "m" (hkVal c r) = Fp61.ofNat 1 := by
  obtain ⟨hH, hH24, _, hG24, _⟩ := hb_lt hwf
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := closePull) (find_g c) (find_h c)
    (pow_lt_p61 hG24) (h.2.1 _ List.mem_cons_self) r hr hf
  obtain ⟨hk, hm⟩ := tup2 htup
  change Fp61.ofNat j = envG (c := c) pub w r "hk" at hk
  change w "h" "m" j = Fp61.ofNat 1 at hm
  rw [envG_hk pub w hr] at hk
  have := ofNat_inj (Nat.lt_trans hj (pow_lt_p61 hH24))
    (Nat.lt_of_le_of_lt (Nat.le_trans (hkVal_le r) hH) (pow_lt_p61 hH24)) hk
  subst this; exact hm

/-- `need`: a needed fact is the head of a supporting instance at its own rank. -/
theorem need_pull (h : Sat (D c) pub w) (hwf : c.wf = true) {k : Nat} (hk : k < 1 <<< c.logH)
    (hn : w "h" "need" k = Fp61.ofNat 1) :
    ∃ r < 1 <<< c.logG, hkVal c r = k ∧ w "g" "sup" r = Fp61.ofNat 1 ∧ w "g" "hrank" r = w "h" "rank" k := by
  obtain ⟨hH, hH24, _, hG24, _⟩ := hb_lt hwf
  obtain ⟨r, hr, htup, _⟩ := logupPullSat_sound_row (p := needPull) (find_h c) (find_g c)
    (pow_lt_p61 hH24) (h.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) k hk hn
  obtain ⟨hhk, hs, hrk⟩ := tup3 htup
  change envG (c := c) pub w r "hk" = Fp61.ofNat k at hhk
  rw [envG_hk pub w hr] at hhk
  exact ⟨r, hr, ofNat_inj (Nat.lt_of_le_of_lt (Nat.le_trans (hkVal_le r) hH) (pow_lt_p61 hH24))
    (Nat.lt_trans hk (pow_lt_p61 hH24)) hhk, hs, hrk⟩

/-- `goal`: the goal key's bit is set. -/
theorem goal_pull (h : Sat (D c) pub w) (hwf : c.wf = true) :
    (pub "goal" "gk" 0).val < 1 <<< c.logH ∧ w "h" "m" (pub "goal" "gk" 0).val = Fp61.ofNat 1 := by
  obtain ⟨_, hH24, _, _, _⟩ := hb_lt hwf
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := goalPull) (find_goal c) (find_h c)
    (by show 2 < p61; decide) (h.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) 0
    (by show 0 < 2; decide) rfl
  obtain ⟨hk, hm⟩ := tup2 htup
  change Fp61.ofNat j = pub "goal" "gk" 0 at hk
  change w "h" "m" j = Fp61.ofNat 1 at hm
  have : (pub "goal" "gk" 0).val = j := by rw [← hk, val_ofNat (Nat.lt_trans hj (pow_lt_p61 hH24))]
  rw [this]; exact ⟨hj, hm⟩

private theorem sub_add_one (x : Fp61) :
    CommRingOps.sub (CommRingOps.sub (CommRingOps.add x (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero))
      (Fp61.ofNat 0)) (Fp61.ofNat 1) = x := by
  rw [LawfulCommRing.add_zero, zero_eq, LawfulCommRing.sub_zero]
  apply LawfulCommRing.add_right_cancel (c := Fp61.ofNat 1)
  rw [LawfulCommRing.sub_add_cancel]

theorem rank_lt (h : Sat (D c) pub w) (hwf : c.wf = true) {k : Nat} (hk : k < 1 <<< c.logH) :
    (w "h" "rank" k).val < 1 <<< c.logRange := by
  obtain ⟨_, hH24, _, _, hR24⟩ := hb_lt hwf
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rankBound) (find_h c) (find_rng c)
    (fun _ _ => rfl) (pow_lt_p61 hH24) (h.2.2.2 _ List.mem_cons_self) k hk rfl
  change gap < 1 <<< c.logRange at hgap
  change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (w "h" "rank" k)
    (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)) (Fp61.ofNat 0)) (Fp61.ofNat 1) = _ at he
  rw [sub_add_one] at he
  rw [he, val_ofNat (Nat.lt_trans hgap (pow_lt_p61 hR24))]; exact hgap

/-- `lt{s}`: on a supporting instance each used positive premise has a smaller rank. -/
theorem sp_lt (h : Sat (D c) pub w) (hwf : c.wf = true) {s : Nat} (hs : s < c.pslots) {r : Nat}
    (hr : r < 1 <<< c.logG) (hsp : w "g" (spCol s) r = Fp61.ofNat 1)
    (ha : (w "g" "hrank" r).val < 1 <<< c.logRange) (hb : (w "g" (qrCol s) r).val < 1 <<< c.logRange) :
    (w "g" (qrCol s) r).val < (w "g" "hrank" r).val := by
  obtain ⟨_, _, _, hG24, hR24⟩ := hb_lt hwf
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := ltBound s) (find_g c) (find_rng c)
    (fun _ _ => rfl) (pow_lt_p61 hG24)
    (h.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩))) r hr
    (by show envG (c := c) pub w r (spCol s) = _; rw [envG_sp pub w hs]; exact hsp)
  change gap < 1 <<< c.logRange at hgap
  change CommRingOps.sub (CommRingOps.sub (envG (c := c) pub w r "hrank") (envG (c := c) pub w r (qrCol s)))
    (Fp61.ofNat 1) = _ at he
  rw [envG_hrank, envG_qr pub w hs] at he
  exact lt_of_gap (pow_le hR24) ha hb hgap he

end Rows

/-! ### Instances and keys -/

section Inst
variable {c : StratCircuit}

theorem ruleAt_of {r : Nat} (hr : r < (instances c.prog).length) :
    ruleAt c r = some (instRule c.prog (instances c.prog)[r]) := by
  unfold ruleAt; rw [List.getElem?_eq_getElem hr]; rfl

theorem live_lt {r : Nat} (h : liveVal c r = 1) : r < (instances c.prog).length := by
  unfold liveVal at h; split at h
  · assumption
  · exact absurd h (by decide)

theorem live_of {r : Nat} (hr : r < (instances c.prog).length) : liveVal c r = 1 := by
  unfold liveVal; rw [ite_eq_left hr]

theorem ps_iff {r : Nat} {ru : Rule Fact} (h : ruleAt c r = some ru) (s : Nat) :
    psVal c s r = 1 ↔ s < ru.pos.length := by
  unfold psVal; rw [h]; simp only [Option.map, Option.getD]; split <;> simp_all
theorem ns_iff {r : Nat} {ru : Rule Fact} (h : ruleAt c r = some ru) (l : Nat) :
    nsVal c l r = 1 ↔ l < ru.neg.length := by
  unfold nsVal; rw [h]; simp only [Option.map, Option.getD]; split <;> simp_all
theorem hk_eq {r : Nat} {ru : Rule Fact} (h : ruleAt c r = some ru) : hkVal c r = keyOf c ru.head := by
  unfold hkVal; rw [h]; rfl
theorem pk_eq {r : Nat} {ru : Rule Fact} (h : ruleAt c r = some ru) {s : Nat} (hs : s < ru.pos.length) :
    pkVal c s r = keyOf c ru.pos[s] := by
  unfold pkVal; rw [h]; simp [List.getElem?_eq_getElem hs]
theorem nk_eq {r : Nat} {ru : Rule Fact} (h : ruleAt c r = some ru) {l : Nat} (hl : l < ru.neg.length) :
    nkVal c l r = keyOf c ru.neg[l] := by
  unfold nkVal; rw [h]; simp [List.getElem?_eq_getElem hl]

theorem key_lt {f : Fact} (hf : f ∈ herbrand c.prog) : keyOf c f < (herbrand c.prog).length :=
  List.idxOf_lt_length_of_mem hf
theorem get_key {f : Fact} (hf : f ∈ herbrand c.prog) : (herbrand c.prog)[keyOf c f]'(key_lt hf) = f :=
  List.getElem_idxOf (key_lt hf)
theorem key_get (hwf : c.wf = true) {k : Nat} (hk : k < (herbrand c.prog).length) :
    keyOf c (herbrand c.prog)[k] = k := by
  have hw : c.prog.wf = true := by
    simp only [StratCircuit.wf, Bool.and_eq_true] at hwf; exact hwf.1.1.1.1
  have ha : c.prog.arityOk = true := by
    simp only [Program.wf, Bool.and_eq_true] at hw; exact hw.1.1
  exact (herbrand_nodup c.prog ha).idxOf_getElem k hk

theorem prog_wf (hwf : c.wf = true) : c.prog.wf = true := by
  simp only [StratCircuit.wf, Bool.and_eq_true] at hwf; exact hwf.1.1.1.1

/-- A ground instance: its atoms lie in the Herbrand base, and its bodies fit the slots. -/
theorem inst_facts (hwf : c.wf = true) {ie : Nat × List Nat} (hie : ie ∈ instances c.prog) :
    (∀ a ∈ (instRule c.prog ie).head :: (instRule c.prog ie).pos ++ (instRule c.prog ie).neg,
      a ∈ herbrand c.prog) ∧
    (instRule c.prog ie).pos.length ≤ c.pslots ∧ (instRule c.prog ie).neg.length ≤ c.nslots := by
  obtain ⟨i, env⟩ := ie
  obtain ⟨hi, henv⟩ := mem_instances.mp hie
  have hcl := clauses_getD_mem hi
  have hcw := wf_clause (prog_wf hwf) hcl
  have hsl : (c.prog.clauses.getD i default).pos.length ≤ c.pslots ∧
      (c.prog.clauses.getD i default).neg.length ≤ c.nslots := by
    simp only [StratCircuit.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.2 _ hcl
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · let cl := c.prog.clauses.getD i default
    change a ∈ cl.head.ground c.prog.width (envFn env) :: (cl.pos.map (·.ground c.prog.width (envFn env)) ++
      cl.neg.map (·.ground c.prog.width (envFn env))) at ha
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha]; exact ground_mem_herbrand (hcw _ List.mem_cons_self) henv
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ground_mem_herbrand (hcw _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))) henv
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ground_mem_herbrand (hcw _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))) henv
  · simp only [instRule, Clause.ground, List.length_map]; exact hsl.1
  · simp only [instRule, Clause.ground, List.length_map]; exact hsl.2

end Inst

/-! ### The committed model is the perfect model -/

/-- The database the `m` column denotes. -/
def model (c : StratCircuit) (w : TableAssignment) : DB Fact :=
  fun f => decide (f ∈ herbrand c.prog) && (w "h" "m" (keyOf c f)).val == 1

section Model
variable {c : StratCircuit} {pub w : TableAssignment}

theorem model_iff {f : Fact} (hf : f ∈ herbrand c.prog) :
    model c w f = true ↔ w "h" "m" (keyOf c f) = Fp61.ofNat 1 := by
  unfold model
  simp only [hf, decide_true, Bool.true_and, beq_iff_eq]
  constructor
  · intro h; exact Fp61.ext h
  · intro h; rw [h]; rfl

theorem mem_edbFacts {f : Fact} : f ∈ edbFacts c pub ↔
    ∃ k, ∃ hk : k < (herbrand c.prog).length, (pub "h" "e" k).val = 1 ∧ (herbrand c.prog)[k] = f := by
  unfold edbFacts
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, hf⟩
    split at hf
    · rw [List.getElem?_eq_getElem hk] at hf; exact ⟨k, hk, by assumption, Option.some.inj hf⟩
    · cases hf
  · rintro ⟨k, hk, he, hf⟩
    exact ⟨k, hk, by simp only [he, ↓reduceIte, List.getElem?_eq_getElem hk, hf]⟩

/-- Well-founded support: every model fact is derivable in the reduct by the model. -/
theorem supported (h : Sat (D c) pub w) (hwf : c.wf = true) :
    ∀ n k, k < 1 <<< c.logH → (w "h" "rank" k).val = n → w "h" "m" k = Fp61.ofNat 1 →
      ∀ hk : k < (herbrand c.prog).length,
        Deriv (groundProgram c.prog (edbFacts c pub)) (fun b => model c w b = true) (herbrand c.prog)[k] := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih k hkH hn hm hk
  obtain ⟨hH, _, hG, _, _⟩ := hb_lt hwf
  rcases e_bit h hkH with he | he
  · -- a derived fact: its supporting instance
    obtain ⟨r, hr, hkr, hsup, hrank⟩ := need_pull h hwf hkH (need_of h hkH hm he)
    have hfire := sup_fire h hr hsup
    obtain ⟨hlive, hposm, hnegm⟩ := (fire_iff h hr).mp hfire
    have hrI := live_lt hlive
    have hru := ruleAt_of (c := c) hrI
    obtain ⟨hatoms, hpl, hnl⟩ := inst_facts hwf (List.getElem_mem hrI)
    have hrumem : instRule c.prog (instances c.prog)[r] ∈ groundProgram c.prog (edbFacts c pub) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem hrI, rfl⟩)
    generalize instRule c.prog (instances c.prog)[r] = ru at hru hatoms hpl hnl hrumem
    have hhead : ru.head = (herbrand c.prog)[k] := by
      have hh := hatoms _ List.mem_cons_self
      have h1 : (herbrand c.prog)[keyOf c ru.head]? = some ru.head := by
        rw [List.getElem?_eq_getElem (key_lt hh), get_key hh]
      rw [← hk_eq hru, hkr, List.getElem?_eq_getElem hk] at h1
      exact (Option.some.inj h1).symm
    rw [← hhead]
    refine Deriv.fire ru hrumem (fun b hb => ?_) (fun b hb => ?_)
    · obtain ⟨⟨l, hl⟩, rfl⟩ := List.mem_iff_get.mp hb
      have hb' : ru.neg[l] ∈ herbrand c.prog := hatoms _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
      have hnb := hnegm l (Nat.lt_of_lt_of_le hl hnl) ((ns_iff hru l).mpr hl)
      rw [neg_pull h hwf (Nat.lt_of_lt_of_le hl hnl) hr ((ns_iff hru l).mpr hl), nk_eq hru hl] at hnb
      intro hmod
      rw [show ru.neg.get ⟨l, hl⟩ = ru.neg[l] from rfl, model_iff hb', hnb] at hmod
      exact one_ne_zero hmod.symm
    · obtain ⟨⟨s, hs⟩, rfl⟩ := List.mem_iff_get.mp hb
      have hs' : s < c.pslots := Nat.lt_of_lt_of_le hs hpl
      have hb' : ru.pos[s] ∈ herbrand c.prog := hatoms _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
      have hps := (ps_iff hru s).mpr hs
      obtain ⟨hmb, hqr⟩ := pos_pull h hwf hs' hr hps
      rw [pk_eq hru hs] at hmb hqr
      have hmk : w "h" "m" (keyOf c ru.pos[s]) = Fp61.ofNat 1 := by rw [← hmb]; exact hposm s hs' hps
      have hsp : w "g" (spCol s) r = Fp61.ofNat 1 := by rw [sp_eq h hs' hr, hsup, hps, mul_one_l]
      have hkb := key_lt (c := c) hb'
      have hlt := sp_lt h hwf hs' hr hsp (by rw [hrank]; exact rank_lt h hwf hkH)
        (by rw [hqr]; exact rank_lt h hwf (Nat.lt_of_lt_of_le hkb hH))
      rw [hqr, hrank, hn] at hlt
      have := ih _ hlt (keyOf c ru.pos[s]) (Nat.lt_of_lt_of_le hkb hH) rfl hmk hkb
      rwa [get_key hb'] at this
  · -- an EDB fact
    have hedb : (herbrand c.prog)[k] ∈ edbFacts c pub := mem_edbFacts.mpr ⟨k, hk, by rw [he]; rfl, rfl⟩
    exact Deriv.fire ⟨(herbrand c.prog)[k], [], []⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hedb, rfl⟩))
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)

/-- Closure: everything derivable in the reduct by the model is in the model. -/
theorem closed (h : Sat (D c) pub w) (hwf : c.wf = true) {a : Fact}
    (hd : Deriv (groundProgram c.prog (edbFacts c pub)) (fun b => model c w b = true) a) : model c w a = true := by
  obtain ⟨hH, _, hG, _, _⟩ := hb_lt hwf
  induction hd with
  | fire ru hmem hneg _ ih =>
    rcases List.mem_append.mp hmem with he | hi
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      obtain ⟨k, hk, hek, rfl⟩ := mem_edbFacts.mp hf
      have hkH := Nat.lt_of_lt_of_le hk hH
      have hm := edb_in h hkH (Fp61.ext (by rw [hek]; rfl))
      show model c w (herbrand c.prog)[k] = true
      rw [model_iff (List.getElem_mem hk), key_get hwf hk]; exact hm
    · obtain ⟨ie, hie, rfl⟩ := List.mem_map.mp hi
      obtain ⟨r, hrI, rfl⟩ := List.mem_iff_getElem.mp hie
      have hru := ruleAt_of (c := c) hrI
      obtain ⟨hatoms, hpl, hnl⟩ := inst_facts hwf (List.getElem_mem hrI)
      have hr := Nat.lt_of_lt_of_le hrI hG
      have hfire : w "g" "fire" r = Fp61.ofNat 1 := by
        refine (fire_iff h hr).mpr ⟨live_of hrI, fun s hs hps => ?_, fun l hl hns => ?_⟩
        · have hs' := (ps_iff hru s).mp hps
          have hb' := hatoms _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem hs')))
          rw [(pos_pull h hwf hs hr hps).1, pk_eq hru hs']
          exact (model_iff hb').mp (ih _ (List.getElem_mem hs'))
        · have hl' := (ns_iff hru l).mp hns
          have hb' := hatoms _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.getElem_mem hl')))
          rw [neg_pull h hwf hl hr hns, nk_eq hru hl']
          rcases m_bit h (Nat.lt_of_lt_of_le (key_lt (c := c) hb') hH) with h0 | h1
          · exact h0
          · exact absurd ((model_iff hb').mpr h1) (hneg _ (List.getElem_mem hl'))
      have hm := close_pull h hwf hr hfire
      rw [hk_eq hru] at hm
      exact (model_iff (hatoms _ List.mem_cons_self)).mpr hm

theorem model_stable (h : Sat (D c) pub w) (hwf : c.wf = true) :
    Stable (groundProgram c.prog (edbFacts c pub)) (model c w) := by
  intro a
  constructor
  · intro ha
    have hmem : a ∈ herbrand c.prog := by
      unfold model at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
    obtain ⟨hH, _, _, _, _⟩ := hb_lt hwf
    have hk := key_lt (c := c) hmem
    have := supported h hwf _ (keyOf c a) (Nat.lt_of_lt_of_le hk hH) rfl ((model_iff hmem).mp ha) hk
    rwa [get_key hmem] at this
  · exact closed h hwf

end Model

/-- Every EDB fact a satisfying assignment carries is a fact of an input relation. -/
theorem edbFacts_inputs (c : StratCircuit) (hwf : c.wf = true) (pub w : TableAssignment)
    (h : Sat (compileStratDescriptor c) pub w) : ∀ f ∈ edbFacts c pub, c.prog.isInput f.1 = true := by
  intro f hf
  obtain ⟨k, hk, hek, rfl⟩ := mem_edbFacts.mp hf
  obtain ⟨hH, _, _, _, _⟩ := hb_lt hwf
  have := edb_input h (Nat.lt_of_lt_of_le hk hH) (Fp61.ext (by rw [hek]; rfl))
  unfold edbOkVal at this
  rw [List.getElem?_eq_getElem hk] at this
  simp only at this
  split at this
  · assumption
  · exact absurd this (by decide)

/-- **Soundness.** For a well-formed circuit whose program is stratified, a satisfying assignment
of `compileStratDescriptor c` puts its public goal in the perfect model of the program over its
public EDB. -/
theorem compileStratDescriptor_sound (c : StratCircuit) (hwf : c.wf = true) (hstrat : c.prog.stratOk = true)
    (pub w : TableAssignment) (h : Sat (compileStratDescriptor c) pub w) :
    perfectModel c.prog (edbFacts c pub) (goalFact c pub) = true := by
  rw [← perfect_unique (prog_wf hwf) hstrat _ (model c w) (model_stable h hwf)]
  obtain ⟨hgk, hm⟩ := goal_pull h hwf
  have hgkH := m_valid h hgk hm
  unfold goalFact
  rw [List.getElem?_eq_getElem hgkH, Option.getD_some, model_iff (List.getElem_mem hgkH), key_get hwf hgkH]
  exact hm

end Dsig.Emit.Strat.Sound

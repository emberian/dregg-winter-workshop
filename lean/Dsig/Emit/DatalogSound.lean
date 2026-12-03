import Dsig.Emit.DatalogDescriptor
import Dsig.Ir.LogUpBridge

/-! # Soundness of the `datalog` descriptor generator

`compileDatalogDescriptor_sound`: for a well-formed circuit `c`, every assignment satisfying
`compileDatalogDescriptor c` makes its public goal (`goalFact c pub`) derivable from its public
EDB (`edbFacts c pub`) under `c.prog`, in the sense of `Dsig.Datalog.Positive.Derives` (the least
model, `derives_iff_least_model`).

The proof reads each row's fact off `hr`, `h*` and shows by strong induction on the row's
range-checked `rank` that every row with `hr ≠ 0` holds a derivable fact: an EDB row holds an EDB
fact; a rule row holds the rule's head under its variables, and each body slot is pulled from a
row of strictly smaller rank whose `hr` is the body relation (`≥ 1`).

Falsifiers: `falsifier_datalog_drop_lt` (without the `lt*` bounds a fact derives itself) and
`falsifier_datalog_drop_act` (without `act` an inactive row asserts any fact). -/
namespace Dsig.Emit.Datalog.Sound

open Dsig.Piop Dsig.Ir Dsig.Datalog.Positive Dsig.Emit.Datalog

set_option autoImplicit false

/-! ### Field facts -/

private theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x :=
  Fp61.ext (Nat.mod_eq_of_lt x.isLt)

private theorem val_ofNat {n : Nat} (h : n < p61) : (Fp61.ofNat n).val = n := Nat.mod_eq_of_lt h

private theorem zero_eq : (Fp61.ofNat 0 : Fp61) = CommRingOps.zero := rfl

private theorem one_ne_zero : (Fp61.ofNat 1 : Fp61) ≠ Fp61.ofNat 0 := by decide

private theorem eq_of_sub {a b : Fp61} (h : CommRingOps.sub a b = Fp61.ofNat 0) : a = b :=
  LawfulCommRing.eq_of_sub_eq_zero h

/-- `x · (1 - x) = 0` makes `x` a bit. -/
private theorem bit_of_bool {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0) : x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · exact .inl h0
  · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm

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

/-! ### The descriptor's tables -/

abbrev D (c : DatalogCircuit) : CanonicalDescriptor := compileDatalogDescriptor c

/-- The gates and the LogUp pulls of `d` hold: `Sat` without its buses and bounds. The row
lemmas below (`rule_row`, `edb_row`, `active`, `body_pull`, `goal_nz`, `goal_pull`) need only
this, so they also serve a descriptor with the same tables, gates and pulls and other bounds
(`Dsig.Horn.Gfp` drops the rank bounds). -/
def SatGP (d : CanonicalDescriptor) (pub w : TableAssignment) : Prop :=
  (∀ g ∈ d.polyGates, polyGateSat d pub w g = true) ∧ (∀ p ∈ d.logupPulls, logupPullSat d pub w p = true)

theorem Sat.gp {d : CanonicalDescriptor} {pub w : TableAssignment} (h : Sat d pub w) : SatGP d pub w :=
  ⟨h.1, h.2.1⟩

theorem find_fact (c : DatalogCircuit) :
    (D c).tables.find? (fun t => t.name == "fact") = some (factTable c) := rfl
theorem find_goal (c : DatalogCircuit) :
    (D c).tables.find? (fun t => t.name == "goal") = some (goalTable c) := rfl
theorem find_rng (c : DatalogCircuit) :
    (D c).tables.find? (fun t => t.name == "rng") = some (rngTable c) := rfl

private theorem find_of_all {s : String} {col : EmitColumn} (hc : col.name = s) : ∀ {l : List EmitColumn},
    (∀ x ∈ l, x.name = s → x = col) → col ∈ l → l.find? (fun x => x.name == s) = some col
  | [], _, hm => absurd hm List.not_mem_nil
  | x :: l, hall, hm => by
    by_cases hx : x.name = s
    · rw [List.find?_cons, show (x.name == s) = true from beq_iff_eq.mpr hx, hall x List.mem_cons_self hx]
    · rw [List.find?_cons, show (x.name == s) = false from beq_eq_false_iff_ne.mpr hx]
      refine find_of_all hc (fun y hy => hall y (List.mem_cons_of_mem _ hy)) ?_
      rcases List.mem_cons.mp hm with h | h
      · exact absurd (h ▸ hc) hx
      · exact h

private theorem head_pfx (p : String) (a : Char) (hp : p.toList.head? = some a) (n : Nat) :
    (p ++ toString n).toList.head? = some a := by
  rw [String.toList_append]
  cases hl : p.toList with
  | nil => rw [hl] at hp; cases hp
  | cons x xs => rw [hl] at hp; simpa using hp

private theorem head_ne {s t : String} {a b : Char} (hs : s.toList.head? = some a)
    (ht : t.toList.head? = some b) (hab : a ≠ b) : s ≠ t := by
  intro h; rw [h, ht] at hs; exact hab (Option.some.inj hs).symm

theorem head_ruleCol (i : Nat) : (ruleCol i).toList.head? = some 'r' := head_pfx "r" 'r' rfl i
theorem head_varCol (v : Nat) : (varCol v).toList.head? = some 'x' := head_pfx "x" 'x' rfl v
theorem head_hCol (j : Nat) : (hCol j).toList.head? = some 'h' := head_pfx "h" 'h' rfl j
theorem head_bCol (k : Nat) : (bCol k).toList.head? = some 'b' := head_pfx "b" 'b' rfl k
theorem head_brCol (k : Nat) : (brCol k).toList.head? = some 'b' := head_pfx "br" 'b' rfl k
theorem head_qCol (k : Nat) : (qCol k).toList.head? = some 'q' := head_pfx "q" 'q' rfl k
theorem head_mCol (k : Nat) : (mCol k).toList.head? = some 'm' := head_pfx "m" 'm' rfl k
theorem head_eaCol (j : Nat) : (eaCol j).toList.head? = some 'e' := head_pfx "ea" 'e' rfl j
theorem head_gaCol (j : Nat) : (gaCol j).toList.head? = some 'g' := head_pfx "ga" 'g' rfl j
theorem head_baCol (k j : Nat) : (baCol k j).toList.head? = some 'b' := by
  change ("ba" ++ toString k ++ "_" ++ toString j).toList.head? = some 'b'
  rw [String.toList_append, String.toList_append, String.toList_append]; rfl

/-- Public columns of the fact table start with `e`; every other column is committed and does
not. -/
theorem fact_col_cases {c : DatalogCircuit} {x : EmitColumn} (hx : x ∈ (factTable c).columns) :
    (∃ n, x = .pubCol n ∧ n.toList.head? = some 'e') ∨
      ∃ n, x = .committed n ∧ n.toList.head? ≠ some 'e' := by
  simp only [factTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_flatMap, List.not_mem_nil, or_false] at hx
  have ne {n : String} {a : Char} (h : n.toList.head? = some a) (ha : a ≠ 'e') : n.toList.head? ≠ some 'e' := by
    rw [h]; intro h'; exact ha (Option.some.inj h')
  rcases hx with ((((((h | h) | ⟨j, _, h⟩) | ⟨i, _, h⟩) | ⟨v, _, h⟩) | (h | h | h)) | ⟨j, _, h⟩) |
    ⟨k, _, (h | h | h | h) | ⟨j, _, h⟩⟩
  · exact .inl ⟨_, h, rfl⟩
  · exact .inl ⟨_, h, rfl⟩
  · exact .inl ⟨_, h.symm, head_eaCol j⟩
  · exact .inr ⟨_, h.symm, ne (head_ruleCol i) (by decide)⟩
  · exact .inr ⟨_, h.symm, ne (head_varCol v) (by decide)⟩
  · exact .inr ⟨_, h, by decide⟩
  · exact .inr ⟨_, h, by decide⟩
  · exact .inr ⟨_, h, by decide⟩
  · exact .inr ⟨_, h.symm, ne (head_hCol j) (by decide)⟩
  · exact .inr ⟨_, h, ne (head_bCol k) (by decide)⟩
  · exact .inr ⟨_, h, ne (head_brCol k) (by decide)⟩
  · exact .inr ⟨_, h, ne (head_qCol k) (by decide)⟩
  · exact .inr ⟨_, h, ne (head_mCol k) (by decide)⟩
  · exact .inr ⟨_, h.symm, ne (head_baCol k j) (by decide)⟩

section Env
variable {c : DatalogCircuit} (pub w : TableAssignment)

/-- The fact table's row environment. -/
abbrev envF (r : Nat) : String → Fp61 := evalEmitColAt (d := D c) pub w (factTable c) r
/-- The goal table's row environment. -/
abbrev envG (r : Nat) : String → Fp61 := evalEmitColAt (d := D c) pub w (goalTable c) r

theorem envF_w {s : String} (hs : s.toList.head? ≠ some 'e') (hm : EmitColumn.committed s ∈ (factTable c).columns)
    (r : Nat) : envF (c := c) pub w r s = w "fact" s r := by
  unfold envF evalEmitColAt
  rw [find_of_all (s := s) rfl (fun x hx hn => ?_) hm]
  · rfl
  · rcases fact_col_cases hx with ⟨n, rfl, hn'⟩ | ⟨n, rfl, _⟩
    · exact absurd (hn ▸ hn') hs
    · exact congrArg _ hn

theorem envF_pub {s : String} (hs : s.toList.head? = some 'e') (hm : EmitColumn.pubCol s ∈ (factTable c).columns)
    (r : Nat) : envF (c := c) pub w r s = pub "fact" s r := by
  unfold envF evalEmitColAt
  rw [find_of_all (s := s) rfl (fun x hx hn => ?_) hm]
  · rfl
  · rcases fact_col_cases hx with ⟨n, rfl, _⟩ | ⟨n, rfl, hn'⟩
    · exact congrArg _ hn
    · exact absurd (show n.toList.head? = some 'e' by rw [show n = s from hn]; exact hs) hn'

/-! #### Columns of the fact table -/

theorem mem_rule {i : Nat} (hi : i < c.prog.rules.length) :
    EmitColumn.committed (ruleCol i) ∈ (factTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))
theorem mem_var {v : Nat} (hv : v < c.vars) : EmitColumn.committed (varCol v) ∈ (factTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))))
theorem mem_hr : EmitColumn.committed "hr" ∈ (factTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
theorem mem_rank : EmitColumn.committed "rank" ∈ (factTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
theorem mem_h {j : Nat} (hj : j < c.prog.width) : EmitColumn.committed (hCol j) ∈ (factTable c).columns :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
theorem mem_slot {k : Nat} (hk : k < c.slots) {x : EmitColumn}
    (hx : x ∈ [EmitColumn.committed (bCol k), .committed (brCol k), .committed (qCol k), .committed (mCol k)] ++
      (List.range c.prog.width).map fun j => EmitColumn.committed (baCol k j)) :
    x ∈ (factTable c).columns :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hx⟩)
theorem mem_edb : EmitColumn.pubCol "edb" ∈ (factTable c).columns := by
  unfold factTable; simp
theorem mem_erel : EmitColumn.pubCol "erel" ∈ (factTable c).columns := by
  unfold factTable; simp
theorem mem_ea {j : Nat} (hj : j < c.prog.width) : EmitColumn.pubCol (eaCol j) ∈ (factTable c).columns :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))))

private theorem ne_e {n : String} {a : Char} (h : n.toList.head? = some a) (ha : a ≠ 'e') :
    n.toList.head? ≠ some 'e' := by
  rw [h]; intro h'; exact ha (Option.some.inj h')

theorem env_rule {i : Nat} (hi : i < c.prog.rules.length) (r : Nat) :
    envF (c := c) pub w r (ruleCol i) = w "fact" (ruleCol i) r :=
  envF_w pub w (ne_e (head_ruleCol i) (by decide)) (mem_rule hi) r
theorem env_var {v : Nat} (hv : v < c.vars) (r : Nat) :
    envF (c := c) pub w r (varCol v) = w "fact" (varCol v) r :=
  envF_w pub w (ne_e (head_varCol v) (by decide)) (mem_var hv) r
theorem env_hr (r : Nat) : envF (c := c) pub w r "hr" = w "fact" "hr" r :=
  envF_w pub w (by decide) mem_hr r
theorem env_rank (r : Nat) : envF (c := c) pub w r "rank" = w "fact" "rank" r :=
  envF_w pub w (by decide) mem_rank r
theorem env_h {j : Nat} (hj : j < c.prog.width) (r : Nat) :
    envF (c := c) pub w r (hCol j) = w "fact" (hCol j) r :=
  envF_w pub w (ne_e (head_hCol j) (by decide)) (mem_h hj) r
theorem env_b {k : Nat} (hk : k < c.slots) (r : Nat) :
    envF (c := c) pub w r (bCol k) = w "fact" (bCol k) r :=
  envF_w pub w (ne_e (head_bCol k) (by decide)) (mem_slot hk (by simp)) r
theorem env_br {k : Nat} (hk : k < c.slots) (r : Nat) :
    envF (c := c) pub w r (brCol k) = w "fact" (brCol k) r :=
  envF_w pub w (ne_e (head_brCol k) (by decide)) (mem_slot hk (by simp)) r
theorem env_q {k : Nat} (hk : k < c.slots) (r : Nat) :
    envF (c := c) pub w r (qCol k) = w "fact" (qCol k) r :=
  envF_w pub w (ne_e (head_qCol k) (by decide)) (mem_slot hk (by simp)) r
theorem env_ba {k j : Nat} (hk : k < c.slots) (hj : j < c.prog.width) (r : Nat) :
    envF (c := c) pub w r (baCol k j) = w "fact" (baCol k j) r :=
  envF_w pub w (ne_e (head_baCol k j) (by decide))
    (mem_slot hk (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) r
theorem env_edb (r : Nat) : envF (c := c) pub w r "edb" = pub "fact" "edb" r :=
  envF_pub pub w rfl mem_edb r
theorem env_erel (r : Nat) : envF (c := c) pub w r "erel" = pub "fact" "erel" r :=
  envF_pub pub w rfl mem_erel r
theorem env_ea {j : Nat} (hj : j < c.prog.width) (r : Nat) :
    envF (c := c) pub w r (eaCol j) = pub "fact" (eaCol j) r :=
  envF_pub pub w (head_eaCol j) (mem_ea hj) r

/-! #### Columns of the goal table -/

theorem envG_sel : envG (c := c) pub w 0 "sel" = Fp61.ofNat 1 := rfl
theorem envG_grel (r : Nat) : envG (c := c) pub w r "grel" = pub "goal" "grel" r := rfl
theorem envG_inv (r : Nat) : envG (c := c) pub w r "inv" = w "goal" "inv" r := rfl
theorem envG_ga {j : Nat} (hj : j < c.prog.width) (r : Nat) :
    envG (c := c) pub w r (gaCol j) = pub "goal" (gaCol j) r := by
  unfold envG evalEmitColAt
  rw [find_of_all (s := gaCol j) (l := (goalTable c).columns) rfl (fun x hx hn => ?_)
    (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))]
  · rfl
  · simp only [goalTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hx
    rcases hx with (h | h | h) | ⟨j', _, h⟩
    · subst h; exact absurd hn (head_ne (show ("sel").toList.head? = some 's' from rfl) (head_gaCol j) (by decide))
    · subst h; exact congrArg _ hn
    · subst h; exact absurd hn (head_ne (show ("inv").toList.head? = some 'i' from rfl) (head_gaCol j) (by decide))
    · subst h; exact congrArg _ hn

end Env

/-! ### Well-formedness, unpacked -/

theorem wf_rule {c : DatalogCircuit} (hwf : c.wf = true) {r : Rule} (hr : r ∈ c.prog.rules) :
    atomWf c r.head = true ∧ (∀ a ∈ r.body, atomWf c a = true) ∧ r.body.length ≤ c.slots := by
  simp only [DatalogCircuit.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact ⟨(hwf.1.1 r hr).1.1, (hwf.1.1 r hr).1.2, (hwf.1.1 r hr).2⟩

theorem wf_logRows {c : DatalogCircuit} (hwf : c.wf = true) : c.logRows ≤ 24 := by
  simp only [DatalogCircuit.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.2.2

theorem wf_logRange {c : DatalogCircuit} (hwf : c.wf = true) : c.logRange ≤ 24 := by
  simp only [DatalogCircuit.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.2.2

theorem atomWf_rel {c : DatalogCircuit} {a : Atom} (ha : atomWf c a = true) : 1 ≤ a.rel ∧ a.rel < p61 := by
  simp only [atomWf, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ⟨ha.1.1.1, ha.1.1.2⟩

theorem termAt_wf {c : DatalogCircuit} {a : Atom} (ha : atomWf c a = true) (j : Nat) :
    termWf c.vars (a.termAt j) = true := by
  simp only [atomWf, Bool.and_eq_true, List.all_eq_true] at ha
  unfold Atom.termAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : a.args[j]? with
  | none => rfl
  | some t => exact ha.2 t (List.mem_of_getElem? hj)

private theorem pow_lt_p61 {n : Nat} (hn : n ≤ 24) : 1 <<< n < p61 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hn
  unfold p61; omega

private theorem pow_le {n : Nat} (hn : n ≤ 24) : 1 <<< n ≤ 2 ^ 24 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) hn

/-! ### Row facts -/

section Rows
variable {c : DatalogCircuit} {pub w : TableAssignment}

/-- The values of a row's variable columns. -/
def envOf (w : TableAssignment) (r : Nat) (v : Nat) : Nat := (w "fact" (varCol v) r).val

/-- The fact a row holds. -/
def factOf (c : DatalogCircuit) (w : TableAssignment) (r : Nat) : Fact :=
  ((w "fact" "hr" r).val, (List.range c.prog.width).map fun j => (w "fact" (hCol j) r).val)

/-- The fact body slot `k` of a row names. -/
def bodyOf (c : DatalogCircuit) (w : TableAssignment) (r k : Nat) : Fact :=
  ((w "fact" (brCol k) r).val, (List.range c.prog.width).map fun j => (w "fact" (baCol k j) r).val)

private theorem one_eq : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl

theorem eval_sub_const_col (env : String → Fp61) (n : Nat) (x : String) :
    evalEmitExpr env (.sub (.const n) (.col x)) = CommRingOps.sub (Fp61.ofNat n) (env x) := rfl

theorem eval_act (env : String → Fp61) (n : Nat) (a b : EmitExpr) :
    evalEmitExpr env (.mul [.sub (.const n) a, b]) =
      CommRingOps.mul (CommRingOps.sub (Fp61.ofNat n) (evalEmitExpr env a))
        (CommRingOps.mul (evalEmitExpr env b) CommRingOps.one) := rfl

theorem eval_goal_gate (env : String → Fp61) (n : Nat) (s g i : String) :
    evalEmitExpr env (.mul [.col s, .sub (.mul [.col g, .col i]) (.const n)]) =
      CommRingOps.mul (env s) (CommRingOps.mul (CommRingOps.sub
        (CommRingOps.mul (env g) (CommRingOps.mul (env i) CommRingOps.one)) (Fp61.ofNat n)) CommRingOps.one) := rfl

theorem guarded_eval {env : String → Fp61} {nm sel : String} {e : EmitExpr}
    (h : evalEmitExpr env (guarded nm sel e).expr = Fp61.ofNat 0) (hs : env sel = Fp61.ofNat 1) :
    evalEmitExpr env e = Fp61.ofNat 0 := by
  change CommRingOps.mul (env sel) (CommRingOps.mul (evalEmitExpr env e) CommRingOps.one) = _ at h
  rw [hs, LawfulCommRing.mul_one, one_eq, LawfulCommRing.one_mul] at h
  exact h

theorem eval_sub_col {env : String → Fp61} {x : String} {e : EmitExpr}
    (h : evalEmitExpr env (.sub (.col x) e) = Fp61.ofNat 0) : env x = evalEmitExpr env e :=
  eq_of_sub h

theorem gate_zero (h : SatGP (D c) pub w) {g : EmitPolyGate} (hg : g ∈ (D c).polyGates)
    (ht : g.table = "fact") {r : Nat} (hr : r < 1 <<< c.logRows) :
    evalEmitExpr (envF (c := c) pub w r) g.expr = Fp61.ofNat 0 := by
  have hs := h.1 g hg
  unfold polyGateSat at hs
  rw [ht, find_fact] at hs
  exact eq_of_beq (List.all_eq_true.mp hs r (List.mem_range.mpr hr))

theorem eval_term {t : Term} (ht : termWf c.vars t = true) (r : Nat) :
    evalEmitExpr (envF (c := c) pub w r) (termExpr t) = Fp61.ofNat (t.eval (envOf w r)) := by
  cases t with
  | const n => rfl
  | var v =>
    show envF (c := c) pub w r (varCol v) = _
    rw [env_var pub w (of_decide_eq_true ht) r]
    exact (ofNat_val _).symm

theorem term_lt {t : Term} (ht : termWf c.vars t = true) (r : Nat) : t.eval (envOf w r) < p61 := by
  cases t with
  | const n => exact of_decide_eq_true ht
  | var v => exact (w "fact" (varCol v) r).isLt

private theorem mem_polyGates_rule {i : Nat} (hi : i < c.prog.rules.length) {g : EmitPolyGate}
    (hg : g ∈ ruleGates c.prog.width i (c.prog.rules.get ⟨i, hi⟩)) : g ∈ (D c).polyGates :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _, hg⟩))

/-- A rule row holds the rule's head, and each body slot is flagged and holds its body atom. -/
theorem rule_row (h : SatGP (D c) pub w) (hwf : c.wf = true) {i : Nat} (hi : i < c.prog.rules.length)
    {r : Nat} (hr : r < 1 <<< c.logRows) (hsel : w "fact" (ruleCol i) r = Fp61.ofNat 1) :
    factOf c w r = (c.prog.rules.get ⟨i, hi⟩).head.ground c.prog.width (envOf w r) ∧
      ∀ k (hk : k < (c.prog.rules.get ⟨i, hi⟩).body.length),
        w "fact" (bCol k) r = Fp61.ofNat 1 ∧
          bodyOf c w r k = ((c.prog.rules.get ⟨i, hi⟩).body.get ⟨k, hk⟩).ground c.prog.width (envOf w r) := by
  obtain ⟨hwh, hwb, hlen⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
  have hs : envF (c := c) pub w r (ruleCol i) = Fp61.ofNat 1 := by rw [env_rule pub w hi]; exact hsel
  have gz := fun {g : EmitPolyGate} (hg : g ∈ ruleGates c.prog.width i (c.prog.rules.get ⟨i, hi⟩)) =>
    gate_zero h (mem_polyGates_rule hi hg) (by
      simp only [ruleGates, bodyGates, guarded, List.mem_append, List.mem_cons, List.mem_map,
        List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> rfl) hr
  refine ⟨?_, fun k hk => ?_⟩
  · have hrel := eval_sub_col (guarded_eval (gz (List.mem_append_left _ (List.mem_append_left _
      List.mem_cons_self))) hs)
    rw [env_hr] at hrel
    unfold factOf Atom.ground
    rw [hrel]
    congr 1
    · exact val_ofNat (atomWf_rel hwh).2
    · refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have he := eval_sub_col (guarded_eval (gz (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, hj, rfl⟩)))) hs)
      rw [env_h pub w hj', eval_term (termAt_wf hwh j)] at he
      rw [he, val_ofNat (term_lt (termAt_wf hwh j) r)]
  · have hks : k < c.slots := Nat.lt_of_lt_of_le hk hlen
    have ha := hwb _ (List.get_mem (c.prog.rules.get ⟨i, hi⟩).body ⟨k, hk⟩)
    have hmem {g : EmitPolyGate} (hg : g ∈ bodyGates c.prog.width i k ((c.prog.rules.get ⟨i, hi⟩).body.get ⟨k, hk⟩)) :
        g ∈ ruleGates c.prog.width i (c.prog.rules.get ⟨i, hi⟩) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, hk⟩, List.mem_finRange _, hg⟩)
    refine ⟨?_, ?_⟩
    · have hb := guarded_eval (gz (hmem (List.mem_append_left _ List.mem_cons_self))) hs
      rw [eval_sub_const_col, env_b pub w hks] at hb
      exact (eq_of_sub hb).symm
    · have hrel := eval_sub_col (guarded_eval (gz (hmem (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self)))) hs)
      rw [env_br pub w hks] at hrel
      unfold bodyOf Atom.ground
      rw [hrel]
      congr 1
      · exact val_ofNat (atomWf_rel ha).2
      · refine List.map_congr_left fun j hj => ?_
        have hj' := List.mem_range.mp hj
        have he := eval_sub_col (guarded_eval (gz (hmem (List.mem_append_right _
          (List.mem_map.mpr ⟨j, hj, rfl⟩)))) hs)
        rw [env_ba pub w hks hj', eval_term (termAt_wf ha j)] at he
        rw [he, val_ofNat (term_lt (termAt_wf ha j) r)]

/-- An EDB row holds its public fact. -/
theorem edb_row (h : SatGP (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logRows)
    (hedb : pub "fact" "edb" r = Fp61.ofNat 1) :
    factOf c w r = ((pub "fact" "erel" r).val, (List.range c.prog.width).map fun j => (pub "fact" (eaCol j) r).val) := by
  have hs : envF (c := c) pub w r "edb" = Fp61.ofNat 1 := by rw [env_edb]; exact hedb
  have gz := fun {g : EmitPolyGate} (hg : g ∈ edbGates c.prog.width) =>
    gate_zero h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))) (by
      simp only [edbGates, guarded, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hg
      rcases hg with rfl | ⟨_, _, rfl⟩ <;> rfl) hr
  unfold factOf
  have hrel := eval_sub_col (guarded_eval (gz (List.mem_append_left _ List.mem_cons_self)) hs)
  rw [env_hr] at hrel
  rw [hrel]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have he := eval_sub_col (guarded_eval (gz (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))) hs)
  rw [env_h pub w (List.mem_range.mp hj)] at he
  rw [he]
  show (envF (c := c) pub w r (eaCol j)).val = _
  rw [env_ea pub w (List.mem_range.mp hj)]

private theorem bool_of_gate (h : SatGP (D c) pub w) {g : EmitPolyGate} (hg : g ∈ factBoolGates c)
    {col : String} (hgc : g = mkBoolGate g.name "fact" col) {r : Nat} (hr : r < 1 <<< c.logRows) :
    envF (c := c) pub w r col = Fp61.ofNat 0 ∨ envF (c := c) pub w r col = Fp61.ofNat 1 := by
  have hz := gate_zero h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hg)))) (by rw [hgc]; rfl) hr
  rw [hgc] at hz
  exact bit_of_bool hz

theorem rule_bit (h : SatGP (D c) pub w) {i : Nat} (hi : i < c.prog.rules.length) {r : Nat}
    (hr : r < 1 <<< c.logRows) :
    w "fact" (ruleCol i) r = Fp61.ofNat 0 ∨ w "fact" (ruleCol i) r = Fp61.ofNat 1 := by
  rw [← env_rule pub w hi]
  exact bool_of_gate h (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))) rfl hr

theorem edb_bit (h : SatGP (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logRows) :
    pub "fact" "edb" r = Fp61.ofNat 0 ∨ pub "fact" "edb" r = Fp61.ofNat 1 := by
  rw [← env_edb pub w]
  exact bool_of_gate h (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)) rfl hr

private theorem evalEmitAdd_zero {env : String → Fp61} :
    ∀ xs : List EmitExpr, (∀ x ∈ xs, evalEmitExpr env x = Fp61.ofNat 0) → evalEmitAdd env xs = Fp61.ofNat 0
  | [], _ => rfl
  | x :: xs, hx => by
    show CommRingOps.add (evalEmitExpr env x) (evalEmitAdd env xs) = _
    rw [hx x List.mem_cons_self, evalEmitAdd_zero xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)),
      zero_eq, LawfulCommRing.add_zero]

private theorem eval_sumE_zero {env : String → Fp61} (xs : List EmitExpr)
    (hx : ∀ x ∈ xs, evalEmitExpr env x = Fp61.ofNat 0) : evalEmitExpr env (sumE xs) = Fp61.ofNat 0 := by
  match xs, hx with
  | [], _ => rfl
  | [x], hx => exact hx x List.mem_cons_self
  | x :: y :: zs, hx => exact evalEmitAdd_zero _ hx

/-- `act`: a row with `hr ≠ 0` is a rule row or an EDB row. -/
theorem active (h : SatGP (D c) pub w) {r : Nat} (hr : r < 1 <<< c.logRows)
    (hnz : w "fact" "hr" r ≠ Fp61.ofNat 0) :
    (∃ i, ∃ _ : i < c.prog.rules.length, w "fact" (ruleCol i) r = Fp61.ofNat 1) ∨
      pub "fact" "edb" r = Fp61.ofNat 1 := by
  have hz := gate_zero (g := actGate c.prog.rules.length) h (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))) rfl hr
  unfold actGate at hz
  rw [eval_act] at hz
  change CommRingOps.mul _ (CommRingOps.mul (envF (c := c) pub w r "hr") CommRingOps.one) = _ at hz
  rw [LawfulCommRing.mul_one, env_hr] at hz
  rcases LawfulIntegralDomain.mul_eq_zero _ _ hz with h1 | h0
  · refine Classical.byContradiction fun hno => ?_
    simp only [not_or, not_exists] at hno
    have hS := eval_sumE_zero (env := envF (c := c) pub w r)
      ((List.range c.prog.rules.length).map (fun i => .col (ruleCol i)) ++ [.col "edb"]) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have hi' := List.mem_range.mp hi
          show envF (c := c) pub w r (ruleCol i) = _
          rw [env_rule pub w hi']
          exact (rule_bit h hi' hr).resolve_right (hno.1 i hi')
        · rw [List.mem_singleton.mp hx]
          show envF (c := c) pub w r "edb" = _
          rw [env_edb]
          exact (edb_bit h hr).resolve_right hno.2)
    rw [hS] at h1
    exact one_ne_zero (eq_of_sub h1)
  · exact absurd h0 hnz

/-! ### Buses and bounds -/

theorem body_pull (h : SatGP (D c) pub w) (hwf : c.wf = true) {k : Nat} (hk : k < c.slots) {r : Nat}
    (hr : r < 1 <<< c.logRows) (hb : w "fact" (bCol k) r = Fp61.ofNat 1) :
    ∃ j < 1 <<< c.logRows, factOf c w j = bodyOf c w r k ∧
      w "fact" "hr" j = w "fact" (brCol k) r ∧ w "fact" "rank" j = w "fact" (qCol k) r := by
  have hp : bodyPull c.prog.width k ∈ (D c).logupPulls :=
    List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (find_fact c) (find_fact c)
    (pow_lt_p61 (wf_logRows hwf)) (h.2 _ hp) r hr (by
      show envF (c := c) pub w r (bCol k) = _
      rw [env_b pub w hk]; exact hb)
  simp only [evalEmitTuple, bodyPull, hTuple, List.map_cons, List.map_append, List.map_map] at htup
  obtain ⟨hrel, hrest⟩ := List.cons.inj htup
  obtain ⟨hmid, hlast'⟩ := List.append_inj hrest (by simp)
  have hlast := (List.cons.inj hlast').1
  change envF (c := c) pub w j "hr" = envF (c := c) pub w r (brCol k) at hrel
  change envF (c := c) pub w j "rank" = envF (c := c) pub w r (qCol k) at hlast
  rw [env_hr, env_br pub w hk] at hrel
  rw [env_rank, env_q pub w hk] at hlast
  refine ⟨j, hj, ?_, hrel, hlast⟩
  unfold factOf bodyOf
  rw [hrel]
  congr 1
  refine List.map_congr_left fun jj hjj => ?_
  have hjj' := List.mem_range.mp hjj
  have hx := congrArg (fun l => l[jj]?) hmid
  simp only [List.getElem?_map, List.getElem?_range hjj', Option.map_some, Function.comp,
    Option.some.injEq] at hx
  change envF (c := c) pub w j (hCol jj) = envF (c := c) pub w r (baCol k jj) at hx
  rw [env_h pub w hjj', env_ba pub w hk hjj'] at hx
  rw [hx]

private theorem sub_add_one (x : Fp61) :
    CommRingOps.sub (CommRingOps.sub (CommRingOps.add x (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero))
      (Fp61.ofNat 0)) (Fp61.ofNat 1) = x := by
  rw [LawfulCommRing.add_zero, zero_eq, LawfulCommRing.sub_zero]
  apply LawfulCommRing.add_right_cancel (c := Fp61.ofNat 1)
  rw [LawfulCommRing.sub_add_cancel]

theorem rank_lt (h : Sat (D c) pub w) (hwf : c.wf = true) {r : Nat} (hr : r < 1 <<< c.logRows) :
    (w "fact" "rank" r).val < 1 <<< c.logRange := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := rankBound) (find_fact c) (find_rng c)
    (fun _ _ => rfl) (pow_lt_p61 (wf_logRows hwf)) (h.2.2.2 _ List.mem_cons_self) r hr rfl
  change CommRingOps.sub (CommRingOps.sub (CommRingOps.add (envF (c := c) pub w r "rank")
    (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)) (Fp61.ofNat 0)) (Fp61.ofNat 1) = _ at he
  rw [sub_add_one, env_rank] at he
  rw [he, val_ofNat (Nat.lt_trans hgap (pow_lt_p61 (wf_logRange hwf)))]
  exact hgap

theorem slot_lt (h : Sat (D c) pub w) (hwf : c.wf = true) {k : Nat} (hk : k < c.slots) {r : Nat}
    (hr : r < 1 <<< c.logRows) (hb : w "fact" (bCol k) r = Fp61.ofNat 1)
    (hq : (w "fact" (qCol k) r).val < 1 <<< c.logRange) :
    (w "fact" (qCol k) r).val < (w "fact" "rank" r).val := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row (bb := ltBound k) (find_fact c) (find_rng c)
    (fun _ _ => rfl) (pow_lt_p61 (wf_logRows hwf))
    (h.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))) r hr (by
      show envF (c := c) pub w r (bCol k) = _
      rw [env_b pub w hk]; exact hb)
  change CommRingOps.sub (CommRingOps.sub (envF (c := c) pub w r "rank") (envF (c := c) pub w r (qCol k)))
    (Fp61.ofNat 1) = _ at he
  rw [env_rank, env_q pub w hk] at he
  exact lt_of_gap (pow_le (wf_logRange hwf)) (rank_lt h hwf hr) hq hgap he

theorem goal_nz (h : SatGP (D c) pub w) : pub "goal" "grel" 0 ≠ Fp61.ofNat 0 := by
  intro h0
  have hs := h.1 goalGate (List.mem_append_right _ List.mem_cons_self)
  unfold polyGateSat at hs
  rw [show goalGate.table = "goal" from rfl, find_goal] at hs
  have hz := eq_of_beq (List.all_eq_true.mp hs 0 (List.mem_range.mpr (by show 0 < 2; decide)))
  unfold goalGate at hz
  rw [eval_goal_gate] at hz
  change CommRingOps.mul (envG (c := c) pub w 0 "sel") (CommRingOps.mul (CommRingOps.sub
    (CommRingOps.mul (envG (c := c) pub w 0 "grel") _) _) _) = _ at hz
  rw [envG_sel, envG_grel, h0, one_eq, LawfulCommRing.one_mul, LawfulCommRing.mul_one] at hz
  have h1 := eq_of_sub hz
  rw [zero_eq, (LawfulIntegralDomain.mul_eq_zero_iff _ _).mpr (Or.inl rfl)] at h1
  exact one_ne_zero h1.symm

theorem goal_pull (h : SatGP (D c) pub w) :
    ∃ j < 1 <<< c.logRows, factOf c w j = goalFact c pub := by
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_row (p := goalPull c.prog.width) (find_goal c) (find_fact c)
    (by show 2 < p61; decide) (h.2 _ (List.mem_append_right _ List.mem_cons_self)) 0
    (by show 0 < 2; decide) rfl
  simp only [evalEmitTuple, goalPull, hTuple, List.map_cons, List.map_map] at htup
  obtain ⟨hrel, hmid⟩ := List.cons.inj htup
  change envF (c := c) pub w j "hr" = envG (c := c) pub w 0 "grel" at hrel
  rw [env_hr, envG_grel] at hrel
  refine ⟨j, hj, ?_⟩
  unfold factOf goalFact
  rw [hrel]
  congr 1
  refine List.map_congr_left fun jj hjj => ?_
  have hjj' := List.mem_range.mp hjj
  have hx := congrArg (fun l => l[jj]?) hmid
  simp only [List.getElem?_map, List.getElem?_range hjj', Option.map_some, Function.comp,
    Option.some.injEq] at hx
  change envF (c := c) pub w j (hCol jj) = envG (c := c) pub w 0 (gaCol jj) at hx
  rw [env_h pub w hjj', envG_ga pub w hjj'] at hx
  rw [hx]

/-! ### The induction on rank -/

theorem row_derives (h : Sat (D c) pub w) (hwf : c.wf = true) :
    ∀ n r, r < 1 <<< c.logRows → (w "fact" "rank" r).val = n → w "fact" "hr" r ≠ Fp61.ofNat 0 →
      Derives c.prog (edbFacts c pub) (factOf c w r) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih r hr hn hnz
  rcases active (Sat.gp h) hr hnz with ⟨i, hi, hsel⟩ | hedb
  · obtain ⟨hhead, hbody⟩ := rule_row (Sat.gp h) hwf hi hr hsel
    obtain ⟨_, hwb, hlen⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
    rw [hhead]
    refine Derives.fire (envOf w r) (List.get_mem _ _) fun a ha => ?_
    obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨hb, hbf⟩ := hbody k hk
    have hks : k < c.slots := Nat.lt_of_lt_of_le hk hlen
    obtain ⟨j, hj, hfj, hjr, hjq⟩ := body_pull (Sat.gp h) hwf hks hr hb
    have hrel : (w "fact" (brCol k) r).val = ((c.prog.rules.get ⟨i, hi⟩).body.get ⟨k, hk⟩).rel :=
      congrArg Prod.fst hbf
    have hq : (w "fact" (qCol k) r).val < 1 <<< c.logRange := hjq ▸ rank_lt h hwf hj
    rw [← hbf, ← hfj]
    refine ih _ ?_ j hj rfl ?_
    · rw [hjq, ← hn]; exact slot_lt h hwf hks hr hb hq
    · intro h0
      have : (w "fact" (brCol k) r).val = 0 := by rw [← hjr, h0]; rfl
      have h1 := (atomWf_rel (hwb _ ha)).1
      omega
  · rw [edb_row (Sat.gp h) hr hedb]
    refine Derives.edb (List.mem_filterMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩)
    simp only [show (pub "fact" "edb" r).val = 1 by rw [hedb]; rfl, ↓reduceIte]

end Rows

/-- **Soundness.** A satisfying assignment of `compileDatalogDescriptor c` makes its public goal
derivable from its public EDB rows under `c.prog`. -/
theorem compileDatalogDescriptor_sound (c : DatalogCircuit) (hwf : c.wf = true) (pub w : TableAssignment)
    (h : Sat (compileDatalogDescriptor c) pub w) :
    Derives c.prog (edbFacts c pub) (goalFact c pub) := by
  obtain ⟨j, hj, hfj⟩ := goal_pull (Sat.gp h)
  rw [← hfj]
  refine row_derives h hwf _ j hj rfl fun h0 => goal_nz (Sat.gp h) ?_
  have := congrArg Prod.fst hfj
  unfold factOf goalFact at this
  simp only at this
  rw [h0] at this
  exact Fp61.ext (by rw [← this])

/-- The reachability fixture of `Dsig.Emit.DatalogDescriptor` is covered. -/
theorem pathCircuit_sound (pub w : TableAssignment) (h : Sat (compileDatalogDescriptor pathCircuit) pub w) :
    Derives pathCircuit.prog (edbFacts pathCircuit pub) (goalFact pathCircuit pub) :=
  compileDatalogDescriptor_sound pathCircuit rfl pub w h

/-! ### Falsifiers

`p(x) :- p(x).` over an empty EDB derives nothing (`selfLoop_underivable`). Each falsifier gives an
assignment that a descriptor missing one check accepts and the real descriptor rejects; both
checks are kernel evaluations of `checkSatBool`. -/

def selfLoopCircuit : DatalogCircuit :=
  { prog := ⟨1, [⟨⟨1, [.var 0]⟩, [⟨1, [.var 0]⟩]⟩]⟩, vars := 1, slots := 1, logRows := 1, logRange := 1 }

theorem selfLoop_underivable (f : Fact) : ¬ Derives selfLoopCircuit.prog [] f := by
  intro h
  induction h with
  | edb hf => exact absurd hf List.not_mem_nil
  | fire env hr _ ih =>
    rw [List.mem_singleton.mp hr] at ih
    exact ih _ List.mem_cons_self

private def two (a b : Nat) : List Fp61 := [Fp61.ofNat a, Fp61.ofNat b]

/-- No EDB rows; the goal is `p(5)`. -/
def selfLoopPub : FinAssign :=
  ⟨[("fact", "edb", two 0 0), ("fact", "erel", two 0 0), ("fact", "ea0", two 0 0),
    ("goal", "grel", two 1 0), ("goal", "ga0", two 5 0)]⟩

/-- Row 0 applies the rule to `x = 5` and pulls its own fact, at its own rank, as its body. -/
def selfPullWit : FinAssign :=
  ⟨[("fact", "r0", two 1 0), ("fact", "x0", two 5 0), ("fact", "hr", two 1 0), ("fact", "rank", two 0 0),
    ("fact", "mg", two 1 0), ("fact", "h0", two 5 0), ("fact", "b0", two 1 0), ("fact", "br0", two 1 0),
    ("fact", "q0", two 0 0), ("fact", "m0", two 1 0), ("fact", "ba0_0", two 5 0),
    ("goal", "inv", two 1 0), ("rng", "nr", two 2 0), ("rng", "nl0", two 0 0)]⟩

/-- Row 0 asserts `p(5)` without selecting a rule or the EDB. -/
def bareRowWit : FinAssign :=
  ⟨[("fact", "hr", two 1 0), ("fact", "h0", two 5 0), ("fact", "mg", two 1 0),
    ("goal", "inv", two 1 0), ("rng", "nr", two 2 0)]⟩

theorem selfLoop_public :
    edbFacts selfLoopCircuit selfLoopPub.toAssign = [] ∧ goalFact selfLoopCircuit selfLoopPub.toAssign = (1, [5]) := by
  constructor <;> rfl

/-- `compileDatalogDescriptor` without its `lt*` bounds. -/
def dropLt (c : DatalogCircuit) : CanonicalDescriptor :=
  { compileDatalogDescriptor c with beforeBounds := [rankBound] }

/-- `compileDatalogDescriptor` without its `act` gate. -/
def dropAct (c : DatalogCircuit) : CanonicalDescriptor :=
  { compileDatalogDescriptor c with
    polyGates := (compileDatalogDescriptor c).polyGates.filter (·.name != "act") }

private theorem forged {pub w : FinAssign} (hp : edbFacts selfLoopCircuit pub.toAssign = []) :
    ¬ Sat (compileDatalogDescriptor selfLoopCircuit) pub.toAssign w.toAssign := fun h => by
  have := compileDatalogDescriptor_sound selfLoopCircuit rfl _ _ h
  rw [hp] at this
  exact selfLoop_underivable _ this

/-- Without `lt*`, a fact is its own derivation. -/
theorem falsifier_datalog_drop_lt :
    checkSatBool (dropLt selfLoopCircuit) selfLoopPub.toAssign selfPullWit.toAssign = true ∧
    checkSatBool (compileDatalogDescriptor selfLoopCircuit) selfLoopPub.toAssign selfPullWit.toAssign = false ∧
    ¬ Sat (compileDatalogDescriptor selfLoopCircuit) selfLoopPub.toAssign selfPullWit.toAssign :=
  ⟨by rfl, by rfl, forged selfLoop_public.1⟩

/-- Without `act`, a row that is neither an EDB row nor a rule row holds any fact. -/
theorem falsifier_datalog_drop_act :
    checkSatBool (dropAct selfLoopCircuit) selfLoopPub.toAssign bareRowWit.toAssign = true ∧
    checkSatBool (compileDatalogDescriptor selfLoopCircuit) selfLoopPub.toAssign bareRowWit.toAssign = false ∧
    ¬ Sat (compileDatalogDescriptor selfLoopCircuit) selfLoopPub.toAssign bareRowWit.toAssign :=
  ⟨by rfl, by rfl, forged selfLoop_public.1⟩

end Dsig.Emit.Datalog.Sound

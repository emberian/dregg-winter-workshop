import Dsig.Emit.MacLink
import Dsig.Emit.MlDsa65ResidueSound
import Dsig.Tactics.StdAxioms

/-!
# `mldsa65_linked`: an ML-DSA-65 signature on a message that stays hidden

`mlDsa65ResidueDescriptor` proves knowledge of a signature on a public message representative `mu`.
A credential's `mu` is the same every time it is shown, so publishing it links the showings. Here `mu` is
committed instead, and tied by the MAC link (`Dsig.Emit.MacLink`) to the proof that computes it:
another proof holds the same 512 bits, and the two reveal equal MACs under challenges drawn after both
commitments.

The descriptor is `mlDsa65ResidueDescriptor` with the column `kin.mub` committed, the link's two tables,
its gates, pull and eval checks, and one more eval check,

    Σ_{n < 512} mub_n Y^n = Σ_{k < 512} x_k Y^k            (`iface`)

which says that the link's first four blocks are the bits of `mu`. Blocks 4 and 5 are free here; the
other proof holds zeros there, so equal MACs make them zero.

`mlDsa65Linked_sound`: for a satisfying assignment whose public columns hold `A = NTT⁻¹(aHat)`, `t1`,
the challenges and the revealed MACs, there is a 64-byte `mu` whose bits are the link's first four
blocks, `verifyDecoded 2` accepts the witness's signature on `mu`, and every revealed MAC is the MAC of
the link's blocks under the committed mask.
-/

namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Two descriptors that read the same values -/

section bridge
variable {d d' : CanonicalDescriptor} {pub w pub' w' : TableAssignment}

/-- Both descriptors have a table named `n`, with as many rows and the same value in every column of
every row, each under its own assignment. -/
def SameTable (d d' : CanonicalDescriptor) (pub w pub' w' : TableAssignment) (n : String) : Prop :=
  ∃ t t', d.tables.find? (fun t => t.name == n) = some t ∧ d'.tables.find? (fun t => t.name == n) = some t' ∧
    t.logRows = t'.logRows ∧
    ∀ r, evalEmitColAt (d := d) pub w t r = evalEmitColAt (d := d') pub' w' t' r

theorem SameTable.gate {g : EmitPolyGate} (h : SameTable d d' pub w pub' w' g.table) :
    polyGateSat d pub w g = polyGateSat d' pub' w' g := by
  obtain ⟨t, t', h1, h2, hl, he⟩ := h
  unfold polyGateSat
  rw [h1, h2]
  simp only [hl, he]

theorem SameTable.source {s : EmitPullSource} (h : SameTable d d' pub w pub' w' s.table) :
    pullSourceEntries d pub w s = pullSourceEntries d' pub' w' s := by
  obtain ⟨t, t', h1, h2, hl, he⟩ := h
  unfold pullSourceEntries
  rw [h1, h2]
  simp only [Option.map_some, hl, he]

theorem sources_eq : ∀ (ss : List EmitPullSource), (∀ s ∈ ss, SameTable d d' pub w pub' w' s.table) →
    pullSourcesEntries d pub w ss = pullSourcesEntries d' pub' w' ss
  | [], _ => rfl
  | s :: ss, h => by
    rw [pullSourcesEntries_cons, pullSourcesEntries_cons, (h s List.mem_cons_self).source,
      sources_eq ss fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem pull_eq {p : EmitLogUpPull} (hs : ∀ s ∈ p.sources, SameTable d d' pub w pub' w' s.table)
    (ht : SameTable d d' pub w pub' w' p.target) : logupPullSat d pub w p = logupPullSat d' pub' w' p := by
  obtain ⟨t, t', h1, h2, hl, he⟩ := ht
  have hr : (fun j => (evalEmitExpr (evalEmitColAt (d := d) pub w t j) (.col p.multiplicity),
      evalEmitTuple (evalEmitColAt (d := d) pub w t j) p.targetTuple)) =
      fun j => (evalEmitExpr (evalEmitColAt (d := d') pub' w' t' j) (.col p.multiplicity),
        evalEmitTuple (evalEmitColAt (d := d') pub' w' t' j) p.targetTuple) := funext fun j => by rw [he j]
  unfold logupPullSat
  rw [sources_eq _ hs, h1, h2]
  cases pullSourcesEntries d' pub' w' p.sources with
  | none => rfl
  | some es => simp only [hl, hr]

theorem SameTable.term {tm : EmitLinMemTerm} (h : SameTable d d' pub w pub' w' tm.table) :
    linmemTermCollect d pub w tm = linmemTermCollect d' pub' w' tm := by
  obtain ⟨t, t', h1, h2, hl, he⟩ := h
  unfold linmemTermCollect
  rw [h1, h2]
  simp only [hl, he]

theorem collect_eq (op : String) : ∀ (ts : List EmitLinMemTerm),
    (∀ tm ∈ ts, SameTable d d' pub w pub' w' tm.table) →
    collectLinMemOp d pub w op ts = collectLinMemOp d' pub' w' op ts
  | [], _ => rfl
  | tm :: ts, h => by
    simp only [collectLinMemOp, (h tm List.mem_cons_self).term,
      collect_eq op ts fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem bus_eq {b : EmitLinMemBus} (h : ∀ tm ∈ b.terms, SameTable d d' pub w pub' w' tm.table) :
    linmemBusSat d pub w b = linmemBusSat d' pub' w' b := by
  unfold linmemBusSat
  rw [collect_eq "push" _ h, collect_eq "pop" _ h]

theorem SameTable.poly {p : EmitEvalPoly} (h : SameTable d d' pub w pub' w' p.table) (e : Nat) :
    evalPolyCoeff d pub w p e = evalPolyCoeff d' pub' w' p e := by
  obtain ⟨t, t', h1, h2, hl, he⟩ := h
  unfold evalPolyCoeff findTable
  rw [h1, h2]
  simp only [hl, evalRowExp, evalRowVal, he]
  rfl

theorem term_eq {tm : EmitEvalTerm} (hp : SameTable d d' pub w pub' w' tm.poly.table)
    (hf : ∀ f, tm.factor = some f → SameTable d d' pub w pub' w' f.table) (n : Nat) :
    evalTermCoeff d pub w tm n = evalTermCoeff d' pub' w' tm n := by
  unfold evalTermCoeff
  cases hfac : tm.factor with
  | none => simp only [evalFactorCoeff, hp.poly]
  | some f => simp only [evalFactorCoeff, hp.poly, (hf f hfac).poly]

theorem check_eq (n : Nat) : ∀ (ts : List EmitEvalTerm),
    (∀ tm ∈ ts, SameTable d d' pub w pub' w' tm.poly.table ∧
      ∀ f, tm.factor = some f → SameTable d d' pub w pub' w' f.table) →
    ts.foldr (fun tm acc => add (evalTermCoeff d pub w tm n) acc) zero =
      ts.foldr (fun tm acc => add (evalTermCoeff d' pub' w' tm n) acc) zero
  | [], _ => rfl
  | tm :: ts, h => by
    simp only [List.foldr_cons]
    rw [term_eq (h tm List.mem_cons_self).1 (h tm List.mem_cons_self).2,
      check_eq n ts fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The tables a descriptor's constraints name are among `ns`. -/
def namesOk (d : CanonicalDescriptor) (ns : List String) : Bool :=
  d.polyGates.all (fun g => ns.contains g.table) &&
  d.logupPulls.all (fun p => ns.contains p.target && p.sources.all fun s => ns.contains s.table) &&
  d.linmemBuses.all (fun b => b.terms.all fun tm => ns.contains tm.table) &&
  d.evalChecks.all (fun c => c.terms.all fun tm => ns.contains tm.poly.table &&
    match tm.factor with | none => true | some f => ns.contains f.table) &&
  d.beforeBounds.isEmpty

/-- **A part of a satisfied descriptor, under another assignment that reads the same.** -/
theorem satEval_of_part (ns : List String) (hns : namesOk d ns = true)
    (hT : ∀ n ∈ ns, SameTable d d' pub w pub' w' n)
    (hg : ∀ g ∈ d.polyGates, g ∈ d'.polyGates) (hp : ∀ p ∈ d.logupPulls, p ∈ d'.logupPulls)
    (hb : ∀ b ∈ d.linmemBuses, b ∈ d'.linmemBuses) (hc : ∀ c ∈ d.evalChecks, c ∈ d'.evalChecks)
    (hs : SatEval d' pub' w') : SatEval d pub w := by
  unfold namesOk at hns
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hns
  obtain ⟨⟨⟨⟨ng, np⟩, nb⟩, nc⟩, n0⟩ := hns
  have mem : ∀ {s : String}, ns.contains s = true → SameTable d d' pub w pub' w' s := fun h =>
    hT _ (List.contains_iff_mem.1 h)
  refine ⟨⟨fun g h => ?_, fun p h => ?_, fun b h => ?_, fun b h => ?_⟩, fun c h n => ?_⟩
  · rw [(mem (ng g h)).gate]; exact hs.1.1 g (hg g h)
  · rw [pull_eq (fun s hs' => mem ((np p h).2 s hs')) (mem (np p h).1)]; exact hs.1.2.1 p (hp p h)
  · rw [bus_eq fun tm ht => mem (nb b h tm ht)]; exact hs.1.2.2.1 b (hb b h)
  · rw [n0] at h; cases h
  · rw [← hs.2 c (hc c h) n]
    refine check_eq n _ fun tm ht => ⟨mem (nc c h tm ht).1, fun f hf => ?_⟩
    have := (nc c h tm ht).2
    rw [hf] at this
    exact mem this

end bridge

/-! ## The descriptor -/

/-- A column with `mub` committed. -/
def hideMub (col : EmitColumn) : EmitColumn := if col.name == "mub" then .committed "mub" else col

/-- `kin` with the bits of `mu` committed. -/
def kinTableHidden : EmitTable :=
  { kinTable with columns := kinTable.columns.map hideMub }

/-- The link's repetitions: `2^-128` each. -/
def linkReps : Nat := 3

/-- `Σ_{n < 512} mub_n Y^n`. -/
def mubPoly : EmitEvalPoly := EmitEvalPoly.mk "kin" "ismu" "i" (.col "mub")

/-- Block `j` of the link's bits. -/
def xPoly (j : Nat) : EmitEvalPoly := MacLink.lpoly (MacLink.bkCol j) "e128" (.col "x")

/-- The bits of `mu` are the link's first four blocks. -/
def ifaceCheck : EmitEvalCheck :=
  { name := "iface"
    terms := { coeff := 1, shift := 0, factor := none, poly := mubPoly } ::
      (List.range 4).map fun j =>
        { coeff := p61 - 1, shift := 128 * j, factor := none, poly := xPoly j } }

def mlDsa65LinkedDescriptor : CanonicalDescriptor :=
  let r := mlDsa65ResidueDescriptor
  let l := MacLink.linkDescriptor linkReps
  { tables := r.tables.map (fun t => if t.name == "kin" then kinTableHidden else t) ++ l.tables
    polyGates := r.polyGates ++ l.polyGates
    logupPulls := r.logupPulls ++ l.logupPulls
    linmemBuses := r.linmemBuses
    beforeBounds := []
    keccakCalls := []
    evalChecks := r.evalChecks ++ ifaceCheck :: l.evalChecks
    secondPhase := l.secondPhase }

#guard (validateDescriptor mlDsa65LinkedDescriptor).isOk
#guard (validateEvalChecks mlDsa65LinkedDescriptor).isOk
#guard (validateSecondPhase mlDsa65LinkedDescriptor).isOk

/-! ## Its two parts -/

abbrev DLk : CanonicalDescriptor := mlDsa65LinkedDescriptor

/-- The public columns of the residue descriptor, with `mu`'s bits read from the witness. -/
def promote (pub w : TableAssignment) : TableAssignment := fun tn cn r =>
  if tn == "kin" && cn == "mub" then w tn cn r else pub tn cn r

theorem hideMub_name (col : EmitColumn) : (hideMub col).name = col.name := by
  unfold hideMub
  by_cases h : col.name = "mub"
  · rw [h]; rfl
  · rw [show (col.name == "mub") = false by simpa using h]; rfl

theorem find_map_mub (cs : List EmitColumn) (cn : String) :
    (cs.map hideMub).find? (fun c => c.name == cn) = (cs.find? fun c => c.name == cn).map hideMub := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.map_cons, List.find?_cons, hideMub_name]
    cases a.name == cn with
    | true => rfl
    | false => exact ih

/-- The only column of `kin` named `mub` is the public one. -/
theorem kin_mub : ∀ col ∈ kinTable.columns, col.name = "mub" → col = .pubCol "mub" := by
  intro col h hn
  simp only [kinTable, names, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl | rfl) | ⟨a, ⟨n, hn4, rfl⟩, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd hn (by decide)
    | (have h4 := List.mem_range.1 hn4
       obtain h | h | h | h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
       all_goals (subst h; exact absurd hn (by decide)))

theorem kin_same (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := mlDsa65ResidueDescriptor) (promote pub w) w kinTable r =
      evalEmitColAt (d := DLk) pub w kinTableHidden r := by
  funext cn
  unfold evalEmitColAt kinTableHidden
  simp only
  rw [find_map_mub]
  cases hf : kinTable.columns.find? (fun c => c.name == cn) with
  | none => rfl
  | some col =>
    have hmem := List.mem_of_find?_eq_some hf
    simp only [Option.map_some]
    by_cases hn : col.name = "mub"
    · have := kin_mub col hmem hn
      subst this
      rfl
    · have hb : (col.name == "mub") = false := by simpa using hn
      rw [show hideMub col = col by unfold hideMub; rw [hb]; rfl]
      cases col with
      | pubCol n =>
        have : (n == "mub") = false := hb
        simp [promote, this]
      | _ => rfl

theorem other_same (d d' : CanonicalDescriptor) (pub w : TableAssignment) (t : EmitTable) (h : t.name ≠ "kin")
    (r : Nat) : evalEmitColAt (d := d) (promote pub w) w t r = evalEmitColAt (d := d') pub w t r := by
  funext cn
  have hb : (t.name == "kin") = false := by simpa using h
  unfold evalEmitColAt
  cases t.columns.find? (fun c => c.name == cn) with
  | none => rfl
  | some col => cases col <;> simp [promote, hb]

def residueNames : List String :=
  ["z", "h", "hr", "kin", "kout", "st", "sp", "sb", "pa", "pt", "kf", "kpin", "kpout"]

set_option maxRecDepth 100000 in
theorem residue_names : namesOk mlDsa65ResidueDescriptor residueNames = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem link_names : namesOk (MacLink.linkDescriptor linkReps) ["link", "rng"] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The signature part**: the residue descriptor holds, with the committed bits as its public `mu`. -/
theorem residue_of_linked {pub w : TableAssignment} (hs : SatEval DLk pub w) :
    SatEval mlDsa65ResidueDescriptor (promote pub w) w := by
  refine satEval_of_part (d' := DLk) (pub' := pub) (w' := w) residueNames residue_names (fun n hn => ?_)
    (fun g h => List.mem_append_left _ h) (fun g h => List.mem_append_left _ h) (fun _ h => h)
    (fun g h => List.mem_append_left _ h) hs
  simp only [residueNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inl => exact ⟨kinTable, kinTableHidden, rfl, rfl, rfl, kin_same pub w⟩
  all_goals exact ⟨_, _, rfl, rfl, rfl, other_same _ _ pub w _ (by decide)⟩

set_option maxRecDepth 100000 in
/-- **The link part.** -/
theorem link_of_linked {pub w : TableAssignment} (hs : SatEval DLk pub w) :
    SatEval (MacLink.linkDescriptor linkReps) pub w := by
  refine satEval_of_part (d' := DLk) (pub' := pub) (w' := w) ["link", "rng"] link_names (fun n hn => ?_)
    (fun g h => List.mem_append_right _ h) (fun g h => List.mem_append_right _ h) (fun _ h => nomatch h)
    (fun g h => List.mem_append_right _ (List.mem_cons_of_mem _ h)) hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> exact ⟨_, _, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## The bits of `mu` -/

/-- Coefficient `n < 512` of the `mub` polynomial is bit `n`. -/
theorem coeff_mub (pub w : TableAssignment) (n : Nat) (hn : n < 512) :
    evalPolyCoeff DLk pub w mubPoly n =
      w "kin" "mub" n := by
  unfold evalPolyCoeff
  have hf : findTable DLk "kin" = some kinTableHidden := rfl
  have hf' : findTable DLk mubPoly.table = some kinTableHidden := hf
  simp only [hf']
  have hrows : (1 <<< kinTableHidden.logRows) = 32768 := rfl
  rw [hrows]
  have he : ∀ r, r < 32768 → evalRowExp (d := DLk) pub w kinTableHidden mubPoly r = r := by
    intro r hr
    show (Fp61.ofNat r).val = r
    exact Nat.mod_eq_of_lt (Nat.lt_trans hr (by decide))
  rw [MacLink.sumF_single n 32768 (by omega) fun r hr hne => by rw [he r hr, ite_eq_right hne], he n (by omega), ite_eq_left rfl]
  show mul (Fp61.ofNat (((List.range kRowsN).map fun r => b2n (r < 512))[n]?.getD 0)) (w "kin" "mub" n) = _
  rw [List.getElem?_map, List.getElem?_range (show n < kRowsN from Nat.lt_trans hn (by decide))]
  simp only [Option.map_some, Option.getD_some, hn, decide_true, b2n, ↓reduceIte]
  exact LawfulCommRing.one_mul _

/-- Coefficient `n < 512` of the four shifted block polynomials is the link's bit `n`. -/
theorem coeff_x (pub w : TableAssignment) (j n : Nat) (hj : j < 4) (hn : n < 512) :
    evalTermCoeff DLk pub w { coeff := p61 - 1, shift := 128 * j, factor := none, poly := xPoly j } n =
      if n / 128 = j then mul (Fp61.ofNat (p61 - 1)) (w "link" "x" n) else zero := by
  have hS : SameTable DLk (MacLink.linkDescriptor linkReps) pub w pub w "link" :=
    ⟨_, _, rfl, rfl, rfl, fun _ => rfl⟩
  rw [term_eq (d' := MacLink.linkDescriptor linkReps) (pub' := pub) (w' := w) hS (fun f hf => by cases hf),
    MacLink.termCoeff_none _ _ _ _ rfl]
  simp only
  by_cases h1 : n < 128 * j
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, show xPoly j = MacLink.lpoly (MacLink.bkCol j) "e128" (.col "x") from rfl, MacLink.coeff_block linkReps pub w MacLink.linkCols_three j (by omega)]
    by_cases h2 : n / 128 = j
    · rw [ite_eq_left (show n - 128 * j < 128 by omega), ite_eq_left h2, show 128 * j + (n - 128 * j) = n by omega]
      congr 1
      exact (IntReflect.ofInt_val_self (w "link" "x" n)).symm
    · rw [ite_eq_right (show ¬ n - 128 * j < 128 by omega), ite_eq_right h2]
      exact mul_zero _

theorem mub_eq_x {pub w : TableAssignment} (hs : SatEval DLk pub w) (n : Nat) (hn : n < 512) :
    w "kin" "mub" n = w "link" "x" n := by
  have h := hs.2 ifaceCheck (List.mem_append_right _ List.mem_cons_self) n
  unfold evalCheckCoeff ifaceCheck at h
  simp only [List.foldr_cons, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.foldr_nil] at h
  have t0 : evalTermCoeff DLk pub w { coeff := 1, shift := 0, factor := none, poly := mubPoly } n = w "kin" "mub" n := by
    unfold evalTermCoeff
    rw [ite_eq_right (by simp)]
    rw [MacLink.sumF_single 0 _ (by omega) fun r _ hne => by
      simp only [evalFactorCoeff, ite_eq_right hne]; exact zero_mul _]
    simp only [evalFactorCoeff, ↓reduceIte, Nat.sub_zero]
    rw [coeff_mub pub w n hn]
    show mul (Fp61.ofNat 1) (mul one _) = _
    rw [LawfulCommRing.one_mul]; exact LawfulCommRing.one_mul _
  rw [t0, coeff_x pub w 0 n (by decide) hn, coeff_x pub w 1 n (by decide) hn, coeff_x pub w 2 n (by decide) hn,
    coeff_x pub w 3 n (by decide) hn] at h
  have key : add (w "kin" "mub" n) (mul (Fp61.ofNat (p61 - 1)) (w "link" "x" n)) = zero := by
    obtain hq | hq | hq | hq : n / 128 = 0 ∨ n / 128 = 1 ∨ n / 128 = 2 ∨ n / 128 = 3 := by omega
    all_goals
      simp (decide := true) only [hq, ↓reduceIte, zero_add, add_zero] at h
      exact h
  have hneg : add (mul (Fp61.ofNat (p61 - 1)) (w "link" "x" n)) (w "link" "x" n) = zero := by
    have h1 : add (Fp61.ofNat (p61 - 1)) (one : Fp61) = zero := by decide +kernel
    have := congrArg (fun z => mul z (w "link" "x" n)) h1
    simp only [right_distrib, LawfulCommRing.one_mul, zero_mul] at this
    exact this
  calc w "kin" "mub" n = add (w "kin" "mub" n) (add (mul (Fp61.ofNat (p61 - 1)) (w "link" "x" n)) (w "link" "x" n)) := by
        rw [hneg, add_zero]
    _ = add (add (w "kin" "mub" n) (mul (Fp61.ofNat (p61 - 1)) (w "link" "x" n))) (w "link" "x" n) := (add_assoc _ _ _).symm
    _ = w "link" "x" n := by rw [key, zero_add]

/-! ## Soundness -/

/-- The 64 bytes of `mu` a witness commits: byte `i`, bit `b` is the link's bit `8 i + b`. -/
def linkedMu (w : TableAssignment) : List UInt8 :=
  (List.range 64).map fun i => UInt8.ofNat (MacLink.bitsVal 8 fun b => MacLink.bitAt w "x" (8 * i + b))

theorem linkedMu_getD (w : TableAssignment) (i : Nat) (hi : i < 64) :
    ((linkedMu w).getD i 0).toNat = MacLink.bitsVal 8 fun b => MacLink.bitAt w "x" (8 * i + b) := by
  rw [linkedMu, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (MacLink.bitsVal_lt 8 _)

/-- **Soundness of `mldsa65_linked`.** The witness's signature verifies on the hidden `mu`, and the
revealed MACs are those of the link's blocks, the first four of which are the bits of `mu`
(`linkedMu`). That the mask and the bits were committed before the challenges is the protocol's
(`Dsig.Piop.Verifier.piop_sound_phase2`). -/
theorem mlDsa65Linked_sound {pub w : TableAssignment} (hs : SatEval mlDsa65LinkedDescriptor pub w)
    (aHat A : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub t1)
    (ch : Nat → Nat → Nat) (M : Nat → Nat)
    (hch : ∀ r, r < 3 → ∀ j, j < 6 → ch r j < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" (MacLink.aCol r) (128 * j + i) = Fp61.ofNat ((ch r j).testBit i).toNat)
    (hM : ∀ r, r < 3 → M r < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" "m" (128 * r + i) = Fp61.ofNat ((M r).testBit i).toNat) :
    verifyDecoded 2 aHat t1 (linkedMu w) (ctildeOf (promote pub w) w) (zResOf (promote pub w) w)
        (hintOf (promote pub w) w) = true ∧
      ∀ r, r < 3 → M r = MacLink.mac (ch r) (MacLink.xBlock w) (MacLink.maskOf w r) := by
  have hl := link_of_linked hs
  refine ⟨mlDsa65Residue_sound_witness (residue_of_linked hs) aHat A t1 (linkedMu w) hA hT ⟨by simp [linkedMu], ?_⟩,
    fun r hr => MacLink.link_mac linkReps pub w MacLink.linkCols_three hl (ch r) (M r) r hr (by omega) (hch r hr) (hM r hr)⟩
  intro n hn
  have h1 : promote pub w "kin" "mub" n = w "kin" "mub" n := rfl
  rw [h1, mub_eq_x hs n hn, linkedMu_getD w _ (by omega), MacLink.testBit_bitsVal,
    decide_eq_true (Nat.mod_lt n (by decide)), Bool.true_and, show 8 * (n / 8) + n % 8 = n by omega]
  have hbit := MacLink.zl_bit linkReps pub w hl.1 "x" "x_bool" List.mem_cons_self rfl n
    (Nat.lt_trans hn (by decide))
  rw [MacLink.zl_committed linkReps pub w "x" n rfl] at hbit
  apply Fp61.ext
  have hv : (w "link" "x" n).val = (MacLink.bitAt w "x" n).toNat := by exact_mod_cast hbit
  rw [hv]
  cases MacLink.bitAt w "x" n <;> rfl

#assert_std_axioms mlDsa65Linked_sound

end Dsig.Emit.MlDsa

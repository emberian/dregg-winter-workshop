import Dsig.Emit.FarkasSound
import Dsig.Tactics

/-! # Soundness of the `tropical_dual` descriptor generator

`compileTropicalDualDescriptor_cert`: whenever `1 ≤ logRange ≤ 24`, `logEdges ≤ 24`, and
`logNodes ≤ 24`, every satisfying assignment of `compileTropicalDualDescriptor logEdges logNodes
logRange` commits a `Dsig.Kripke.DualCert` for the public graph `tropicalGraph logEdges pub`,
endpoints `tropicalSrc pub` and `tropicalGoal pub`, accepted by `Dsig.Kripke.checkTropicalDualCert`
with goal potential `tropicalCost pub`.

`compileTropicalDualDescriptor_sound`: composing with `Dsig.Kripke.tropicalDualCert_exact_min_cost`,
`tropicalCost pub` is the exact minimum walk cost from `tropicalSrc pub` to `tropicalGoal pub` in
`tropicalGraph logEdges pub`:
* a walk of cost `tropicalCost pub` exists (`Walk g src goal cost`), and
* every walk from `src` to `goal` has cost at least `tropicalCost pub`.

`tropicalDualE16V8_sound` specializes this to the shipped `tropical_dual_e16_v8.dsig.cbor`
descriptor (`logEdges = 4`, `logNodes = 3`, `logRange = 10`).
-/
namespace Dsig.Emit.Certs.TropicalSound

open Dsig.Piop Dsig.Ir Dsig.Kripke Dsig.Emit.Certs Dsig.Emit.Certs.FarkasSound

set_option autoImplicit false

/-! ### Public graph, endpoints, and claimed cost -/

/-- The public weighted directed graph read from the `edge` table (`2^logEdges` edges). -/
def tropicalGraph (logEdges : Nat) (pub : TableAssignment) : Graph Nat :=
  Array.ofFn (n := 1 <<< logEdges) fun i =>
    ⟨(pub "edge" "src" i.val).val, (pub "edge" "dst" i.val).val, readInt (pub "edge" "w" i.val)⟩

/-- Public source vertex (`bnd.node[0]`). -/
def tropicalSrc (pub : TableAssignment) : Nat := (pub "bnd" "node" 0).val

/-- Public goal vertex (`bnd.node[1]`). -/
def tropicalGoal (pub : TableAssignment) : Nat := (pub "bnd" "node" 1).val

/-- Public claimed shortest-path cost (`bnd.val[1]`, read in the symmetric window). -/
def tropicalCost (pub : TableAssignment) : Int := readInt (pub "bnd" "val" 1)

theorem tropicalGraph_size (logEdges : Nat) (pub : TableAssignment) :
    (tropicalGraph logEdges pub).size = 1 <<< logEdges := by
  simp [tropicalGraph]

private theorem tropicalGraph_get (logEdges : Nat) (pub : TableAssignment)
    (e : Fin (tropicalGraph logEdges pub).size) :
    (tropicalGraph logEdges pub)[e] =
      ⟨(pub "edge" "src" e.val).val, (pub "edge" "dst" e.val).val,
        readInt (pub "edge" "w" e.val)⟩ := by
  change (tropicalGraph logEdges pub)[e.val]'e.isLt = _
  simp [tropicalGraph]

/-! ### Descriptor tables -/

section Tables
variable (logEdges logNodes logRange : Nat)

abbrev D : CanonicalDescriptor := compileTropicalDualDescriptor logEdges logNodes logRange

def edgeTable : EmitTable :=
  { name := "edge"
    logRows := logEdges
    columns := [.pubCol "src", .pubCol "dst", .pubCol "w",
      .committed "ps", .committed "pd", .committed "on"] }

def nodeTable : EmitTable :=
  { name := "node"
    logRows := logNodes
    columns := [.preprocessedIndex "id", .committed "pot",
      .committed "m_src", .committed "m_dst", .committed "m_end"] }

def bndTable : EmitTable :=
  { name := "bnd"
    logRows := 1
    columns := [.pubCol "node", .pubCol "val",
      .preprocessedValues "push" [1, 0], .preprocessedValues "pop" [0, 1]] }

def rngTable : EmitTable :=
  { name := "rng"
    logRows := logRange
    columns := [.preprocessedIndex "v", .committed "m_pot", .committed "m_w", .committed "m_edge"] }

theorem find_edge : (D logEdges logNodes logRange).tables.find? (fun t => t.name == "edge") =
    some (edgeTable logEdges) := rfl
theorem find_node : (D logEdges logNodes logRange).tables.find? (fun t => t.name == "node") =
    some (nodeTable logNodes) := rfl
theorem find_bnd : (D logEdges logNodes logRange).tables.find? (fun t => t.name == "bnd") =
    some bndTable := rfl
theorem find_rng : (D logEdges logNodes logRange).tables.find? (fun t => t.name == "rng") =
    some (rngTable logRange) := rfl

end Tables

/-! ### Gates, pulls, and bounds as row facts -/

section Rows
variable {logEdges logNodes logRange : Nat} {pub w : TableAssignment}

private theorem ofNat_val_self (x : Fp61) : Fp61.ofNat x.val = x := by
  apply Fp61.ext
  exact Nat.mod_eq_of_lt x.isLt

private theorem on_bool (h : Sat (D logEdges logNodes logRange) pub w) {e : Nat}
    (he : e < 1 <<< logEdges) :
    w "edge" "on" e = Fp61.ofNat 0 ∨ w "edge" "on" e = Fp61.ofNat 1 := by
  have hg := h.1 _ List.mem_cons_self
  unfold polyGateSat mkBoolGate at hg
  dsimp only at hg
  rw [find_edge logEdges logNodes logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg e (List.mem_range.mpr he))
  change CommRingOps.mul (w "edge" "on" e)
    (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "edge" "on" e)) CommRingOps.one) =
    CommRingOps.zero at hz
  rw [LawfulCommRing.mul_one] at hz
  by_cases h0 : w "edge" "on" e = CommRingOps.zero
  · exact .inl h0
  · have h1 : CommRingOps.sub (Fp61.ofNat 1) (w "edge" "on" e) = CommRingOps.zero :=
      LawfulIntegralDomain.mul_left_cancel h0 (by rw [LawfulCommRing.mul_zero]; exact hz)
    exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm

private theorem path_tight_fp (h : Sat (D logEdges logNodes logRange) pub w) {e : Nat}
    (he : e < 1 <<< logEdges) (hon : w "edge" "on" e = Fp61.ofNat 1) :
    CommRingOps.add (w "edge" "ps" e) (pub "edge" "w" e) = w "edge" "pd" e := by
  have hg := h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  unfold polyGateSat at hg
  dsimp only at hg
  rw [find_edge logEdges logNodes logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg e (List.mem_range.mpr he))
  change CommRingOps.mul (w "edge" "on" e)
    (CommRingOps.mul
      (CommRingOps.sub (CommRingOps.add (w "edge" "ps" e) (CommRingOps.add (pub "edge" "w" e) CommRingOps.zero))
        (w "edge" "pd" e))
      CommRingOps.one) = Fp61.ofNat 0 at hz
  rw [hon, LawfulCommRing.mul_one, LawfulCommRing.add_zero] at hz
  have h1 : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl
  rw [h1, LawfulCommRing.one_mul] at hz
  exact eq_of_sub hz

private theorem src_val_zero (h : Sat (D logEdges logNodes logRange) pub w) :
    pub "bnd" "val" 0 = Fp61.ofNat 0 := by
  have hg := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  unfold polyGateSat at hg
  dsimp only at hg
  rw [find_bnd logEdges logNodes logRange] at hg
  have hz := eq_of_beq (List.all_eq_true.mp hg 0 (by show 0 ∈ List.range 2; decide))
  change CommRingOps.mul (Fp61.ofNat 1) (CommRingOps.mul (pub "bnd" "val" 0) CommRingOps.one) =
    Fp61.ofNat 0 at hz
  have h1 : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl
  rw [h1, LawfulCommRing.one_mul, LawfulCommRing.mul_one] at hz
  exact hz

private theorem pot_src_pull (h : Sat (D logEdges logNodes logRange) pub w)
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) {e : Nat} (he : e < 1 <<< logEdges) :
    (pub "edge" "src" e).val < 1 <<< logNodes ∧
    w "edge" "ps" e = w "node" "pot" (pub "edge" "src" e).val := by
  have hp := h.2.1 _ List.mem_cons_self
  have hRows : pullSourceRows (D logEdges logNodes logRange)
      { name := "pot_src", source := "edge", target := "node", selector := .const 1,
        multiplicity := "m_src", sourceTuple := [.col "src", .col "ps"],
        targetTuple := [.col "id", .col "pot"] } < p61 := by
    show (1 <<< logEdges) + 0 < p61
    have := pow_lt_p61 (n := logEdges) (by omega)
    omega
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_source_row
    (hTgt := (rfl : findTable (D logEdges logNodes logRange) "node" = some (nodeTable logNodes)))
    hRows hp List.mem_cons_self
    (hSrc := (rfl : findTable (D logEdges logNodes logRange) "edge" = some (edgeTable logEdges)))
    e he rfl
  simp only [evalEmitTuple, List.map_cons, List.map_nil, List.cons.injEq, and_true] at htup
  change Fp61.ofNat j = pub "edge" "src" e ∧ w "node" "pot" j = w "edge" "ps" e at htup
  change j < 1 <<< logNodes at hj
  have hjv : (pub "edge" "src" e).val = j := by
    rw [← htup.1, ofNat_val_lt (Nat.lt_trans hj (pow_lt_p61 (by omega)))]
  rw [hjv]
  exact ⟨hj, htup.2.symm⟩

private theorem pot_dst_pull (h : Sat (D logEdges logNodes logRange) pub w)
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) {e : Nat} (he : e < 1 <<< logEdges) :
    (pub "edge" "dst" e).val < 1 <<< logNodes ∧
    w "edge" "pd" e = w "node" "pot" (pub "edge" "dst" e).val := by
  have hp := h.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hRows : pullSourceRows (D logEdges logNodes logRange)
      { name := "pot_dst", source := "edge", target := "node", selector := .const 1,
        multiplicity := "m_dst", sourceTuple := [.col "dst", .col "pd"],
        targetTuple := [.col "id", .col "pot"] } < p61 := by
    show (1 <<< logEdges) + 0 < p61
    have := pow_lt_p61 (n := logEdges) (by omega)
    omega
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_source_row
    (hTgt := (rfl : findTable (D logEdges logNodes logRange) "node" = some (nodeTable logNodes)))
    hRows hp List.mem_cons_self
    (hSrc := (rfl : findTable (D logEdges logNodes logRange) "edge" = some (edgeTable logEdges)))
    e he rfl
  simp only [evalEmitTuple, List.map_cons, List.map_nil, List.cons.injEq, and_true] at htup
  change Fp61.ofNat j = pub "edge" "dst" e ∧ w "node" "pot" j = w "edge" "pd" e at htup
  change j < 1 <<< logNodes at hj
  have hjv : (pub "edge" "dst" e).val = j := by
    rw [← htup.1, ofNat_val_lt (Nat.lt_trans hj (pow_lt_p61 (by omega)))]
  rw [hjv]
  exact ⟨hj, htup.2.symm⟩

private theorem pot_end_pull (h : Sat (D logEdges logNodes logRange) pub w)
    (hN : logNodes ≤ 24) {r : Nat} (hr : r < 2) :
    (pub "bnd" "node" r).val < 1 <<< logNodes ∧
    pub "bnd" "val" r = w "node" "pot" (pub "bnd" "node" r).val := by
  have hp := h.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hRows : pullSourceRows (D logEdges logNodes logRange)
      { name := "pot_end", source := "bnd", target := "node", selector := .const 1,
        multiplicity := "m_end", sourceTuple := [.col "node", .col "val"],
        targetTuple := [.col "id", .col "pot"] } < p61 := by
    show 2 + 0 < p61; decide
  obtain ⟨j, hj, htup, _⟩ := logupPullSat_sound_source_row
    (hTgt := (rfl : findTable (D logEdges logNodes logRange) "node" = some (nodeTable logNodes)))
    hRows hp List.mem_cons_self
    (hSrc := (rfl : findTable (D logEdges logNodes logRange) "bnd" = some bndTable))
    r hr rfl
  simp only [evalEmitTuple, List.map_cons, List.map_nil, List.cons.injEq, and_true] at htup
  change Fp61.ofNat j = pub "bnd" "node" r ∧ w "node" "pot" j = pub "bnd" "val" r at htup
  change j < 1 <<< logNodes at hj
  have hjv : (pub "bnd" "node" r).val = j := by
    rw [← htup.1, ofNat_val_lt (Nat.lt_trans hj (pow_lt_p61 (by omega)))]
  rw [hjv]
  exact ⟨hj, htup.2.symm⟩

private theorem two_mul_rangeHalf {logRange : Nat} (hR : 1 ≤ logRange) :
    2 * rangeHalf logRange = 1 <<< logRange := by
  unfold rangeHalf
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hR]

private theorem rangeHalf_le_pow23 {logRange : Nat} (hR24 : logRange ≤ 24) :
    rangeHalf logRange ≤ 2 ^ 23 := by
  unfold rangeHalf
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem window_bound_abs (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    {x : Fp61} {gap : Nat} (hgap : gap < 1 <<< logRange)
    (he : CommRingOps.sub
      (CommRingOps.sub
        (CommRingOps.add x (CommRingOps.add (Fp61.ofNat (rangeHalf logRange + 1)) CommRingOps.zero))
        (Fp61.ofNat 0))
      (Fp61.ofNat 1) = Fp61.ofNat gap) :
    (readInt x).natAbs ≤ rangeHalf logRange := by
  rw [sub_add_one] at he
  have hRp : 1 <<< logRange < p61 := pow_lt_p61 (by omega)
  have h2h : 2 * rangeHalf logRange = 1 <<< logRange := two_mul_rangeHalf hR1
  have hhp : rangeHalf logRange < p61 := by omega
  have hv : ((CommRingOps.add x (Fp61.ofNat (rangeHalf logRange))).val : Int) =
      ((Fp61.ofNat gap).val : Int) := congrArg (fun z : Fp61 => (z.val : Int)) he
  have h1 := cong_add_val x (Fp61.ofNat (rangeHalf logRange))
  rw [hv, ofNat_val_lt (Nat.lt_trans hgap hRp), ofNat_val_lt hhp] at h1
  have hr := window_read (by omega : gap < 2 * rangeHalf logRange) (rangeHalf_le_pow23 hR24) (cong_symm h1)
  omega

private theorem pot_abs_le (h : Sat (D logEdges logNodes logRange) pub w)
    (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    {u : Nat} (hu : u < 1 <<< logNodes) :
    (readInt (w "node" "pot" u)).natAbs ≤ rangeHalf logRange := by
  obtain ⟨gap, hgap, he⟩ := beforeBoundSat_sound_row
    (bb := windowBound "pot_range" "node" "pot" (rangeHalf logRange) "m_pot")
    (find_node logEdges logNodes logRange) (find_rng logEdges logNodes logRange)
    (fun _ _ => rfl) (pow_lt_p61 (n := logNodes) (by omega))
    (h.2.2.2 _ List.mem_cons_self) u hu rfl
  exact window_bound_abs hR1 hR24 hgap he

private theorem weight_abs_le (h : Sat (D logEdges logNodes logRange) pub w)
    (hE : logEdges ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    {e : Nat} (he : e < 1 <<< logEdges) :
    (readInt (pub "edge" "w" e)).natAbs ≤ rangeHalf logRange := by
  obtain ⟨gap, hgap, heq⟩ := beforeBoundSat_sound_row
    (bb := windowBound "w_range" "edge" "w" (rangeHalf logRange) "m_w")
    (find_edge logEdges logNodes logRange) (find_rng logEdges logNodes logRange)
    (fun _ _ => rfl) (pow_lt_p61 (n := logEdges) (by omega))
    (h.2.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)) e he rfl
  exact window_bound_abs hR1 hR24 hgap heq

private theorem sub_add_one_sub (a b c : Fp61) :
    CommRingOps.sub
      (CommRingOps.sub
        (CommRingOps.add a (CommRingOps.add b (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)))
        c)
      (Fp61.ofNat 1) =
    CommRingOps.sub (CommRingOps.add a b) c := by
  rw [LawfulCommRing.add_zero]
  have h1 : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := rfl
  rw [h1]
  apply LawfulCommRing.add_right_cancel (c := CommRingOps.one)
  rw [LawfulCommRing.sub_add_cancel]
  apply LawfulCommRing.add_right_cancel (c := c)
  rw [LawfulCommRing.sub_add_cancel, LawfulCommRing.add_assoc,
    LawfulCommRing.add_comm CommRingOps.one c, ← LawfulCommRing.add_assoc (CommRingOps.sub _ c),
    LawfulCommRing.sub_add_cancel, LawfulCommRing.add_assoc]

private theorem cong_sub_val (a b : Fp61) :
    Cong (CommRingOps.sub a b).val ((a.val : Int) - b.val) := by
  have h : (CommRingOps.sub a b).val = (a.val + p61 - b.val) % p61 := Fp61.sub_val a b
  have hb : b.val ≤ a.val + p61 := Nat.le_trans (Nat.le_of_lt b.isLt) (Nat.le_add_left _ _)
  rw [h]
  refine cong_trans (cong_mod (a.val + p61 - b.val)) ?_
  rw [Int.ofNat_sub hb, Int.natCast_add]
  exact ⟨1, by omega⟩

private theorem edge_feasible_int (h : Sat (D logEdges logNodes logRange) pub w)
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    {e : Nat} (he : e < 1 <<< logEdges) :
    readInt (w "node" "pot" (pub "edge" "dst" e).val) ≤
      readInt (w "node" "pot" (pub "edge" "src" e).val) + readInt (pub "edge" "w" e) := by
  obtain ⟨hsrcLt, hps⟩ := pot_src_pull h hE hN he
  obtain ⟨hdstLt, hpd⟩ := pot_dst_pull h hE hN he
  have hPsAbs := pot_abs_le h hN hR1 hR24 hsrcLt
  have hPdAbs := pot_abs_le h hN hR1 hR24 hdstLt
  have hWAbs := weight_abs_le h hE hR1 hR24 he
  obtain ⟨gap, hgap, heq⟩ := beforeBoundSat_sound_row
    (bb := rangeBound "edge_feasible" "edge" (.const 1) (.col "pd")
      (.add [.col "ps", .col "w", .const 1]) "m_edge")
    (find_edge logEdges logNodes logRange) (find_rng logEdges logNodes logRange)
    (fun _ _ => rfl) (pow_lt_p61 (n := logEdges) (by omega))
    (h.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) e he rfl
  change CommRingOps.sub
    (CommRingOps.sub
      (CommRingOps.add (w "edge" "ps" e)
        (CommRingOps.add (pub "edge" "w" e) (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero)))
      (w "edge" "pd" e))
    (Fp61.ofNat 1) = Fp61.ofNat gap at heq
  rw [sub_add_one_sub, hps, hpd] at heq
  change gap < 1 <<< logRange at hgap
  have hRp := pow_lt_p61 (n := logRange) (by omega)
  have hGapVal : ((CommRingOps.sub (CommRingOps.add (w "node" "pot" (pub "edge" "src" e).val)
      (pub "edge" "w" e)) (w "node" "pot" (pub "edge" "dst" e).val)).val : Int) = (gap : Int) := by
    rw [heq, ofNat_val_lt (Nat.lt_trans hgap hRp)]
  have hc1 := cong_sub_val (CommRingOps.add (w "node" "pot" (pub "edge" "src" e).val) (pub "edge" "w" e))
    (w "node" "pot" (pub "edge" "dst" e).val)
  rw [hGapVal] at hc1
  have hc2 := cong_add_val (w "node" "pot" (pub "edge" "src" e).val) (pub "edge" "w" e)
  have hc3 : Cong (gap : Int)
      (readInt (w "node" "pot" (pub "edge" "src" e).val) + readInt (pub "edge" "w" e) -
        readInt (w "node" "pot" (pub "edge" "dst" e).val)) := by
    have hsub : Cong
        (((CommRingOps.add (w "node" "pot" (pub "edge" "src" e).val) (pub "edge" "w" e)).val : Int) -
          ((w "node" "pot" (pub "edge" "dst" e).val).val : Int))
        (readInt (w "node" "pot" (pub "edge" "src" e).val) + readInt (pub "edge" "w" e) -
          readInt (w "node" "pot" (pub "edge" "dst" e).val)) := by
      have hLHS := cong_trans hc2 (cong_add (cong_symm (cong_readInt _)) (cong_symm (cong_readInt _)))
      have hRHS := cong_symm (cong_readInt (w "node" "pot" (pub "edge" "dst" e).val))
      obtain ⟨k1, hk1⟩ := hLHS
      obtain ⟨k2, hk2⟩ := hRHS
      exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
    exact cong_trans hc1 hsub
  have hh23 := rangeHalf_le_pow23 hR24
  have h2h := two_mul_rangeHalf hR1
  have hp := p61_big
  have hPow : (2 : Nat) ^ 23 * 6 < (2 : Nat) ^ 60 := by decide
  have heqZ := eq_of_cong_small hc3 (by omega)
  omega

private theorem edge_tight_int (h : Sat (D logEdges logNodes logRange) pub w)
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    {e : Nat} (he : e < 1 <<< logEdges) (hon : w "edge" "on" e = Fp61.ofNat 1) :
    readInt (w "node" "pot" (pub "edge" "dst" e).val) =
      readInt (w "node" "pot" (pub "edge" "src" e).val) + readInt (pub "edge" "w" e) := by
  obtain ⟨hsrcLt, hps⟩ := pot_src_pull h hE hN he
  obtain ⟨hdstLt, hpd⟩ := pot_dst_pull h hE hN he
  have hPsAbs := pot_abs_le h hN hR1 hR24 hsrcLt
  have hPdAbs := pot_abs_le h hN hR1 hR24 hdstLt
  have hWAbs := weight_abs_le h hE hR1 hR24 he
  have hfp := path_tight_fp h he hon
  rw [hps, hpd] at hfp
  have hval : ((CommRingOps.add (w "node" "pot" (pub "edge" "src" e).val) (pub "edge" "w" e)).val : Int) =
      ((w "node" "pot" (pub "edge" "dst" e).val).val : Int) :=
    congrArg (fun z : Fp61 => (z.val : Int)) hfp
  have hc1 := cong_add_val (w "node" "pot" (pub "edge" "src" e).val) (pub "edge" "w" e)
  rw [hval] at hc1
  have hc2 : Cong
      (readInt (w "node" "pot" (pub "edge" "dst" e).val))
      (readInt (w "node" "pot" (pub "edge" "src" e).val) + readInt (pub "edge" "w" e)) :=
    cong_trans (cong_readInt _) (cong_trans hc1
      (cong_add (cong_symm (cong_readInt _)) (cong_symm (cong_readInt _))))
  have hh23 := rangeHalf_le_pow23 hR24
  have hp := p61_big
  have hPow : (2 : Nat) ^ 23 * 4 < (2 : Nat) ^ 60 := by decide
  exact eq_of_cong_small hc2 (by omega)

/-! ### Flow conservation on the `path` LinMem bus and walk extraction -/

private theorem map_val_finRange : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.range_succ]
    have hcomp : (Fin.val ∘ Fin.castSucc : Fin n → Nat) = Fin.val := funext fun _ => rfl
    rw [hcomp, map_val_finRange n]
    rfl

private theorem map_filter_range_eq_finRange {α : Type} (n : Nat) (p : Nat → Bool) (f : Nat → α) :
    ((List.range n).filter p).map f =
      ((List.finRange n).filter (fun i => p i.val)).map (fun i => f i.val) := by
  rw [← map_val_finRange n, List.filter_map, List.map_map]
  rfl

private theorem count_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ (xs : List α) (a : α), (xs.map f).count (f a) = xs.count a
  | [], _ => rfl
  | x :: xs, a => by
    simp only [List.map_cons, List.count_cons, count_map_inj hf xs a]
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun heq => h (hf x a heq)
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem count_map_erase {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (v : β) :
    ∀ {xs : List α} {e : α}, e ∈ xs →
      (xs.map f).count v = ((xs.erase e).map f).count v + if f e == v then 1 else 0
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, e, h => by
    by_cases hx : x = e
    · subst hx
      simp only [List.erase_cons_head, List.map_cons, List.count_cons]
    · have hmem : e ∈ xs := by
        rcases List.mem_cons.mp h with h1 | h2
        · exact absurd h1.symm hx
        · exact h2
      have hne : (x == e) = false := beq_eq_false_iff_ne.mpr hx
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.count_cons, count_map_erase f v hmem]
      omega

/-- **Flow-balance path extraction.** Any finite multiset `S` of directed edges whose outgoing
    and incoming vertex multisets balance `s` against `goal` contains a walk `p` from `s` to
    `goal` of length at most `S.length` using only edges from `S`; if every edge in `S` is
    tight for a potential `pot`, then `pathCost g s goal p = some (pot goal - pot s)`. -/
theorem flow_extract_path (g : Graph Nat) (goal : Nat) :
    ∀ (n : Nat) (S : List (Fin g.size)) (s : Nat),
      S.length ≤ n →
      (∀ v : Nat,
        (S.map (fun e => g[e].dst) ++ [s]).count v =
        (S.map (fun e => g[e].src) ++ [goal]).count v) →
      ∃ p : List (Fin g.size),
        p.length ≤ S.length ∧
        (∀ e ∈ p, e ∈ S) ∧
        (∀ pot : Nat → Int,
          (∀ e ∈ S, pot g[e].dst = pot g[e].src + g[e].weight) →
          pathCost g s goal p = some (pot goal - pot s))
  | 0, S, s, hlen, hbal => by
    have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hS
    have hs := hbal s
    simp only [List.map_nil, List.nil_append, List.count_cons, List.count_nil, beq_self_eq_true,
      ↓reduceIte, Nat.zero_add] at hs
    have hsg : s = goal := by
      by_cases h : goal = s
      · exact h.symm
      · simp [beq_eq_false_iff_ne.mpr h] at hs
    subst hsg
    refine ⟨[], Nat.le_refl 0, fun _ h => absurd h List.not_mem_nil, fun pot _ => ?_⟩
    simp [pathCost]
  | n + 1, S, s, hlen, hbal => by
    by_cases hsg : s = goal
    · subst hsg
      refine ⟨[], Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, fun pot _ => ?_⟩
      simp [pathCost]
    · have hs := hbal s
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (Ne.symm hsg),
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hs
      have hpos : 0 < (S.map (fun e => g[e].src)).count s := by omega
      have hmemSrc : s ∈ S.map (fun e => g[e].src) := List.count_pos_iff.mp hpos
      obtain ⟨e, heS, heSrc⟩ := List.mem_map.mp hmemSrc
      let S' := S.erase e
      have hlen' : S'.length + 1 = S.length := by
        dsimp only [S']
        have := List.length_erase_of_mem heS
        have hposS : 0 < S.length := List.length_pos_of_mem heS
        omega
      have hbal' : ∀ v : Nat,
          (S'.map (fun x => g[x].dst) ++ [g[e].dst]).count v =
          (S'.map (fun x => g[x].src) ++ [goal]).count v := by
        intro v
        have hv := hbal v
        simp only [List.count_append, List.count_cons, List.count_nil, Nat.zero_add] at hv ⊢
        have hd := count_map_erase (fun x : Fin g.size => g[x].dst) v heS
        have hr := count_map_erase (fun x : Fin g.size => g[x].src) v heS
        change (S.map (fun x => g[x].dst)).count v =
          (S'.map (fun x => g[x].dst)).count v + if g[e].dst == v then 1 else 0 at hd
        change (S.map (fun x => g[x].src)).count v =
          (S'.map (fun x => g[x].src)).count v + if g[e].src == v then 1 else 0 at hr
        rw [hd, hr, heSrc] at hv
        omega
      obtain ⟨p', hpLen, hpSub, hpCost⟩ := flow_extract_path g goal n S' g[e].dst (by omega) hbal'
      refine ⟨e :: p', ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact heS
        · exact List.mem_of_mem_erase (hpSub x hx')
      · intro pot htight
        have hcost' := hpCost pot (fun x hx => htight x (List.mem_of_mem_erase hx))
        have hte := htight e heS
        simp only [pathCost, heSrc.symm, ↓reduceIte, hcost', Tropical.extend, Option.map_some]
        congr 1
        omega

private theorem selected_flow_balanced (h : Sat (D logEdges logNodes logRange) pub w) :
    let g := tropicalGraph logEdges pub
    let S : List (Fin g.size) :=
      (List.finRange g.size).filter fun e => w "edge" "on" e.val == Fp61.ofNat 1
    ∀ v : Nat,
      (S.map (fun e => g[e].dst) ++ [tropicalSrc pub]).count v =
      (S.map (fun e => g[e].src) ++ [tropicalGoal pub]).count v := by
  intro g S v
  have hbus := h.2.2.1 _ List.mem_cons_self
  unfold linmemBusSat at hbus
  simp only [D, compileTropicalDualDescriptor, Bool.and_eq_true] at hbus
  have hbus2 := hbus.2
  have hEdgeAll : (List.range (1 <<< logEdges)).all (fun r =>
      let wt := w "edge" "on" r
      wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true := by
    rw [List.all_eq_true]
    intro r hr
    rcases on_bool h (List.mem_range.mp hr) with h0 | h1
    · simp [h0]
    · simp [h1]
  have ht1 : linmemTermCollect (D logEdges logNodes logRange) pub w
      { op := "push", table := "edge", multiplicity := .col "on", tuple := [.col "dst"] } =
      some (((List.range (1 <<< logEdges)).filter fun r => w "edge" "on" r == Fp61.ofNat 1).map
        fun r => [pub "edge" "dst" r]) := by
    unfold linmemTermCollect
    rw [find_edge logEdges logNodes logRange]
    change (if ((List.range (1 <<< logEdges)).all fun r =>
        let wt := w "edge" "on" r; wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true then
      some (((List.range (1 <<< logEdges)).filter fun r => w "edge" "on" r == Fp61.ofNat 1).map
        fun r => [pub "edge" "dst" r])
      else none) = _
    rw [hEdgeAll]
    rfl
  have ht2 : linmemTermCollect (D logEdges logNodes logRange) pub w
      { op := "pop", table := "edge", multiplicity := .col "on", tuple := [.col "src"] } =
      some (((List.range (1 <<< logEdges)).filter fun r => w "edge" "on" r == Fp61.ofNat 1).map
        fun r => [pub "edge" "src" r]) := by
    unfold linmemTermCollect
    rw [find_edge logEdges logNodes logRange]
    change (if ((List.range (1 <<< logEdges)).all fun r =>
        let wt := w "edge" "on" r; wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true then
      some (((List.range (1 <<< logEdges)).filter fun r => w "edge" "on" r == Fp61.ofNat 1).map
        fun r => [pub "edge" "src" r])
      else none) = _
    rw [hEdgeAll]
    rfl
  have ht3 : linmemTermCollect (D logEdges logNodes logRange) pub w
      { op := "push", table := "bnd", multiplicity := .col "push", tuple := [.col "node"] } =
      some [[pub "bnd" "node" 0]] := by
    unfold linmemTermCollect
    rw [find_bnd logEdges logNodes logRange]
    change (if ((List.range 2).all fun r =>
        let wt := Fp61.ofNat (([1, 0] : List Nat)[r]?.getD 0)
        wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true then
      some (((List.range 2).filter fun r =>
        Fp61.ofNat (([1, 0] : List Nat)[r]?.getD 0) == Fp61.ofNat 1).map fun r => [pub "bnd" "node" r])
      else none) = _
    have h01 : ((List.range 2).all fun r =>
        let wt := Fp61.ofNat (([1, 0] : List Nat)[r]?.getD 0)
        wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true := by decide
    have hfilt : ((List.range 2).filter fun r =>
        Fp61.ofNat (([1, 0] : List Nat)[r]?.getD 0) == Fp61.ofNat 1) = [0] := by decide
    rw [h01, hfilt]
    rfl
  have ht4 : linmemTermCollect (D logEdges logNodes logRange) pub w
      { op := "pop", table := "bnd", multiplicity := .col "pop", tuple := [.col "node"] } =
      some [[pub "bnd" "node" 1]] := by
    unfold linmemTermCollect
    rw [find_bnd logEdges logNodes logRange]
    change (if ((List.range 2).all fun r =>
        let wt := Fp61.ofNat (([0, 1] : List Nat)[r]?.getD 0)
        wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true then
      some (((List.range 2).filter fun r =>
        Fp61.ofNat (([0, 1] : List Nat)[r]?.getD 0) == Fp61.ofNat 1).map fun r => [pub "bnd" "node" r])
      else none) = _
    have h01 : ((List.range 2).all fun r =>
        let wt := Fp61.ofNat (([0, 1] : List Nat)[r]?.getD 0)
        wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true := by decide
    have hfilt : ((List.range 2).filter fun r =>
        Fp61.ofNat (([0, 1] : List Nat)[r]?.getD 0) == Fp61.ofNat 1) = [1] := by decide
    rw [h01, hfilt]
    rfl
  let selR := (List.range (1 <<< logEdges)).filter fun r => w "edge" "on" r == Fp61.ofNat 1
  let pushes : List (List Fp61) := (selR.map fun r => [pub "edge" "dst" r]) ++ [[pub "bnd" "node" 0]]
  let pops : List (List Fp61) := (selR.map fun r => [pub "edge" "src" r]) ++ [[pub "bnd" "node" 1]]
  have hPushOp : collectLinMemOp (D logEdges logNodes logRange) pub w "push"
      [{ op := "push", table := "edge", multiplicity := .col "on", tuple := [.col "dst"] },
       { op := "pop", table := "edge", multiplicity := .col "on", tuple := [.col "src"] },
       { op := "push", table := "bnd", multiplicity := .col "push", tuple := [.col "node"] },
       { op := "pop", table := "bnd", multiplicity := .col "pop", tuple := [.col "node"] }] =
      some pushes := by
    simp only [collectLinMemOp, ht1, ht2, ht3, ht4, List.append_nil]
    rfl
  have hPopOp : collectLinMemOp (D logEdges logNodes logRange) pub w "pop"
      [{ op := "push", table := "edge", multiplicity := .col "on", tuple := [.col "dst"] },
       { op := "pop", table := "edge", multiplicity := .col "on", tuple := [.col "src"] },
       { op := "push", table := "bnd", multiplicity := .col "push", tuple := [.col "node"] },
       { op := "pop", table := "bnd", multiplicity := .col "pop", tuple := [.col "node"] }] =
      some pops := by
    simp only [collectLinMemOp, ht1, ht2, ht3, ht4, List.append_nil]
    rfl
  change (match collectLinMemOp (D logEdges logNodes logRange) pub w "push" _,
      collectLinMemOp (D logEdges logNodes logRange) pub w "pop" _ with
    | some ps, some qs => (ps ++ qs).all (fun tup => decide (ps.count tup = qs.count tup))
    | _, _ => false) = true at hbus2
  rw [hPushOp, hPopOp] at hbus2
  dsimp only at hbus2
  have hAllEq : ∀ tup : List Fp61, pushes.count tup = pops.count tup := by
    intro tup
    by_cases hmem : tup ∈ pushes ++ pops
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp hbus2 tup hmem)
    · have h1 : tup ∉ pushes := fun hm => hmem (List.mem_append_left _ hm)
      have h2 : tup ∉ pops := fun hm => hmem (List.mem_append_right _ hm)
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  have hSize : g.size = 1 <<< logEdges := tropicalGraph_size logEdges pub
  have hPushMap : pushes = (S.map (fun e => g[e].dst) ++ [tropicalSrc pub]).map fun x => [Fp61.ofNat x] := by
    simp only [pushes, selR, List.map_append, List.map_cons, List.map_nil, tropicalSrc, ofNat_val_self]
    congr 1
    rw [map_filter_range_eq_finRange]
    have hEqS : ((List.finRange (1 <<< logEdges)).filter fun i => w "edge" "on" i.val == Fp61.ofNat 1).map
          (fun i => [pub "edge" "dst" i.val]) =
        (S.map fun e => g[e].dst).map fun x => [Fp61.ofNat x] := by
      simp only [S, List.map_map, Function.comp_def]
      have hsub : ∀ (m : Nat) (hm : m = 1 <<< logEdges),
          ((List.finRange (1 <<< logEdges)).filter fun i => w "edge" "on" i.val == Fp61.ofNat 1).map
            (fun i => [pub "edge" "dst" i.val]) =
          ((List.finRange m).filter fun i => w "edge" "on" i.val == Fp61.ofNat 1).map
            (fun i => [Fp61.ofNat (pub "edge" "dst" i.val).val]) := by
        intro m hm; subst hm
        apply List.map_congr_left
        intro i _; rw [ofNat_val_self]
      rw [hsub g.size hSize]
      apply List.map_congr_left
      intro e _
      have hgDst : g[e].dst = (pub "edge" "dst" e.val).val := by
        rw [tropicalGraph_get]
      rw [hgDst]
    exact hEqS
  have hPopMap : pops = (S.map (fun e => g[e].src) ++ [tropicalGoal pub]).map fun x => [Fp61.ofNat x] := by
    simp only [pops, selR, List.map_append, List.map_cons, List.map_nil, tropicalGoal, ofNat_val_self]
    congr 1
    rw [map_filter_range_eq_finRange]
    have hEqS : ((List.finRange (1 <<< logEdges)).filter fun i => w "edge" "on" i.val == Fp61.ofNat 1).map
          (fun i => [pub "edge" "src" i.val]) =
        (S.map fun e => g[e].src).map fun x => [Fp61.ofNat x] := by
      simp only [S, List.map_map, Function.comp_def]
      have hsub : ∀ (m : Nat) (hm : m = 1 <<< logEdges),
          ((List.finRange (1 <<< logEdges)).filter fun i => w "edge" "on" i.val == Fp61.ofNat 1).map
            (fun i => [pub "edge" "src" i.val]) =
          ((List.finRange m).filter fun i => w "edge" "on" i.val == Fp61.ofNat 1).map
            (fun i => [Fp61.ofNat (pub "edge" "src" i.val).val]) := by
        intro m hm; subst hm
        apply List.map_congr_left
        intro i _; rw [ofNat_val_self]
      rw [hsub g.size hSize]
      apply List.map_congr_left
      intro e _
      have hgSrc : g[e].src = (pub "edge" "src" e.val).val := by
        rw [tropicalGraph_get]
      rw [hgSrc]
    exact hEqS
  by_cases hv : v < p61
  · have hEqTup := hAllEq [Fp61.ofNat v]
    rw [hPushMap, hPopMap] at hEqTup
    have hcount_lt : ∀ (xs : List Nat), (∀ x ∈ xs, x < p61) →
        (xs.map fun x => [Fp61.ofNat x]).count [Fp61.ofNat v] = xs.count v := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.count_cons, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
        have hxlt := hxs x List.mem_cons_self
        by_cases hxv : x = v
        · subst hxv; simp
        · have hne : ([Fp61.ofNat x] : List Fp61) ≠ [Fp61.ofNat v] := fun hEq =>
            hxv (ofNat_inj hxlt hv (List.cons.inj hEq).1)
          simp [beq_eq_false_iff_ne.mpr hxv, beq_eq_false_iff_ne.mpr hne]
    have hPushLt : ∀ x ∈ S.map (fun e => g[e].dst) ++ [tropicalSrc pub], x < p61 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1
        rw [tropicalGraph_get]; exact (pub "edge" "dst" e.val).isLt
      · simp only [List.mem_singleton] at h2; subst h2
        exact (pub "bnd" "node" 0).isLt
    have hPopLt : ∀ x ∈ S.map (fun e => g[e].src) ++ [tropicalGoal pub], x < p61 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1
        rw [tropicalGraph_get]; exact (pub "edge" "src" e.val).isLt
      · simp only [List.mem_singleton] at h2; subst h2
        exact (pub "bnd" "node" 1).isLt
    rwa [hcount_lt _ hPushLt, hcount_lt _ hPopLt] at hEqTup
  · have hZero1 : (S.map (fun e => g[e].dst) ++ [tropicalSrc pub]).count v = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨e, _, hEq⟩ := List.mem_map.mp h1
        rw [tropicalGraph_get] at hEq
        exact hv (hEq ▸ (pub "edge" "dst" e.val).isLt)
      · simp only [List.mem_singleton] at h2
        exact hv (h2 ▸ (pub "bnd" "node" 0).isLt)
    have hZero2 : (S.map (fun e => g[e].src) ++ [tropicalGoal pub]).count v = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨e, _, hEq⟩ := List.mem_map.mp h1
        rw [tropicalGraph_get] at hEq
        exact hv (hEq ▸ (pub "edge" "src" e.val).isLt)
      · simp only [List.mem_singleton] at h2
        exact hv (h2 ▸ (pub "bnd" "node" 1).isLt)
    rw [hZero1, hZero2]

end Rows

/-! ### Top-level soundness theorems -/

/-- **Certificate extraction for `compileTropicalDualDescriptor`.** Every satisfying assignment
    commits a `Dsig.Kripke.DualCert` for the public graph `tropicalGraph logEdges pub` accepted
    by `checkTropicalDualCert` whose goal potential equals `tropicalCost pub`. -/
theorem compileTropicalDualDescriptor_cert {logEdges logNodes logRange : Nat}
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    (pub w : TableAssignment)
    (h : Sat (compileTropicalDualDescriptor logEdges logNodes logRange) pub w) :
    ∃ c : DualCert (tropicalGraph logEdges pub),
      checkTropicalDualCert (tropicalGraph logEdges pub) (tropicalSrc pub) (tropicalGoal pub) c = true ∧
      c.potential (tropicalGoal pub) = tropicalCost pub := by
  let g := tropicalGraph logEdges pub
  let pot : Nat → Int := fun u => readInt (w "node" "pot" u)
  let S : List (Fin g.size) :=
    (List.finRange g.size).filter fun e => w "edge" "on" e.val == Fp61.ofNat 1
  have hSlen : S.length ≤ g.size := by
    have hle := List.length_filter_le (fun e : Fin g.size => w "edge" "on" e.val == Fp61.ofNat 1)
      (List.finRange g.size)
    rwa [List.length_finRange] at hle
  obtain ⟨p, hpLen, hpSub, hpCost⟩ :=
    flow_extract_path g (tropicalGoal pub) S.length S (tropicalSrc pub) (Nat.le_refl _)
      (selected_flow_balanced h)
  have hPotSrc : pot (tropicalSrc pub) = 0 := by
    obtain ⟨_, hv0⟩ := pot_end_pull h hN (by decide : 0 < 2)
    have hz0 := src_val_zero h
    dsimp only [pot, tropicalSrc]
    rw [← hv0, hz0]
    decide
  have hPotGoal : pot (tropicalGoal pub) = tropicalCost pub := by
    obtain ⟨_, hv1⟩ := pot_end_pull h hN (by decide : 1 < 2)
    dsimp only [pot, tropicalGoal, tropicalCost]
    rw [← hv1]
  have hTight : ∀ e ∈ S, pot g[e].dst = pot g[e].src + g[e].weight := by
    intro e heS
    have hon : w "edge" "on" e.val = Fp61.ofNat 1 :=
      beq_iff_eq.mp (List.mem_filter.mp heS).2
    have hlt : e.val < 1 <<< logEdges :=
      Nat.lt_of_lt_of_eq e.isLt (tropicalGraph_size logEdges pub)
    have ht := edge_tight_int h hE hN hR1 hR24 hlt hon
    have hge : g[e] = ⟨(pub "edge" "src" e.val).val, (pub "edge" "dst" e.val).val,
        readInt (pub "edge" "w" e.val)⟩ := by
      change g[e.val]'e.isLt = _
      simp [g, tropicalGraph]
    rw [hge]
    exact ht
  have hPathCost : pathCost g (tropicalSrc pub) (tropicalGoal pub) p = some (pot (tropicalGoal pub)) := by
    have hc := hpCost pot hTight
    rw [hPotSrc, Int.sub_zero] at hc
    exact hc
  have hFeas : g.toList.all (fun e => decide (pot e.dst ≤ pot e.src + e.weight)) = true := by
    rw [List.all_eq_true]
    intro ed hed
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
    have hlt : idx < 1 <<< logEdges := by
      rw [Array.length_toList, tropicalGraph_size] at hidx
      exact hidx
    have hf := edge_feasible_int h hE hN hR1 hR24 hlt
    have hget : g.toList[idx] =
        ⟨(pub "edge" "src" idx).val, (pub "edge" "dst" idx).val, readInt (pub "edge" "w" idx)⟩ := by
      simp [g, tropicalGraph]
    rw [hget, decide_eq_true_eq]
    exact hf
  refine ⟨⟨pot, p⟩, ?_, hPotGoal⟩
  simp only [checkTropicalDualCert, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hPotSrc, Nat.le_trans hpLen hSlen⟩, hFeas⟩, hPathCost⟩

/-- **End-to-end soundness of `compileTropicalDualDescriptor`.** Every satisfying assignment of
    `compileTropicalDualDescriptor logEdges logNodes logRange` certifies that `tropicalCost pub`
    is the exact shortest-walk cost from `tropicalSrc pub` to `tropicalGoal pub` in
    `tropicalGraph logEdges pub`. -/
theorem compileTropicalDualDescriptor_sound {logEdges logNodes logRange : Nat}
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    (pub w : TableAssignment)
    (h : Sat (compileTropicalDualDescriptor logEdges logNodes logRange) pub w) :
    Walk (tropicalGraph logEdges pub) (tropicalSrc pub) (tropicalGoal pub) (tropicalCost pub) ∧
    ∀ k, Walk (tropicalGraph logEdges pub) (tropicalSrc pub) (tropicalGoal pub) k →
      tropicalCost pub ≤ k := by
  obtain ⟨c, hchk, hcost⟩ := compileTropicalDualDescriptor_cert hE hN hR1 hR24 pub w h
  have hmin := tropicalDualCert_exact_min_cost hchk
  rwa [hcost] at hmin

/-- **End-to-end soundness of the shipped `tropical_dual_e16_v8.dsig.cbor` descriptor**
    (`logEdges = 4`, `logNodes = 3`, `logRange = 10`). -/
theorem tropicalDualE16V8_sound (pub w : TableAssignment)
    (h : Sat tropicalDualE16V8Descriptor pub w) :
    Walk (tropicalGraph 4 pub) (tropicalSrc pub) (tropicalGoal pub) (tropicalCost pub) ∧
    ∀ k, Walk (tropicalGraph 4 pub) (tropicalSrc pub) (tropicalGoal pub) k →
      tropicalCost pub ≤ k :=
  compileTropicalDualDescriptor_sound (by decide) (by decide) (by decide) (by decide) pub w h

/-- **Falsifier (suboptimal claim rejected):** if a walk of strictly smaller cost `k < tropicalCost pub`
    exists in `tropicalGraph logEdges pub`, no witness `w` can satisfy `compileTropicalDualDescriptor`. -/
theorem tropical_suboptimal_claim_rejected {logEdges logNodes logRange : Nat}
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    (pub w : TableAssignment) {k : Int}
    (hw : Walk (tropicalGraph logEdges pub) (tropicalSrc pub) (tropicalGoal pub) k)
    (hlt : k < tropicalCost pub) :
    ¬ Sat (compileTropicalDualDescriptor logEdges logNodes logRange) pub w := by
  intro hsat
  have hle := (compileTropicalDualDescriptor_sound hE hN hR1 hR24 pub w hsat).2 k hw
  omega

/-- **Falsifier (unreachable / underclaimed cost rejected):** if no walk of cost `tropicalCost pub`
    exists from `tropicalSrc pub` to `tropicalGoal pub`, no witness `w` can satisfy
    `compileTropicalDualDescriptor`. -/
theorem tropical_no_walk_rejected {logEdges logNodes logRange : Nat}
    (hE : logEdges ≤ 24) (hN : logNodes ≤ 24) (hR1 : 1 ≤ logRange) (hR24 : logRange ≤ 24)
    (pub w : TableAssignment)
    (hno : ¬ Walk (tropicalGraph logEdges pub) (tropicalSrc pub) (tropicalGoal pub) (tropicalCost pub)) :
    ¬ Sat (compileTropicalDualDescriptor logEdges logNodes logRange) pub w :=
  fun hsat => hno (compileTropicalDualDescriptor_sound hE hN hR1 hR24 pub w hsat).1

/-- info: [IACR-AUDIT PASS] Dsig.Emit.Certs.TropicalSound.flow_extract_path | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.Certs.TropicalSound.compileTropicalDualDescriptor_cert | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Emit.Certs.compileTropicalDualDescriptor, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Certs.TropicalSound.compileTropicalDualDescriptor_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Emit.Certs.compileTropicalDualDescriptor, Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Certs.TropicalSound.tropicalDualE16V8_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.Certs.TropicalSound.tropical_suboptimal_claim_rejected | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Emit.Certs.TropicalSound.tropicalCost, Dsig.Emit.Certs.TropicalSound.tropicalGoal, Dsig.Emit.Certs.TropicalSound.tropicalGraph, Dsig.Emit.Certs.TropicalSound.tropicalSrc, Dsig.Kripke.Walk]
[IACR-AUDIT PASS] Dsig.Emit.Certs.TropicalSound.tropical_no_walk_rejected | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Emit.Certs.TropicalSound.tropicalCost, Dsig.Emit.Certs.TropicalSound.tropicalGoal, Dsig.Emit.Certs.TropicalSound.tropicalGraph, Dsig.Emit.Certs.TropicalSound.tropicalSrc, Dsig.Kripke.Walk] -/
#guard_msgs in
#audit_iacr_theorems [
  flow_extract_path,
  compileTropicalDualDescriptor_cert,
  compileTropicalDualDescriptor_sound,
  tropicalDualE16V8_sound,
  tropical_suboptimal_claim_rejected,
  tropical_no_walk_rejected
]

end Dsig.Emit.Certs.TropicalSound

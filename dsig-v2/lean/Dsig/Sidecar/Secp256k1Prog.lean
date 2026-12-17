import Dsig.Curves.Secp256k1

/-!
# `Dsig.Sidecar.Secp256k1Prog` — the secp256k1 3-MSM ladder and table as field programs

The programs `Dsig.Sidecar.Secp256k1` compiles, with the theorems that they compute the complete
formulas of `Dsig.Curves.Secp256k1`:

* `selProg ew rw sw b`: from the 24 registers of a table `T` (`Tbl.toList`), the entry
  `pick T eb rb sb` for bit `b` of words `ew`, `rw`, `sw`, by seven three-register selections
  (`selProg_eval`);
* `stepProg`: one ladder step on table and accumulator registers, `add (dbl A) (pick T …)`
  (`stepProg_eval`), a doubling block, the selection and an addition block;
* `ladderOps tbl acc is m`: the steps for bit positions `is`, each relocated after the previous
  one (`ladderOps_eval`: `ladder T A (bitsAt w is)`);
* `tableProg`: `G + Q`, `G - R`, `Q - R` and `G + Q - R` from `x_Q, y_Q, r, y_R`
  (`tableProg_eval`).

Blocks are placed with `FieldProg.relocate`; `evalProg_block` reads what a placed block appends.
-/

namespace Dsig.Sidecar.Secp256k1

open Dsig.Curves.FieldProg Dsig.Curves.Secp256k1

set_option autoImplicit false

/-! ## Register views -/

/-- The point in registers `r`. -/
def pt3 (vs : List K) (r : List Nat) : P3 :=
  ⟨vs.getD (r.getD 0 0) 0, vs.getD (r.getD 1 0) 0, vs.getD (r.getD 2 0) 0⟩

/-- The 24 coordinates of a table, entry by entry. -/
def _root_.Dsig.Curves.Secp256k1.Tbl.toList (T : Tbl) : List K :=
  T.t0.toList ++ T.t1.toList ++ T.t2.toList ++ T.t3.toList ++ T.t4.toList ++ T.t5.toList ++
    T.t6.toList ++ T.t7.toList

/-- The table in the 24 registers `tbl`. -/
def tblAt (vs : List K) (tbl : List Nat) : Tbl :=
  ⟨pt3 vs [tbl.getD 0 0, tbl.getD 1 0, tbl.getD 2 0], pt3 vs [tbl.getD 3 0, tbl.getD 4 0, tbl.getD 5 0],
   pt3 vs [tbl.getD 6 0, tbl.getD 7 0, tbl.getD 8 0], pt3 vs [tbl.getD 9 0, tbl.getD 10 0, tbl.getD 11 0],
   pt3 vs [tbl.getD 12 0, tbl.getD 13 0, tbl.getD 14 0], pt3 vs [tbl.getD 15 0, tbl.getD 16 0, tbl.getD 17 0],
   pt3 vs [tbl.getD 18 0, tbl.getD 19 0, tbl.getD 20 0], pt3 vs [tbl.getD 21 0, tbl.getD 22 0, tbl.getD 23 0]⟩

theorem _root_.Dsig.Curves.Secp256k1.Tbl.toList_length (T : Tbl) : T.toList.length = 24 := by simp [Tbl.toList, P3.toList]

theorem rd_left {vs t : List K} {i : Nat} (h : i < vs.length) : (vs ++ t).getD i 0 = vs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem rd_right {vs t : List K} {i : Nat} (h : vs.length ≤ i) :
    (vs ++ t).getD i 0 = t.getD (i - vs.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem rd_drop (L : List K) (k i : Nat) : (L.drop k).getD i 0 = L.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- Reading the registers a placed block appends. -/
theorem rd_blk {vs L : List K} {k i : Nat} (h : vs.length ≤ i) :
    (vs ++ L.drop k).getD i 0 = L.getD (k + (i - vs.length)) 0 := by
  rw [rd_right h, rd_drop]

theorem pt3_append {vs t : List K} {r : List Nat} (h : ∀ x ∈ r, x < vs.length) (hr : r.length = 3) :
    pt3 (vs ++ t) r = pt3 vs r := by
  match r, hr with
  | [a, b, c], _ =>
    simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
    rw [rd_left (h a (by simp)), rd_left (h b (by simp)), rd_left (h c (by simp))]

theorem tblAt_append {vs t : List K} {tbl : List Nat} (h : ∀ x ∈ tbl, x < vs.length) (hl : tbl.length = 24) :
    tblAt (vs ++ t) tbl = tblAt vs tbl := by
  have g : ∀ i, i < 24 → tbl.getD i 0 < vs.length := fun i hi =>
    h _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _)
  simp only [tblAt]
  congr 1 <;> apply pt3_append (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact g _ (by omega)) rfl

theorem map_tblAt (vs : List K) (tbl : List Nat) (hl : tbl.length = 24) :
    tbl.map (fun i => vs.getD i 0) = (tblAt vs tbl).toList := by
  match tbl, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21, a22, a23], _ => rfl

/-- **A placed block** appends what the block computes from the registers `ins` it reads. -/
theorem evalProg_block (w : Nat → BitVec 64) {ins : List Nat} {vs : List K} {m : Nat} (hm : vs.length = m)
    (hn : ∀ i ∈ ins, i < vs.length) {ops : List FOp} (hwf : ProgWF ins.length ops) :
    evalProg w vs (relocate ins m ops) =
      vs ++ (evalProg w (ins.map fun i => vs.getD i 0) ops).drop ins.length := by
  subst hm
  have := evalProg_relocate w hn ops [] (by simpa using hwf)
  simpa [relocate] using this

/-! ## Selecting a table entry -/

/-- Registers `0..23` are the table (`t_i` at `3 i .. 3 i + 2`); registers `42..44` the entry
`pick T eb rb sb`, chosen by `eb` (bit `b` of word `ew`), then `rb`, then `sb`. -/
def selProg (ew rw sw b : Nat) : List FOp :=
  [ .sel ew b 3 0, .sel ew b 4 1, .sel ew b 5 2,          -- 24..26: eb ? t1 : t0
    .sel ew b 9 6, .sel ew b 10 7, .sel ew b 11 8,        -- 27..29: eb ? t3 : t2
    .sel ew b 15 12, .sel ew b 16 13, .sel ew b 17 14,    -- 30..32: eb ? t5 : t4
    .sel ew b 21 18, .sel ew b 22 19, .sel ew b 23 20,    -- 33..35: eb ? t7 : t6
    .sel rw b 27 24, .sel rw b 28 25, .sel rw b 29 26,    -- 36..38: rb ? 27.. : 24..
    .sel rw b 33 30, .sel rw b 34 31, .sel rw b 35 32,    -- 39..41: rb ? 33.. : 30..
    .sel sw b 39 36, .sel sw b 40 37, .sel sw b 41 38 ]   -- 42..44: sb ? 39.. : 36..

theorem selProg_wf {ew rw sw b : Nat} (hb : b < 64) : ProgWF 24 (selProg ew rw sw b) := by
  simp [selProg, ProgWF, FOp.WF, hb]

theorem selProg_eval (w : Nat → BitVec 64) (T : Tbl) (ew rw sw b : Nat) :
    pt3 (evalProg w T.toList (selProg ew rw sw b)) [42, 43, 44] =
      pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩,
    ⟨g0, g1, g2⟩, ⟨h0, h1, h2⟩⟩ := T
  simp only [evalProg, evalOp, selProg, Tbl.toList, P3.toList, pt3, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  cases bitOf (w ew) b <;> cases bitOf (w rw) b <;> cases bitOf (w sw) b <;> rfl

/-! ## One ladder step -/

/-- Registers `0..23` the table, `24..26` the accumulator `A`; registers `94, 97, 100` are
`add (dbl A) (pick T …)`. -/
def stepProg (ew rw sw b : Nat) : List FOp :=
  relocate [24, 25, 26] 27 dblProg ++ relocate (List.range 24) 46 (selProg ew rw sw b) ++
    relocate [45, 42, 37, 64, 65, 66] 67 addProg

theorem stepProg_length (ew rw sw b : Nat) : (stepProg ew rw sw b).length = 74 := by
  simp [stepProg, relocate, selProg, dblProg, addProg]

theorem stepProg_wf {ew rw sw b : Nat} (hb : b < 64) : ProgWF 27 (stepProg ew rw sw b) := by
  have w1 : ProgWF 27 (relocate [24, 25, 26] 27 dblProg) := by
    simpa using relocate_wf (ins := [24, 25, 26]) (n := 27) (by intro x hx; simp at hx; omega) dblProg 0
      (by simpa using dblProg_wf)
  have w2 : ProgWF 46 (relocate (List.range 24) 46 (selProg ew rw sw b)) := by
    simpa using relocate_wf (ins := List.range 24) (n := 46) (by intro x hx; simp at hx; omega) _ 0
      (by simpa using selProg_wf (ew := ew) (rw := rw) (sw := sw) hb)
  have w3 : ProgWF 67 (relocate [45, 42, 37, 64, 65, 66] 67 addProg) := by
    simpa using relocate_wf (ins := [45, 42, 37, 64, 65, 66]) (n := 67)
      (by intro x hx; simp at hx; omega) addProg 0 (by simpa using addProg_wf)
  refine ProgWF.append (ProgWF.append w1 ?_) ?_
  · simpa [relocate, dblProg] using w2
  · simpa [relocate, dblProg, selProg] using w3

theorem stepProg_eval (w : Nat → BitVec 64) (T : Tbl) (A : P3) (ew rw sw b : Nat) (hb : b < 64) :
    pt3 (evalProg w (T.toList ++ A.toList) (stepProg ew rw sw b)) [94, 97, 100] =
      add (dbl A) (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b)) := by
  have hT := T.toList_length
  generalize hL0 : T.toList ++ A.toList = L0
  have l0 : L0.length = 27 := by rw [← hL0]; simp [hT, P3.toList]
  -- the doubling
  generalize hD : evalProg w A.toList dblProg = D
  have lD : D.length = 22 := by rw [← hD, evalProg_length]; rfl
  have mA : [24, 25, 26].map (fun i => L0.getD i 0) = A.toList := by
    rw [← hL0]
    simp only [List.map_cons, List.map_nil]
    rw [rd_right (by omega), rd_right (by omega), rd_right (by omega), hT]
    rfl
  have e1 : evalProg w L0 (relocate [24, 25, 26] 27 dblProg) = L0 ++ D.drop 3 := by
    rw [evalProg_block w l0 (by intro i hi; simp at hi; omega) (by simpa using dblProg_wf), mA, hD]; rfl
  generalize hL1 : L0 ++ D.drop 3 = L1
  have l1 : L1.length = 46 := by rw [← hL1]; simp [l0, lD]
  -- the selection
  generalize hS : evalProg w T.toList (selProg ew rw sw b) = S
  have lS : S.length = 45 := by rw [← hS, evalProg_length, hT]; rfl
  have mT : (List.range 24).map (fun i => L1.getD i 0) = T.toList := by
    apply List.ext_getElem (by simp [hT])
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, ← hL1, rd_left (by omega), ← hL0, rd_left (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < T.toList.length by omega)]
  have e2 : evalProg w L1 (relocate (List.range 24) 46 (selProg ew rw sw b)) = L1 ++ S.drop 24 := by
    rw [evalProg_block w l1 (by intro i hi; simp at hi; omega) (by simpa using selProg_wf hb), mT, hS]
    simp
  generalize hL2 : L1 ++ S.drop 24 = L2
  have l2 : L2.length = 67 := by rw [← hL2]; simp [l1, lS]
  -- the addition
  have hd := dblProg_eval w A
  have hs := selProg_eval w T ew rw sw b
  dsimp only at hd
  rw [hD] at hd
  rw [hS] at hs
  have mP : [45, 42, 37, 64, 65, 66].map (fun i => L2.getD i 0) =
      (dbl A).toList ++ (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b)).toList := by
    rw [← hs, ← hd]
    simp only [List.map_cons, List.map_nil, P3.toList, pt3, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append]
    rw [← hL2, rd_left (by omega), rd_left (by omega), rd_left (by omega), rd_blk (by omega),
      rd_blk (by omega), rd_blk (by omega), l1, ← hL1, rd_blk (by omega), rd_blk (by omega), rd_blk (by omega), l0]
  generalize hR : evalProg w ((dbl A).toList ++ (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b)).toList)
    addProg = R
  have e3 : evalProg w L2 (relocate [45, 42, 37, 64, 65, 66] 67 addProg) = L2 ++ R.drop 6 := by
    rw [evalProg_block w l2 (by intro i hi; simp at hi; omega) (by simpa using addProg_wf), mP, hR]; rfl
  have ha := addProg_eval w (dbl A) (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b))
  dsimp only at ha
  rw [hR] at ha
  rw [stepProg, evalProg_append, evalProg_append, e1, hL1, e2, hL2, e3, ← ha]
  simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
  rw [rd_blk (by omega), rd_blk (by omega), rd_blk (by omega), l2]

/-! ## The ladder -/

/-- Bit `i` of the three scalars: words `i / 64`, `4 + i / 64`, `8 + i / 64`, bit `i % 64`. -/
def bitsAt (w : Nat → BitVec 64) (is : List Nat) : List (Bool × Bool × Bool) :=
  is.map fun i => (bitOf (w (i / 64)) (i % 64), bitOf (w (4 + i / 64)) (i % 64), bitOf (w (8 + i / 64)) (i % 64))

/-- The steps for bit positions `is`, after `m` registers, on table registers `tbl` and
accumulator registers `acc`. Returns the instructions and the final accumulator's registers. -/
def ladderOps (tbl : List Nat) : List Nat → List Nat → Nat → List FOp × List Nat
  | acc, [], _ => ([], acc)
  | acc, i :: is, m =>
    let r := ladderOps tbl [m + 67, m + 70, m + 73] is (m + 74)
    (relocate (tbl ++ acc) m (stepProg (i / 64) (4 + i / 64) (8 + i / 64) (i % 64)) ++ r.1, r.2)

/-- **The ladder program computes the ladder.** -/
theorem ladderOps_eval (w : Nat → BitVec 64) {tbl : List Nat} (htl : tbl.length = 24) :
    ∀ (is : List Nat) (vs : List K) (acc : List Nat),
      (∀ r ∈ tbl, r < vs.length) → (∀ r ∈ acc, r < vs.length) → acc.length = 3 →
      pt3 (evalProg w vs (ladderOps tbl acc is vs.length).1) (ladderOps tbl acc is vs.length).2 =
        ladder (tblAt vs tbl) (pt3 vs acc) (bitsAt w is)
  | [], vs, acc, _, _, _ => by simp [ladderOps, evalProg, ladder, bitsAt]
  | i :: is, vs, acc, ht, ha, la => by
    have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
    have hins : ∀ r ∈ tbl ++ acc, r < vs.length := by
      intro r hr; rcases List.mem_append.1 hr with h | h
      · exact ht r h
      · exact ha r h
    have hlen : (tbl ++ acc).length = 27 := by rw [List.length_append, htl, la]
    generalize hSt : evalProg w ((tbl ++ acc).map fun r => vs.getD r 0)
      (stepProg (i / 64) (4 + i / 64) (8 + i / 64) (i % 64)) = St
    have lSt : St.length = 101 := by
      rw [← hSt, evalProg_length, stepProg_length, List.length_map, hlen]
    have e := evalProg_block w (ins := tbl ++ acc) (vs := vs) rfl hins
      (ops := stepProg (i / 64) (4 + i / 64) (8 + i / 64) (i % 64)) (by rw [hlen]; exact stepProg_wf hb)
    rw [hSt, hlen] at e
    have hv' : (vs ++ St.drop 27).length = vs.length + 74 := by
      rw [List.length_append, List.length_drop, lSt]
    have ih := ladderOps_eval w htl is (vs ++ St.drop 27) [vs.length + 67, vs.length + 70, vs.length + 73]
      (fun r hr => by have := ht r hr; rw [hv']; omega)
      (fun r hr => by simp at hr; rw [hv']; omega) rfl
    rw [hv'] at ih
    simp only [ladderOps, evalProg_append, e, ih, bitsAt, List.map_cons, ladder]
    simp only [tblAt_append ht htl]
    refine congrArg (fun X => ladder (tblAt vs tbl) X _) ?_
    have hm : (tbl ++ acc).map (fun r => vs.getD r 0) = (tblAt vs tbl).toList ++ (pt3 vs acc).toList := by
      rw [List.map_append, map_tblAt vs tbl htl]
      match acc, la with
      | [a, b, c], _ => rfl
    rw [hm] at hSt
    have hs := stepProg_eval w (tblAt vs tbl) (pt3 vs acc) (i / 64) (4 + i / 64) (8 + i / 64) (i % 64) hb
    rw [hSt] at hs
    refine Eq.trans ?_ hs
    simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
    rw [rd_blk (by omega), rd_blk (by omega), rd_blk (by omega)]
    simp only [Nat.add_sub_cancel_left]

/-! ## The table -/

/-- Inputs `x_Q, y_Q, r, y_R` (registers `0..3`); `4..8` are `0, 1, g_x, g_y, -y_R`, so
`G = [6, 7, 5]`, `Q = [0, 1, 5]`, `-R = [2, 8, 5]`. Outputs: `G + Q` at `36, 39, 42`, `G - R` at
`70, 73, 76`, `Q - R` at `104, 107, 110`, `G + Q - R` at `138, 141, 144`. -/
def tableProg : List FOp :=
  [.const 0, .const 1, .const gx, .const gy, .sub 4 3] ++
    relocate [6, 7, 5, 0, 1, 5] 9 addProg ++ relocate [6, 7, 5, 2, 8, 5] 43 addProg ++
    relocate [0, 1, 5, 2, 8, 5] 77 addProg ++ relocate [36, 39, 42, 2, 8, 5] 111 addProg

/-- The generator, `Q` and `-R` as the table program holds them. -/
def gRaw : P3 := ⟨Fin.ofNat p gx, Fin.ofNat p gy, Fin.ofNat p 1⟩

/-- One addition block appended after `vs`, reading `P` at `ins[0..2]` and `Q` at `ins[3..5]`. -/
theorem addBlock (w : Nat → BitVec 64) {vs : List K} {m : Nat} (hm : vs.length = m) {ins : List Nat}
    (hn : ∀ i ∈ ins, i < m) (hl : ins.length = 6) :
    (evalProg w vs (relocate ins m addProg)).length = m + 34 ∧
      (∀ i, i < m → (evalProg w vs (relocate ins m addProg)).getD i 0 = vs.getD i 0) ∧
      pt3 (evalProg w vs (relocate ins m addProg)) [m + 27, m + 30, m + 33] =
        add (pt3 vs (ins.take 3)) (pt3 vs (ins.drop 3)) := by
  have e := evalProg_block w hm (fun i hi => hm ▸ hn i hi) (ops := addProg) (by rw [hl]; exact addProg_wf)
  rw [e, hl]
  have lR : (evalProg w (ins.map fun i => vs.getD i 0) addProg).length = 40 := by
    rw [evalProg_length]; simp [hl, addProg]
  refine ⟨by rw [List.length_append, List.length_drop, lR, hm], fun i hi => rd_left (by omega), ?_⟩
  match ins, hl with
  | [a, b, c, d, e', f], _ =>
    have hmap : [a, b, c, d, e', f].map (fun i => vs.getD i 0) =
        (pt3 vs [a, b, c]).toList ++ (pt3 vs [d, e', f]).toList := rfl
    have ha := addProg_eval w (pt3 vs [a, b, c]) (pt3 vs [d, e', f])
    dsimp only at ha
    simp only [List.take, List.drop]
    rw [hmap, ← ha]
    simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
    rw [rd_blk (by omega), rd_blk (by omega), rd_blk (by omega), hm]
    simp only [Nat.add_sub_cancel_left]

theorem tableProg_eval (w : Nat → BitVec 64) (x y r yr : K) :
    let vs := evalProg w [x, y, r, yr] tableProg
    let G := gRaw
    let Q : P3 := ⟨x, y, Fin.ofNat p 1⟩
    let N : P3 := ⟨r, Fin.ofNat p 0 - yr, Fin.ofNat p 1⟩
    pt3 vs [36, 39, 42] = add G Q ∧ pt3 vs [70, 73, 76] = add G N ∧ pt3 vs [104, 107, 110] = add Q N ∧
      pt3 vs [138, 141, 144] = add (add G Q) N := by
  intro vs G Q N
  generalize hV : evalProg w [x, y, r, yr] [.const 0, .const 1, .const gx, .const gy, .sub 4 3] = V
  have hV' : V = [x, y, r, yr, Fin.ofNat p 0, Fin.ofNat p 1, Fin.ofNat p gx, Fin.ofNat p gy,
      Fin.ofNat p 0 - yr] := by
    rw [← hV]; simp [evalProg, evalOp]
  have lV : V.length = 9 := by rw [hV']; rfl
  have pG : pt3 V [6, 7, 5] = G := by rw [hV']; rfl
  have pQ : pt3 V [0, 1, 5] = Q := by rw [hV']; rfl
  have pN : pt3 V [2, 8, 5] = N := by rw [hV']; rfl
  obtain ⟨a1, a2, a3⟩ := addBlock w (vs := V) lV (ins := [6, 7, 5, 0, 1, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV1 : evalProg w V (relocate [6, 7, 5, 0, 1, 5] 9 addProg) = V1 at a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := addBlock w (vs := V1) a1 (ins := [6, 7, 5, 2, 8, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV2 : evalProg w V1 (relocate [6, 7, 5, 2, 8, 5] 43 addProg) = V2 at b1 b2 b3
  obtain ⟨c1, c2, c3⟩ := addBlock w (vs := V2) b1 (ins := [0, 1, 5, 2, 8, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV3 : evalProg w V2 (relocate [0, 1, 5, 2, 8, 5] 77 addProg) = V3 at c1 c2 c3
  obtain ⟨d1, d2, d3⟩ := addBlock w (vs := V3) c1 (ins := [36, 39, 42, 2, 8, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV4 : evalProg w V3 (relocate [36, 39, 42, 2, 8, 5] 111 addProg) = V4 at d1 d2 d3
  have hvs : vs = V4 := by
    simp only [vs, tableProg, evalProg_append, hV, hV1, hV2, hV3, hV4]
  -- every point read below `m` keeps its value through later blocks
  have keep : ∀ (A B : List K) (r : List Nat), (∀ i, i < A.length → B.getD i 0 = A.getD i 0) →
      r.length = 3 → (∀ x ∈ r, x < A.length) → pt3 B r = pt3 A r := by
    intro A B r h hr hx
    match r, hr with
    | [u, v, t], _ =>
      simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
      rw [h u (hx u (by simp)), h v (hx v (by simp)), h t (hx t (by simp))]
  simp only [List.take, List.drop] at a3 b3 c3 d3
  rw [pG, pQ] at a3
  have k1 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 9) → pt3 V1 r = pt3 V r := fun r hr hx =>
    keep V V1 r (by rw [lV]; exact a2) hr (by rw [lV]; exact hx)
  have k2 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 43) → pt3 V2 r = pt3 V1 r := fun r hr hx =>
    keep V1 V2 r (by rw [a1]; exact b2) hr (by rw [a1]; exact hx)
  have k3 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 77) → pt3 V3 r = pt3 V2 r := fun r hr hx =>
    keep V2 V3 r (by rw [b1]; exact c2) hr (by rw [b1]; exact hx)
  have k4 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 111) → pt3 V4 r = pt3 V3 r := fun r hr hx =>
    keep V3 V4 r (by rw [c1]; exact d2) hr (by rw [c1]; exact hx)
  have lt : ∀ (r : List Nat) (b : Nat), (∀ x ∈ r, x < b) → ∀ c, b ≤ c → ∀ x ∈ r, x < c := by
    intro r b h c hc x hx; have := h x hx; omega
  have h3 : ∀ (u v t : Nat), [u, v, t].length = 3 := fun _ _ _ => rfl
  have pG1 : pt3 V1 [6, 7, 5] = G := by rw [k1 _ rfl (by decide), pG]
  have pN1 : pt3 V1 [2, 8, 5] = N := by rw [k1 _ rfl (by decide), pN]
  have pQ1 : pt3 V1 [0, 1, 5] = Q := by rw [k1 _ rfl (by decide), pQ]
  rw [pG1, pN1] at b3
  have pQ2 : pt3 V2 [0, 1, 5] = Q := by rw [k2 _ rfl (by decide), pQ1]
  have pN2 : pt3 V2 [2, 8, 5] = N := by rw [k2 _ rfl (by decide), pN1]
  rw [pQ2, pN2] at c3
  have pGQ3 : pt3 V3 [36, 39, 42] = add G Q := by rw [k3 _ rfl (by decide), k2 _ rfl (by decide), a3]
  have pN3 : pt3 V3 [2, 8, 5] = N := by rw [k3 _ rfl (by decide), pN2]
  rw [pGQ3, pN3] at d3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvs, k4 _ rfl (by decide), k3 _ rfl (by decide), k2 _ rfl (by decide), a3]
  · rw [hvs, k4 _ rfl (by decide), k3 _ rfl (by decide), b3]
  · rw [hvs, k4 _ rfl (by decide), c3]
  · rw [hvs, d3]

end Dsig.Sidecar.Secp256k1

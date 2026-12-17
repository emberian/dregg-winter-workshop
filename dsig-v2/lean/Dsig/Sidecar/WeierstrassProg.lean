import Dsig.Curves.Weierstrass

/-!
# `Dsig.Sidecar.WeierstrassProg` — the 3-MSM ladder and table as field programs

The programs `Dsig.Sidecar.Weierstrass` compiles, for any complete formulas `F`
(`Dsig.Curves.Weierstrass.Formulas`), with the theorems that they compute `tableOf` and `ladder`:

* `selProg ew rw sw b`: from the 24 registers of a table `T` (`Tbl.toList`), the entry
  `pick T eb rb sb` for bit `b` of words `ew`, `rw`, `sw`, by seven three-register selections
  (`selProg_eval`);
* `stepProg F`: one ladder step on table and accumulator registers, `add (dbl A) (pick T …)`
  (`stepProg_eval`), a doubling block, the selection and an addition block;
* `ladderOps F tbl acc is m`: the steps for bit positions `is`, each relocated after the previous
  one (`ladderOps_eval`: `ladder F T A (bitsAt w is)`);
* `tableProg F gx gy`: `G + Q`, `G - R`, `Q - R` and `G + Q - R` from `x_Q, y_Q, r, y_R`
  (`tableProg_eval`).

Blocks are placed with `FieldProg.relocate`; `evalProg_block` reads what a placed block appends.
Register numbers depend on `F` only through the program lengths and output registers.
-/

namespace Dsig.Sidecar.Weierstrass

open Dsig.Curves.FieldProg Dsig.Curves.Weierstrass

set_option autoImplicit false

variable {q : Nat} [NeZero q]

/-! ## Register views -/

/-- The table in the 24 registers `tbl`. -/
def tblAt (vs : List (Fin q)) (tbl : List Nat) : Tbl q :=
  ⟨pt3 vs [tbl.getD 0 0, tbl.getD 1 0, tbl.getD 2 0], pt3 vs [tbl.getD 3 0, tbl.getD 4 0, tbl.getD 5 0],
   pt3 vs [tbl.getD 6 0, tbl.getD 7 0, tbl.getD 8 0], pt3 vs [tbl.getD 9 0, tbl.getD 10 0, tbl.getD 11 0],
   pt3 vs [tbl.getD 12 0, tbl.getD 13 0, tbl.getD 14 0], pt3 vs [tbl.getD 15 0, tbl.getD 16 0, tbl.getD 17 0],
   pt3 vs [tbl.getD 18 0, tbl.getD 19 0, tbl.getD 20 0], pt3 vs [tbl.getD 21 0, tbl.getD 22 0, tbl.getD 23 0]⟩

theorem rd_left {vs t : List (Fin q)} {i : Nat} (h : i < vs.length) : (vs ++ t).getD i 0 = vs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem rd_right {vs t : List (Fin q)} {i : Nat} (h : vs.length ≤ i) :
    (vs ++ t).getD i 0 = t.getD (i - vs.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem rd_drop (L : List (Fin q)) (k i : Nat) : (L.drop k).getD i 0 = L.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- Reading the registers a placed block appends. -/
theorem rd_blk {vs L : List (Fin q)} {k i : Nat} (h : vs.length ≤ i) :
    (vs ++ L.drop k).getD i 0 = L.getD (k + (i - vs.length)) 0 := by
  rw [rd_right h, rd_drop]

theorem pt3_append {vs t : List (Fin q)} {r : List Nat} (h : ∀ x ∈ r, x < vs.length) (hr : r.length = 3) :
    pt3 (vs ++ t) r = pt3 vs r := by
  match r, hr with
  | [a, b, c], _ =>
    simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
    rw [rd_left (h a (by simp)), rd_left (h b (by simp)), rd_left (h c (by simp))]

theorem tblAt_append {vs t : List (Fin q)} {tbl : List Nat} (h : ∀ x ∈ tbl, x < vs.length) (hl : tbl.length = 24) :
    tblAt (vs ++ t) tbl = tblAt vs tbl := by
  have g : ∀ i, i < 24 → tbl.getD i 0 < vs.length := fun i hi =>
    h _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _)
  simp only [tblAt]
  congr 1 <;> apply pt3_append (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact g _ (by omega)) rfl

theorem map_tblAt (vs : List (Fin q)) (tbl : List Nat) (hl : tbl.length = 24) :
    tbl.map (fun i => vs.getD i 0) = (tblAt vs tbl).toList := by
  match tbl, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21, a22, a23], _ => rfl

/-- **A placed block** appends what the block computes from the registers `ins` it reads. -/
theorem evalProg_block (w : Nat → BitVec 64) {ins : List Nat} {vs : List (Fin q)} {m : Nat} (hm : vs.length = m)
    (hn : ∀ i ∈ ins, i < vs.length) {ops : List FOp} (hwf : ProgWF ins.length ops) :
    evalProg w vs (relocate ins m ops) =
      vs ++ (evalProg w (ins.map fun i => vs.getD i 0) ops).drop ins.length := by
  subst hm
  have := evalProg_relocate w hn ops [] (by simpa using hwf)
  simpa [relocate] using this

/-- Three reads at equal indices give the same point. -/
theorem getD3_congr (L : List (Fin q)) {i1 i2 i3 j1 j2 j3 : Nat} (h1 : i1 = j1) (h2 : i2 = j2) (h3 : i3 = j3) :
    (⟨L.getD i1 0, L.getD i2 0, L.getD i3 0⟩ : P3 q) = ⟨L.getD j1 0, L.getD j2 0, L.getD j3 0⟩ := by
  subst h1 h2 h3; rfl

theorem relocate_length (ins : List Nat) (m : Nat) (ops : List FOp) : (relocate ins m ops).length = ops.length := by
  simp [relocate]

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

theorem selProg_length (ew rw sw b : Nat) : (selProg ew rw sw b).length = 21 := rfl

theorem selProg_eval (w : Nat → BitVec 64) (T : Tbl q) (ew rw sw b : Nat) :
    pt3 (evalProg w T.toList (selProg ew rw sw b)) [42, 43, 44] =
      pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩,
    ⟨g0, g1, g2⟩, ⟨h0, h1, h2⟩⟩ := T
  simp only [evalProg, evalOp, selProg, Tbl.toList, P3.toList, pt3, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  cases bitOf (w ew) b <;> cases bitOf (w rw) b <;> cases bitOf (w sw) b <;> rfl

/-! ## One ladder step -/

/-- The doubling block reads `A` (registers `24..26`) after the 27 inputs; the selection follows
it; the addition reads the doubling's output and the selected entry. -/
def stepProg (F : Formulas q) (ew rw sw b : Nat) : List FOp :=
  relocate [24, 25, 26] 27 F.dblProg ++ relocate (List.range 24) (27 + F.dblProg.length) (selProg ew rw sw b) ++
    relocate [F.dX + 24, F.dY + 24, F.dZ + 24, F.dblProg.length + 45, F.dblProg.length + 46,
      F.dblProg.length + 47] (F.dblProg.length + 48) F.addProg

/-- The registers a step appends. -/
def stepLen (F : Formulas q) : Nat := F.dblProg.length + 21 + F.addProg.length

/-- The registers of `add (dbl A) (pick T …)` in a step's register file. -/
def stepOut (F : Formulas q) : List Nat :=
  [F.dblProg.length + 42 + F.aX, F.dblProg.length + 42 + F.aY, F.dblProg.length + 42 + F.aZ]

theorem stepProg_length (F : Formulas q) (ew rw sw b : Nat) : (stepProg F ew rw sw b).length = stepLen F := by
  simp only [stepProg, stepLen, relocate_length, List.length_append, selProg_length]

theorem stepProg_wf (F : Formulas q) {ew rw sw b : Nat} (hb : b < 64) : ProgWF 27 (stepProg F ew rw sw b) := by
  obtain ⟨_, dX2, _, dY2, _, dZ2⟩ := F.dOut
  have w1 : ProgWF 27 (relocate [24, 25, 26] 27 F.dblProg) := by
    simpa using relocate_wf (ins := [24, 25, 26]) (n := 27) (by intro x hx; simp at hx; omega) F.dblProg 0
      (by simpa using F.dblProg_wf)
  have w2 : ProgWF (27 + F.dblProg.length) (relocate (List.range 24) (27 + F.dblProg.length) (selProg ew rw sw b)) := by
    simpa using relocate_wf (ins := List.range 24) (n := 27 + F.dblProg.length) (by intro x hx; simp at hx; omega) _ 0
      (by simpa using selProg_wf (ew := ew) (rw := rw) (sw := sw) hb)
  have w3 : ProgWF (F.dblProg.length + 48) (relocate [F.dX + 24, F.dY + 24, F.dZ + 24, F.dblProg.length + 45,
      F.dblProg.length + 46, F.dblProg.length + 47] (F.dblProg.length + 48) F.addProg) := by
    simpa using relocate_wf (ins := [F.dX + 24, F.dY + 24, F.dZ + 24, F.dblProg.length + 45,
      F.dblProg.length + 46, F.dblProg.length + 47]) (n := F.dblProg.length + 48)
      (by intro x hx; simp at hx; omega) F.addProg 0
      (by simpa using F.addProg_wf)
  refine ProgWF.append (ProgWF.append w1 ?_) ?_
  · rwa [relocate_length]
  · rw [List.length_append, relocate_length, relocate_length, selProg_length,
      show 27 + (F.dblProg.length + 21) = F.dblProg.length + 48 by omega]
    exact w3

theorem stepProg_eval (F : Formulas q) (w : Nat → BitVec 64) (T : Tbl q) (A : P3 q) (ew rw sw b : Nat)
    (hb : b < 64) :
    pt3 (evalProg w (T.toList ++ A.toList) (stepProg F ew rw sw b)) (stepOut F) =
      F.add (F.dbl A) (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b)) := by
  obtain ⟨dX1, dX2, dY1, dY2, dZ1, dZ2⟩ := F.dOut
  obtain ⟨aX1, _, aY1, _, aZ1, _⟩ := F.aOut
  have hT := T.toList_length
  generalize hL0 : T.toList ++ A.toList = L0
  have l0 : L0.length = 27 := by rw [← hL0]; simp [hT, P3.toList]
  -- the doubling
  generalize hD : evalProg w A.toList F.dblProg = D
  have lD : D.length = 3 + F.dblProg.length := by rw [← hD, evalProg_length]; rfl
  have mA : [24, 25, 26].map (fun i => L0.getD i 0) = A.toList := by
    rw [← hL0]
    simp only [List.map_cons, List.map_nil]
    rw [rd_right (by omega), rd_right (by omega), rd_right (by omega), hT]
    rfl
  have e1 : evalProg w L0 (relocate [24, 25, 26] 27 F.dblProg) = L0 ++ D.drop 3 := by
    rw [evalProg_block w l0 (by intro i hi; simp at hi; omega) (by simpa using F.dblProg_wf), mA, hD]; rfl
  generalize hL1 : L0 ++ D.drop 3 = L1
  have l1 : L1.length = 27 + F.dblProg.length := by
    rw [← hL1, List.length_append, List.length_drop, l0, lD]; omega
  -- the selection
  generalize hS : evalProg w T.toList (selProg ew rw sw b) = S
  have lS : S.length = 45 := by rw [← hS, evalProg_length, hT]; rfl
  have mT : (List.range 24).map (fun i => L1.getD i 0) = T.toList := by
    apply List.ext_getElem (by simp [hT])
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, ← hL1, rd_left (by omega), ← hL0, rd_left (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < T.toList.length by omega)]
  have e2 : evalProg w L1 (relocate (List.range 24) (27 + F.dblProg.length) (selProg ew rw sw b)) =
      L1 ++ S.drop 24 := by
    rw [evalProg_block w l1 (by intro i hi; simp at hi; omega) (by simpa using selProg_wf hb), mT, hS]
    simp
  generalize hL2 : L1 ++ S.drop 24 = L2
  have l2 : L2.length = F.dblProg.length + 48 := by
    rw [← hL2, List.length_append, List.length_drop, l1, lS]; omega
  -- the addition
  have hd := F.dblProg_eval w A
  have hs := selProg_eval w T ew rw sw b
  rw [hD] at hd
  rw [hS] at hs
  have rdD : ∀ x, 3 ≤ x → x < 3 + F.dblProg.length → L2.getD (x + 24) 0 = D.getD x 0 := by
    intro x h1 h2
    rw [← hL2, rd_left (by omega), ← hL1, rd_blk (by omega), l0]
    exact congrArg (List.getD _ · 0) (by omega)
  have rdS : ∀ x y, 42 ≤ x → x < 45 → y = F.dblProg.length + 3 + x → L2.getD y 0 = S.getD x 0 := by
    intro x y h1 h2 hy
    subst hy
    rw [← hL2, rd_blk (by omega), l1]
    exact congrArg (List.getD _ · 0) (by omega)
  have mP : [F.dX + 24, F.dY + 24, F.dZ + 24, F.dblProg.length + 45, F.dblProg.length + 46,
      F.dblProg.length + 47].map (fun i => L2.getD i 0) =
      (F.dbl A).toList ++ (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b)).toList := by
    rw [← hs, ← hd]
    simp only [List.map_cons, List.map_nil, P3.toList, pt3, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append]
    rw [rdD _ dX1 dX2, rdD _ dY1 dY2, rdD _ dZ1 dZ2, rdS 42 _ (by omega) (by omega) (by omega),
      rdS 43 _ (by omega) (by omega) (by omega), rdS 44 _ (by omega) (by omega) (by omega)]
  generalize hR : evalProg w ((F.dbl A).toList ++ (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b)).toList)
    F.addProg = R
  have e3 : evalProg w L2 (relocate [F.dX + 24, F.dY + 24, F.dZ + 24, F.dblProg.length + 45, F.dblProg.length + 46,
      F.dblProg.length + 47] (F.dblProg.length + 48) F.addProg) = L2 ++ R.drop 6 := by
    rw [evalProg_block w l2 (by intro i hi; simp at hi; omega) (by simpa using F.addProg_wf), mP, hR]; rfl
  have ha := F.addProg_eval w (F.dbl A) (pick T (bitOf (w ew) b) (bitOf (w rw) b) (bitOf (w sw) b))
  rw [hR] at ha
  rw [stepProg, evalProg_append, evalProg_append, e1, hL1, e2, hL2, e3, ← ha]
  simp only [pt3, stepOut, List.getD_cons_zero, List.getD_cons_succ]
  rw [rd_blk (by omega), rd_blk (by omega), rd_blk (by omega), l2]
  exact getD3_congr _ (by omega) (by omega) (by omega)

/-! ## The ladder -/

/-- Bit `i` of the three scalars: words `i / 64`, `4 + i / 64`, `8 + i / 64`, bit `i % 64`. -/
def bitsAt (w : Nat → BitVec 64) (is : List Nat) : List (Bool × Bool × Bool) :=
  is.map fun i => (bitOf (w (i / 64)) (i % 64), bitOf (w (4 + i / 64)) (i % 64), bitOf (w (8 + i / 64)) (i % 64))

/-- The accumulator registers of a step placed after `m` registers. -/
def stepOutAt (F : Formulas q) (m : Nat) : List Nat :=
  [m + (F.dblProg.length + 15 + F.aX), m + (F.dblProg.length + 15 + F.aY), m + (F.dblProg.length + 15 + F.aZ)]

/-- The steps for bit positions `is`, after `m` registers, on table registers `tbl` and
accumulator registers `acc`. Returns the instructions and the final accumulator's registers. -/
def ladderOps (F : Formulas q) (tbl : List Nat) : List Nat → List Nat → Nat → List FOp × List Nat
  | acc, [], _ => ([], acc)
  | acc, i :: is, m =>
    let r := ladderOps F tbl (stepOutAt F m) is (m + stepLen F)
    (relocate (tbl ++ acc) m (stepProg F (i / 64) (4 + i / 64) (8 + i / 64) (i % 64)) ++ r.1, r.2)

/-- **The ladder program computes the ladder.** -/
theorem ladderOps_eval (F : Formulas q) (w : Nat → BitVec 64) {tbl : List Nat} (htl : tbl.length = 24) :
    ∀ (is : List Nat) (vs : List (Fin q)) (acc : List Nat),
      (∀ r ∈ tbl, r < vs.length) → (∀ r ∈ acc, r < vs.length) → acc.length = 3 →
      pt3 (evalProg w vs (ladderOps F tbl acc is vs.length).1) (ladderOps F tbl acc is vs.length).2 =
        ladder F (tblAt vs tbl) (pt3 vs acc) (bitsAt w is)
  | [], vs, acc, _, _, _ => by simp [ladderOps, evalProg, ladder, bitsAt]
  | i :: is, vs, acc, ht, ha, la => by
    obtain ⟨aX1, aX2, aY1, aY2, aZ1, aZ2⟩ := F.aOut
    have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
    have hins : ∀ r ∈ tbl ++ acc, r < vs.length := by
      intro r hr; rcases List.mem_append.1 hr with h | h
      · exact ht r h
      · exact ha r h
    have hlen : (tbl ++ acc).length = 27 := by rw [List.length_append, htl, la]
    generalize hSt : evalProg w ((tbl ++ acc).map fun r => vs.getD r 0)
      (stepProg F (i / 64) (4 + i / 64) (8 + i / 64) (i % 64)) = St
    have lSt : St.length = 27 + stepLen F := by
      rw [← hSt, evalProg_length, stepProg_length, List.length_map, hlen]
    have e := evalProg_block w (ins := tbl ++ acc) (vs := vs) rfl hins
      (ops := stepProg F (i / 64) (4 + i / 64) (8 + i / 64) (i % 64)) (by rw [hlen]; exact stepProg_wf F hb)
    rw [hSt, hlen] at e
    have hv' : (vs ++ St.drop 27).length = vs.length + stepLen F := by
      rw [List.length_append, List.length_drop, lSt]; omega
    have ih := ladderOps_eval F w htl is (vs ++ St.drop 27) (stepOutAt F vs.length)
      (fun r hr => by have := ht r hr; rw [hv']; omega)
      (fun r hr => by
        simp only [stepOutAt, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hv', stepLen]; omega) rfl
    rw [hv'] at ih
    simp only [ladderOps, evalProg_append, e, ih, bitsAt, List.map_cons, ladder]
    simp only [tblAt_append ht htl]
    refine congrArg (fun X => ladder F (tblAt vs tbl) X _) ?_
    have hm : (tbl ++ acc).map (fun r => vs.getD r 0) = (tblAt vs tbl).toList ++ (pt3 vs acc).toList := by
      rw [List.map_append, map_tblAt vs tbl htl]
      match acc, la with
      | [a, b, c], _ => rfl
    rw [hm] at hSt
    have hs := stepProg_eval F w (tblAt vs tbl) (pt3 vs acc) (i / 64) (4 + i / 64) (8 + i / 64) (i % 64) hb
    rw [hSt] at hs
    refine Eq.trans ?_ hs
    simp only [pt3, stepOutAt, stepOut, List.getD_cons_zero, List.getD_cons_succ]
    rw [rd_blk (by omega), rd_blk (by omega), rd_blk (by omega)]
    exact getD3_congr _ (by omega) (by omega) (by omega)

/-! ## The table -/

/-- The output registers of the addition block placed after `m` registers. -/
def blk (F : Formulas q) (m : Nat) : List Nat := [m + F.aX - 6, m + F.aY - 6, m + F.aZ - 6]

/-- Inputs `x_Q, y_Q, r, y_R` (registers `0..3`); `4..8` are `0, 1, g_x, g_y, -y_R`, so
`G = [6, 7, 5]`, `Q = [0, 1, 5]`, `-R = [2, 8, 5]`. Outputs: `G + Q` at `blk F 9`, `G - R` at
`blk F (9 + L)`, `Q - R` at `blk F (9 + 2 L)`, `G + Q - R` at `blk F (9 + 3 L)`, `L` the length of
the addition program. -/
def tableProg (F : Formulas q) (gx gy : Nat) : List FOp :=
  [.const 0, .const 1, .const gx, .const gy, .sub 4 3] ++
    relocate [6, 7, 5, 0, 1, 5] 9 F.addProg ++ relocate [6, 7, 5, 2, 8, 5] (9 + F.addProg.length) F.addProg ++
    relocate [0, 1, 5, 2, 8, 5] (9 + 2 * F.addProg.length) F.addProg ++
    relocate (blk F 9 ++ [2, 8, 5]) (9 + 3 * F.addProg.length) F.addProg

/-- The twelve output registers of `tableProg`. -/
def tabOut (F : Formulas q) : List Nat :=
  blk F 9 ++ blk F (9 + F.addProg.length) ++ blk F (9 + 2 * F.addProg.length) ++ blk F (9 + 3 * F.addProg.length)

/-- The generator as the table program holds it. -/
def gRaw (gx gy : Nat) : P3 q := ⟨Fin.ofNat q gx, Fin.ofNat q gy, Fin.ofNat q 1⟩

/-- One addition block appended after `vs`, reading `P` at `ins[0..2]` and `Q` at `ins[3..5]`. -/
theorem addBlock (F : Formulas q) (w : Nat → BitVec 64) {vs : List (Fin q)} {m : Nat} (hm : vs.length = m)
    {ins : List Nat} (hn : ∀ i ∈ ins, i < m) (hl : ins.length = 6) :
    (evalProg w vs (relocate ins m F.addProg)).length = m + F.addProg.length ∧
      (∀ i, i < m → (evalProg w vs (relocate ins m F.addProg)).getD i 0 = vs.getD i 0) ∧
      pt3 (evalProg w vs (relocate ins m F.addProg)) (blk F m) =
        F.add (pt3 vs (ins.take 3)) (pt3 vs (ins.drop 3)) := by
  obtain ⟨aX1, _, aY1, _, aZ1, _⟩ := F.aOut
  have e := evalProg_block w hm (fun i hi => hm ▸ hn i hi) (ops := F.addProg) (by rw [hl]; exact F.addProg_wf)
  rw [e, hl]
  have lR : (evalProg w (ins.map fun i => vs.getD i 0) F.addProg).length = 6 + F.addProg.length := by
    rw [evalProg_length]; simp [hl]
  refine ⟨by rw [List.length_append, List.length_drop, lR, hm]; omega, fun i hi => rd_left (by omega), ?_⟩
  match ins, hl with
  | [a, b, c, d, e', f], _ =>
    have hmap : [a, b, c, d, e', f].map (fun i => vs.getD i 0) =
        (pt3 vs [a, b, c]).toList ++ (pt3 vs [d, e', f]).toList := rfl
    have ha := F.addProg_eval w (pt3 vs [a, b, c]) (pt3 vs [d, e', f])
    simp only [List.take, List.drop]
    rw [hmap, ← ha]
    simp only [pt3, blk, List.getD_cons_zero, List.getD_cons_succ]
    rw [rd_blk (by omega), rd_blk (by omega), rd_blk (by omega), hm]
    exact getD3_congr _ (by omega) (by omega) (by omega)

theorem tableProg_eval (F : Formulas q) (w : Nat → BitVec 64) (gx gy : Nat) (x y r yr : Fin q) :
    let vs := evalProg w [x, y, r, yr] (tableProg F gx gy)
    let G : P3 q := gRaw gx gy
    let Q : P3 q := ⟨x, y, Fin.ofNat q 1⟩
    let N : P3 q := ⟨r, Fin.ofNat q 0 - yr, Fin.ofNat q 1⟩
    pt3 vs (blk F 9) = F.add G Q ∧ pt3 vs (blk F (9 + F.addProg.length)) = F.add G N ∧
      pt3 vs (blk F (9 + 2 * F.addProg.length)) = F.add Q N ∧
      pt3 vs (blk F (9 + 3 * F.addProg.length)) = F.add (F.add G Q) N := by
  intro vs G Q N
  obtain ⟨aX1, aX2, aY1, aY2, aZ1, aZ2⟩ := F.aOut
  generalize hLa : F.addProg.length = La at aX2 aY2 aZ2
  generalize hV : evalProg w [x, y, r, yr] [.const 0, .const 1, .const gx, .const gy, .sub 4 3] = V
  have hV' : V = [x, y, r, yr, Fin.ofNat q 0, Fin.ofNat q 1, Fin.ofNat q gx, Fin.ofNat q gy,
      Fin.ofNat q 0 - yr] := by
    rw [← hV]; simp [evalProg, evalOp]
  have lV : V.length = 9 := by rw [hV']; rfl
  have pG : pt3 V [6, 7, 5] = G := by rw [hV']; rfl
  have pQ : pt3 V [0, 1, 5] = Q := by rw [hV']; rfl
  have pN : pt3 V [2, 8, 5] = N := by rw [hV']; rfl
  obtain ⟨a1, a2, a3⟩ := addBlock F w (vs := V) lV (ins := [6, 7, 5, 0, 1, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV1 : evalProg w V (relocate [6, 7, 5, 0, 1, 5] 9 F.addProg) = V1 at a1 a2 a3
  rw [hLa] at a1
  obtain ⟨b1, b2, b3⟩ := addBlock F w (vs := V1) a1 (ins := [6, 7, 5, 2, 8, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV2 : evalProg w V1 (relocate [6, 7, 5, 2, 8, 5] (9 + La) F.addProg) = V2 at b1 b2 b3
  have b1' : V2.length = 9 + 2 * La := by rw [b1, hLa]; omega
  obtain ⟨c1, c2, c3⟩ := addBlock F w (vs := V2) b1' (ins := [0, 1, 5, 2, 8, 5]) (by intro i hi; simp at hi; omega) rfl
  generalize hV3 : evalProg w V2 (relocate [0, 1, 5, 2, 8, 5] (9 + 2 * La) F.addProg) = V3 at c1 c2 c3
  have c1' : V3.length = 9 + 3 * La := by rw [c1, hLa]; omega
  obtain ⟨d1, d2, d3⟩ := addBlock F w (vs := V3) c1' (ins := blk F 9 ++ [2, 8, 5])
    (by intro i hi; simp [blk] at hi; omega) rfl
  generalize hV4 : evalProg w V3 (relocate (blk F 9 ++ [2, 8, 5]) (9 + 3 * La) F.addProg) = V4 at d1 d2 d3
  have hvs : vs = V4 := by
    simp only [vs, tableProg, evalProg_append, hV, hLa, hV1, hV2, hV3, hV4]
  -- every point read below `m` keeps its value through later blocks
  have keep : ∀ (A B : List (Fin q)) (r : List Nat), (∀ i, i < A.length → B.getD i 0 = A.getD i 0) →
      r.length = 3 → (∀ x ∈ r, x < A.length) → pt3 B r = pt3 A r := by
    intro A B r h hr hx
    match r, hr with
    | [u, v, t], _ =>
      simp only [pt3, List.getD_cons_zero, List.getD_cons_succ]
      rw [h u (hx u (by simp)), h v (hx v (by simp)), h t (hx t (by simp))]
  simp only [List.take, List.drop, blk, List.cons_append, List.nil_append] at a3 b3 c3 d3
  rw [pG, pQ] at a3
  have k1 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 9) → pt3 V1 r = pt3 V r := fun r hr hx =>
    keep V V1 r (by rw [lV]; exact a2) hr (by rw [lV]; exact hx)
  have k2 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 9 + La) → pt3 V2 r = pt3 V1 r := fun r hr hx =>
    keep V1 V2 r (by rw [a1]; exact b2) hr (by rw [a1]; exact hx)
  have k3 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 9 + 2 * La) → pt3 V3 r = pt3 V2 r := fun r hr hx =>
    keep V2 V3 r (by rw [b1']; exact c2) hr (by rw [b1']; exact hx)
  have k4 : ∀ r : List Nat, r.length = 3 → (∀ x ∈ r, x < 9 + 3 * La) → pt3 V4 r = pt3 V3 r := fun r hr hx =>
    keep V3 V4 r (by rw [c1']; exact d2) hr (by rw [c1']; exact hx)
  -- the output registers of the block after `m` registers lie below `m + La`
  have ib : ∀ m c, m + La ≤ c → ∀ x ∈ [m + F.aX - 6, m + F.aY - 6, m + F.aZ - 6], x < c := by
    intro m c hc x hx; simp at hx; omega
  have pG1 : pt3 V1 [6, 7, 5] = G := by rw [k1 _ rfl (by decide), pG]
  have pN1 : pt3 V1 [2, 8, 5] = N := by rw [k1 _ rfl (by decide), pN]
  have pQ1 : pt3 V1 [0, 1, 5] = Q := by rw [k1 _ rfl (by decide), pQ]
  rw [pG1, pN1] at b3
  have pQ2 : pt3 V2 [0, 1, 5] = Q := by rw [k2 _ rfl (by intro x hx; simp at hx; omega), pQ1]
  have pN2 : pt3 V2 [2, 8, 5] = N := by rw [k2 _ rfl (by intro x hx; simp at hx; omega), pN1]
  rw [pQ2, pN2] at c3
  have pGQ3 : pt3 V3 [9 + F.aX - 6, 9 + F.aY - 6, 9 + F.aZ - 6] = F.add G Q := by
    rw [k3 _ rfl (ib _ _ (by omega)), k2 _ rfl (ib _ _ (by omega)), a3]
  have pN3 : pt3 V3 [2, 8, 5] = N := by rw [k3 _ rfl (by intro x hx; simp at hx; omega), pN2]
  rw [pGQ3, pN3] at d3
  have bl : ∀ m, blk F m = [m + F.aX - 6, m + F.aY - 6, m + F.aZ - 6] := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvs, bl, k4 _ rfl (ib _ _ (by omega)), k3 _ rfl (ib _ _ (by omega)), k2 _ rfl (ib _ _ (by omega)), a3]
  · rw [hvs, bl, k4 _ rfl (ib _ _ (by omega)), k3 _ rfl (ib _ _ (by omega)), b3]
  · rw [hvs, bl, k4 _ rfl (ib _ _ (by omega)), c3]
  · rw [hvs, bl, d3]

end Dsig.Sidecar.Weierstrass

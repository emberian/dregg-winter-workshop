import Dsig.DarkCoord.DispatchLocal
import Dsig.DarkCoord.R1csSubst

/-! # `Dsig.DarkCoord.DispatchLocalSound` — what a satisfying local tape means

`localInst_sound`: for a well-formed statement (`LocalStmt.WF`), every assignment satisfying
`localCircuit` with its parameters fixed to `LocalStmt.params` (`R1csSubst.instTape`, what the
loader proves against) satisfies `LocalSpec` for the statement's prices, epoch and slot, with the
statement's digests. It rests on `localR_sound` for the template: with `i16` price parameters
and header-state parameters holding the permuted seal headers, a satisfying assignment satisfies
`LocalSpec`: a valid plant (`PlantOk`, `Plant::valid`) sealed to the public plant
digest, a plan of legal steps (`StepOk`, `Plant::step`) from its initial level, a table `dp` of
23-bit values satisfying every Bellman inequality of the price-reduced cost, and the port words
(the plan's packed injections and cost, and the lower bound `dp[0][init]`) sealed to the public
port digest. `localSpec_lower_le` says what the table certifies: the lower bound is at most the
price-reduced cost of every legal plan.

The pieces, each from the gadget lemmas of `R1csGadgets`: the step-legality indicator
(`inStepR_sound`), three-bit equality and the cost lookup (`bitEq3R_sound`, `lookupR_sound`), the
cost table (`costsR_sound`), the shifted prices (`evalR1csLin_shiftedPrice`), the Bellman
inequalities of a period (`bellPriorR_sound`, `bellNextR_sound`), one period (`periodR_sound`),
and the plant opening (`plantR_sound`).
-/

namespace Dsig.DarkCoord.Dispatch

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Small facts -/

theorem ofNat_one_iff {x : Fp61} : x = Fp61.ofNat 1 ↔ x.val = 1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Fp61.ext (by rw [h]; rfl)

theorem isBit_eq_ofNat {w : Nat → Fp61} {l : R1csLin} (h : IsBit w l) :
    evalR1csLin l w = Fp61.ofNat (evalR1csLin l w).val ∧ (evalR1csLin l w).val ≤ 1 :=
  ⟨fp_eq_ofNat_val _, isBit_val h⟩

theorem isBit_val_eq_one_iff {w : Nat → Fp61} {l : R1csLin} :
    evalR1csLin l w = Fp61.ofNat 1 ↔ (evalR1csLin l w).val = 1 := ofNat_one_iff

theorem evalR1csLin_linAdd_ofNat {w : Nat → Fp61} {x y : R1csLin} {a b : Nat}
    (hx : evalR1csLin x w = Fp61.ofNat a) (hy : evalR1csLin y w = Fp61.ofNat b) :
    evalR1csLin (linAdd x y) w = Fp61.ofNat (a + b) := by
  rw [evalR1csLin_linAdd, hx, hy, Fp61.ofNat_add_ring]

theorem lt16 {n : Nat} (h : n < 8) : n < 2 ^ 4 := by
  have : (2 : Nat) ^ 4 = 16 := rfl
  omega

/-! ## 2. The step-legality indicator -/

/-- `Local::in_step_v` on values: level `cur` after `prev` is illegal. -/
def inStepNat (mn cap up down nAv both prev cur : Nat) : Bool :=
  (decide (0 < cur) && (decide (cur < mn) || decide (cap < cur) || decide (nAv = 1))) ||
  (decide (both = 1) && (decide (prev + up < cur) || decide (cur + down < prev)))

/-- The plant's four step parameters as values below `8`. -/
structure StepVals (w : Nat → Fp61) (p : PlantH) (mn cap up down : Nat) : Prop where
  hmn : evalR1csLin p.min w = Fp61.ofNat mn
  hcap : evalR1csLin p.cap w = Fp61.ofNat cap
  hup : evalR1csLin p.up w = Fp61.ofNat up
  hdown : evalR1csLin p.down w = Fp61.ofNat down
  lmn : mn < 8
  lcap : cap < 8
  lup : up < 8
  ldown : down < 8

theorem keeps_inStepR (p : PlantH) (notAv both prev cur : R1csLin) (b : TB) :
    Keeps b (inStepR p notAv both prev cur b).2 := by
  unfold inStepR
  exact (keeps_ltBounded _ _ _ b).trans ((keeps_ltBounded _ _ _ _).trans ((keeps_orBit _ _ _).trans
    ((keeps_orBit _ _ _).trans ((keeps_ltBounded _ _ _ _).trans ((keeps_andBit _ _ _).trans
    ((keeps_ltBounded _ _ _ _).trans ((keeps_ltBounded _ _ _ _).trans ((keeps_orBit _ _ _).trans
    ((keeps_andBit _ _ _).trans (keeps_orBit _ _ _))))))))))

/-- **`inStepR` is the step-legality indicator** on values below `8` and boolean availability
    bits. -/
theorem inStepR_sound {w : Nat → Fp61} {p : PlantH} {notAv both prev cur : R1csLin} {b : TB}
    {mn cap up down P C : Nat} (hv : StepVals w p mn cap up down)
    (hP : evalR1csLin prev w = Fp61.ofNat P) (hC : evalR1csLin cur w = Fp61.ofNat C)
    (hPl : P < 8) (hCl : C < 8) (hNA : IsBit w notAv) (hBo : IsBit w both)
    (h : Holds w (inStepR p notAv both prev cur b).2) :
    IsBit w (inStepR p notAv both prev cur b).1 ∧
    (evalR1csLin (inStepR p notAv both prev cur b).1 w = Fp61.ofNat 1 ↔
      inStepNat mn cap up down (evalR1csLin notAv w).val (evalR1csLin both w).val P C = true) := by
  let lo := ltBounded cur p.min 4 b
  let hi := ltBounded p.cap cur 4 lo.2
  let range := orBit lo.1 hi.1 hi.2
  let forbidden := orBit range.1 notAv range.2
  let on := ltBounded R1csLin.zero cur 4 forbidden.2
  let level := andBit on.1 forbidden.1 on.2
  let fastUp := ltBounded (linAdd prev p.up) cur 4 level.2
  let fastDown := ltBounded (linAdd cur p.down) prev 4 fastUp.2
  let fast := orBit fastUp.1 fastDown.1 fastDown.2
  let ramp := andBit both fast.1 fast.2
  have hOut : Holds w (orBit level.1 ramp.1 ramp.2).2 := h
  have hRa : Holds w ramp.2 := Holds.of_keeps (keeps_orBit _ _ _) hOut
  have hFa : Holds w fast.2 := Holds.of_keeps (keeps_andBit _ _ _) hRa
  have hFd : Holds w fastDown.2 := Holds.of_keeps (keeps_orBit _ _ _) hFa
  have hFu : Holds w fastUp.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hFd
  have hLe : Holds w level.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hFu
  have hOn : Holds w on.2 := Holds.of_keeps (keeps_andBit _ _ _) hLe
  have hFo : Holds w forbidden.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hOn
  have hRg : Holds w range.2 := Holds.of_keeps (keeps_orBit _ _ _) hFo
  have hHi : Holds w hi.2 := Holds.of_keeps (keeps_orBit _ _ _) hRg
  have hLo : Holds w lo.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hHi
  have sLo : IsBit w lo.1 ∧ (evalR1csLin lo.1 w = Fp61.ofNat 1 ↔ C < mn) :=
    ltBounded_sound hLo (by decide) hC hv.hmn (lt16 hCl) (lt16 hv.lmn)
  have sHi : IsBit w hi.1 ∧ (evalR1csLin hi.1 w = Fp61.ofNat 1 ↔ cap < C) :=
    ltBounded_sound hHi (by decide) hv.hcap hC (lt16 hv.lcap) (lt16 hCl)
  have sRg : IsBit w range.1 ∧ (evalR1csLin range.1 w = Fp61.ofNat 1 ↔
      evalR1csLin lo.1 w = Fp61.ofNat 1 ∨ evalR1csLin hi.1 w = Fp61.ofNat 1) :=
    orBit_sound hRg sLo.1 sHi.1
  have sFo : IsBit w forbidden.1 ∧ (evalR1csLin forbidden.1 w = Fp61.ofNat 1 ↔
      evalR1csLin range.1 w = Fp61.ofNat 1 ∨ evalR1csLin notAv w = Fp61.ofNat 1) :=
    orBit_sound hFo sRg.1 hNA
  have sOn : IsBit w on.1 ∧ (evalR1csLin on.1 w = Fp61.ofNat 1 ↔ 0 < C) :=
    ltBounded_sound hOn (by decide) (evalR1csLin_zero w) hC (by decide) (lt16 hCl)
  have sLe : IsBit w level.1 ∧ (evalR1csLin level.1 w = Fp61.ofNat 1 ↔
      evalR1csLin on.1 w = Fp61.ofNat 1 ∧ evalR1csLin forbidden.1 w = Fp61.ofNat 1) :=
    andBit_sound hLe sOn.1 sFo.1
  have sFu : IsBit w fastUp.1 ∧ (evalR1csLin fastUp.1 w = Fp61.ofNat 1 ↔ P + up < C) :=
    ltBounded_sound hFu (by decide) (evalR1csLin_linAdd_ofNat hP hv.hup) hC
      (by have := hv.lup; have : (2 : Nat) ^ 4 = 16 := rfl; omega) (lt16 hCl)
  have sFd : IsBit w fastDown.1 ∧ (evalR1csLin fastDown.1 w = Fp61.ofNat 1 ↔ C + down < P) :=
    ltBounded_sound hFd (by decide) (evalR1csLin_linAdd_ofNat hC hv.hdown) hP
      (by have := hv.ldown; have : (2 : Nat) ^ 4 = 16 := rfl; omega) (lt16 hPl)
  have sFa : IsBit w fast.1 ∧ (evalR1csLin fast.1 w = Fp61.ofNat 1 ↔
      evalR1csLin fastUp.1 w = Fp61.ofNat 1 ∨ evalR1csLin fastDown.1 w = Fp61.ofNat 1) :=
    orBit_sound hFa sFu.1 sFd.1
  have sRa : IsBit w ramp.1 ∧ (evalR1csLin ramp.1 w = Fp61.ofNat 1 ↔
      evalR1csLin both w = Fp61.ofNat 1 ∧ evalR1csLin fast.1 w = Fp61.ofNat 1) :=
    andBit_sound hRa hBo sFa.1
  have sOut : IsBit w (orBit level.1 ramp.1 ramp.2).1 ∧
      (evalR1csLin (orBit level.1 ramp.1 ramp.2).1 w = Fp61.ofNat 1 ↔
        evalR1csLin level.1 w = Fp61.ofNat 1 ∨ evalR1csLin ramp.1 w = Fp61.ofNat 1) :=
    orBit_sound hOut sLe.1 sRa.1
  refine ⟨sOut.1, ?_⟩
  show evalR1csLin (orBit level.1 ramp.1 ramp.2).1 w = Fp61.ofNat 1 ↔ _
  rw [sOut.2, sLe.2, sRa.2, sOn.2, sFo.2, sFa.2, sRg.2, sLo.2, sHi.2, sFu.2, sFd.2,
    ofNat_one_iff (x := evalR1csLin notAv w), ofNat_one_iff (x := evalR1csLin both w)]
  simp only [inStepNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-! ## 3. Three-bit equality and table lookup -/

theorem keeps_bitEq3R (bits : List R1csLin) (k : Nat) (b : TB) : Keeps b (bitEq3R bits k b).2 :=
  (keeps_andBit _ _ b).trans (keeps_andBit _ _ _)

theorem lit_sound {w : Nat → Fp61} {x : R1csLin} (hx : IsBit w x) (c : Nat) (hc : c ≤ 1) :
    IsBit w (if c = 1 then x else notBit x) ∧
    (evalR1csLin (if c = 1 then x else notBit x) w = Fp61.ofNat 1 ↔ (evalR1csLin x w).val = c) := by
  have hv := isBit_val hx
  split
  · rename_i h1; subst h1; exact ⟨hx, ofNat_one_iff⟩
  · rename_i h1
    have hc0 : c = 0 := by omega
    subst hc0
    refine ⟨(notBit_sound hx).1, ?_⟩
    rw [(notBit_sound hx).2]
    rcases hx with h | h <;> rw [h] <;> decide

/-- **`bitEq3R`**: on three boolean bits, the indicator of `bits = k` (`k < 8`). -/
theorem bitEq3R_sound {w : Nat → Fp61} {x0 x1 x2 : R1csLin} {k : Nat} {b : TB} (hk : k < 8)
    (h0 : IsBit w x0) (h1 : IsBit w x1) (h2 : IsBit w x2)
    (h : Holds w (bitEq3R [x0, x1, x2] k b).2) :
    IsBit w (bitEq3R [x0, x1, x2] k b).1 ∧
    (evalR1csLin (bitEq3R [x0, x1, x2] k b).1 w = Fp61.ofNat 1 ↔ bitsNat w [x0, x1, x2] = k) := by
  let lit := fun j => if (k >>> j) % 2 = 1 then [x0, x1, x2].getD j R1csLin.zero
    else notBit ([x0, x1, x2].getD j R1csLin.zero)
  let p01 := andBit (lit 0) (lit 1) b
  have hOut : Holds w (andBit p01.1 (lit 2) p01.2).2 := h
  have hP : Holds w p01.2 := Holds.of_keeps (keeps_andBit _ _ _) hOut
  have hb2 : ∀ j, (k >>> j) % 2 ≤ 1 := fun j => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have l0 : IsBit w (lit 0) ∧ (evalR1csLin (lit 0) w = Fp61.ofNat 1 ↔
      (evalR1csLin x0 w).val = (k >>> 0) % 2) := lit_sound h0 ((k >>> 0) % 2) (hb2 0)
  have l1 : IsBit w (lit 1) ∧ (evalR1csLin (lit 1) w = Fp61.ofNat 1 ↔
      (evalR1csLin x1 w).val = (k >>> 1) % 2) := lit_sound h1 ((k >>> 1) % 2) (hb2 1)
  have l2 : IsBit w (lit 2) ∧ (evalR1csLin (lit 2) w = Fp61.ofNat 1 ↔
      (evalR1csLin x2 w).val = (k >>> 2) % 2) := lit_sound h2 ((k >>> 2) % 2) (hb2 2)
  have s01 : IsBit w p01.1 ∧ (evalR1csLin p01.1 w = Fp61.ofNat 1 ↔
      evalR1csLin (lit 0) w = Fp61.ofNat 1 ∧ evalR1csLin (lit 1) w = Fp61.ofNat 1) :=
    andBit_sound hP l0.1 l1.1
  have sOut : IsBit w (andBit p01.1 (lit 2) p01.2).1 ∧
      (evalR1csLin (andBit p01.1 (lit 2) p01.2).1 w = Fp61.ofNat 1 ↔
        evalR1csLin p01.1 w = Fp61.ofNat 1 ∧ evalR1csLin (lit 2) w = Fp61.ofNat 1) :=
    andBit_sound hOut s01.1 l2.1
  refine ⟨sOut.1, ?_⟩
  show evalR1csLin (andBit p01.1 (lit 2) p01.2).1 w = Fp61.ofNat 1 ↔ _
  rw [sOut.2, s01.2, l0.2, l1.2, l2.2]
  have v0 := isBit_val h0
  have v1 := isBit_val h1
  have v2 := isBit_val h2
  simp only [bitsNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The value of `lookupAux`: the last `k ∈ ks` with `v = k` selects `tab k`, otherwise `a`. -/
def lookNat (v : Nat) (tab : Nat → Nat) (ks : List Nat) (a : Nat) : Nat :=
  ks.foldl (fun a k => if v = k then tab k else a) a

theorem keeps_lookupAux (bits table : List R1csLin) :
    ∀ (ks : List Nat) (acc : R1csLin) (b : TB), Keeps b (lookupAux bits table ks acc b).2
  | [], _, b => Keeps.refl b
  | _ :: ks, _, b => (keeps_bitEq3R _ _ b).trans ((keeps_selectVal _ _ _ _).trans
      (keeps_lookupAux bits table ks _ _))

theorem lookupAux_sound {w : Nat → Fp61} {x0 x1 x2 : R1csLin} {table : List R1csLin}
    {tab : Nat → Nat} (h0 : IsBit w x0) (h1 : IsBit w x1) (h2 : IsBit w x2)
    (htab : ∀ j ≤ 4, evalR1csLin (table.getD j R1csLin.zero) w = Fp61.ofNat (tab j)) :
    ∀ (ks : List Nat) (acc : R1csLin) (b : TB) (a : Nat), (∀ k ∈ ks, k ≤ 4) →
      evalR1csLin acc w = Fp61.ofNat a →
      Holds w (lookupAux [x0, x1, x2] table ks acc b).2 →
      evalR1csLin (lookupAux [x0, x1, x2] table ks acc b).1 w =
        Fp61.ofNat (lookNat (bitsNat w [x0, x1, x2]) tab ks a)
  | [], _, _, _, _, hA, _ => hA
  | k :: ks, acc, b, a, hks, hA, h => by
    let at_ := bitEq3R [x0, x1, x2] k b
    let s := selectVal at_.1 (table.getD k R1csLin.zero) acc at_.2
    have hRest : Holds w (lookupAux [x0, x1, x2] table ks s.1 s.2).2 := h
    have hS : Holds w s.2 := Holds.of_keeps (keeps_lookupAux _ _ ks _ _) hRest
    have hAt : Holds w at_.2 := Holds.of_keeps (keeps_selectVal _ _ _ _) hS
    have hk4 : k ≤ 4 := hks k List.mem_cons_self
    have sAt := bitEq3R_sound (k := k) (by omega) h0 h1 h2 hAt
    have sS : evalR1csLin s.1 w = if evalR1csLin at_.1 w = Fp61.ofNat 1
        then evalR1csLin (table.getD k R1csLin.zero) w else evalR1csLin acc w :=
      selectVal_sound hS sAt.1
    have hS1 : evalR1csLin s.1 w =
        Fp61.ofNat (if bitsNat w [x0, x1, x2] = k then tab k else a) := by
      rw [sS]
      by_cases hv : bitsNat w [x0, x1, x2] = k
      · have hat : evalR1csLin at_.1 w = Fp61.ofNat 1 := sAt.2.mpr hv
        simp only [hat, hv, ite_true, htab k hk4]
      · have hat : ¬ evalR1csLin at_.1 w = Fp61.ofNat 1 := fun h' => hv (sAt.2.mp h')
        simp only [hat, hv, ite_false, hA]
    have := lookupAux_sound h0 h1 h2 htab ks s.1 s.2 _
      (fun j hj => hks j (List.mem_cons_of_mem k hj)) hS1 hRest
    exact this

theorem lookNat_small (v : Nat) (tab : Nat → Nat) (hv : v ≤ 4) :
    lookNat v tab [1, 2, 3, 4] (tab 0) = tab v := by
  obtain rfl | rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  all_goals simp [lookNat]

theorem keeps_lookupR (bits table : List R1csLin) (b : TB) : Keeps b (lookupR bits table b).2 :=
  keeps_lookupAux _ _ _ _ _

/-- **`lookupR`**: on three boolean bits of value `v ≤ 4`, `table[v]`. -/
theorem lookupR_sound {w : Nat → Fp61} {x0 x1 x2 : R1csLin} {table : List R1csLin}
    {tab : Nat → Nat} {b : TB} (h0 : IsBit w x0) (h1 : IsBit w x1) (h2 : IsBit w x2)
    (htab : ∀ j ≤ 4, evalR1csLin (table.getD j R1csLin.zero) w = Fp61.ofNat (tab j))
    (hv : bitsNat w [x0, x1, x2] ≤ 4) (h : Holds w (lookupR [x0, x1, x2] table b).2) :
    evalR1csLin (lookupR [x0, x1, x2] table b).1 w = Fp61.ofNat (tab (bitsNat w [x0, x1, x2])) := by
  rw [← lookNat_small _ tab hv]
  exact lookupAux_sound h0 h1 h2 htab [1, 2, 3, 4] _ b (tab 0) (by decide) (htab 0 (by decide)) h

/-! ## 4. The cost table -/

/-- `costs[q] = Σ_{j < q} (j < width ? m0 : m1)`: the cost of level `q` with a cheap first
    segment of `width` units. -/
def costNat (wd m0 m1 : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => costNat wd m0 m1 q + (if q < wd then m0 else m1)

theorem costNat_le (wd m0 m1 : Nat) (h0 : m0 < 256) (h1 : m1 < 256) :
    ∀ q, costNat wd m0 m1 q ≤ 255 * q
  | 0 => Nat.le_refl 0
  | q + 1 => by
    have := costNat_le wd m0 m1 h0 h1 q
    simp only [costNat]
    split <;> omega

theorem getD_append_lt {α : Type} {l : List α} {x d : α} {j : Nat} (h : j < l.length) :
    (l ++ [x]).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq {α : Type} {l : List α} {x d : α} : (l ++ [x]).getD l.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

theorem keeps_costsAux (p : PlantH) :
    ∀ (qs : List Nat) (cs : List R1csLin) (b : TB), Keeps b (costsAux p qs cs b).2
  | [], _, b => Keeps.refl b
  | _ :: qs, _, b => (keeps_ltBounded _ _ _ b).trans ((keeps_selectVal _ _ _ _).trans
      (keeps_costsAux p qs _ _))

theorem costsAux_sound {w : Nat → Fp61} {p : PlantH} {wd m0 m1 : Nat}
    (hW : evalR1csLin p.width w = Fp61.ofNat wd) (hWl : wd < 8)
    (hM0 : evalR1csLin p.m0.2 w = Fp61.ofNat m0) (hM1 : evalR1csLin p.m1.2 w = Fp61.ofNat m1) :
    ∀ (k n : Nat) (cs : List R1csLin) (b : TB), cs.length = n + 1 →
      (∀ j ≤ n, evalR1csLin (cs.getD j R1csLin.zero) w = Fp61.ofNat (costNat wd m0 m1 j)) →
      n + k ≤ 15 → Holds w (costsAux p (List.range' n k) cs b).2 →
      (costsAux p (List.range' n k) cs b).1.length = n + k + 1 ∧
      ∀ j ≤ n + k, evalR1csLin ((costsAux p (List.range' n k) cs b).1.getD j R1csLin.zero) w =
        Fp61.ofNat (costNat wd m0 m1 j)
  | 0, n, cs, _, hl, hv, _, _ => ⟨hl, hv⟩
  | k + 1, n, cs, b, hl, hv, hk, h => by
    rw [List.range'_succ] at h ⊢
    let cheap := ltBounded (R1csLin.constNat n) p.width 4 b
    let nx := selectVal cheap.1 p.m0.2 p.m1.2 cheap.2
    let cs' := cs ++ [linAdd (cs.getLast?.getD R1csLin.zero) nx.1]
    have hRest : Holds w (costsAux p (List.range' (n + 1) k) cs' nx.2).2 := h
    have hNx : Holds w nx.2 := Holds.of_keeps (keeps_costsAux _ _ _ _) hRest
    have hCh : Holds w cheap.2 := Holds.of_keeps (keeps_selectVal _ _ _ _) hNx
    have p16 : (2 : Nat) ^ 4 = 16 := rfl
    have sCh : IsBit w cheap.1 ∧ (evalR1csLin cheap.1 w = Fp61.ofNat 1 ↔ n < wd) :=
      ltBounded_sound hCh (by decide) (evalR1csLin_constNat n w) hW (by omega) (by omega)
    have sNx : evalR1csLin nx.1 w = if evalR1csLin cheap.1 w = Fp61.ofNat 1
        then evalR1csLin p.m0.2 w else evalR1csLin p.m1.2 w := selectVal_sound hNx sCh.1
    have hNxv : evalR1csLin nx.1 w = Fp61.ofNat (if n < wd then m0 else m1) := by
      rw [sNx]
      by_cases hn : n < wd
      · have hc : evalR1csLin cheap.1 w = Fp61.ofNat 1 := sCh.2.mpr hn
        simp only [hc, hn, ite_true, hM0]
      · have hc : ¬ evalR1csLin cheap.1 w = Fp61.ofNat 1 := fun h' => hn (sCh.2.mp h')
        simp only [hc, hn, ite_false, hM1]
    have hLast : cs.getLast?.getD R1csLin.zero = cs.getD n R1csLin.zero := by
      rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    have hl' : cs'.length = n + 1 + 1 := by simp only [cs', List.length_append, hl, List.length_cons,
      List.length_nil]
    have hv' : ∀ j ≤ n + 1, evalR1csLin (cs'.getD j R1csLin.zero) w = Fp61.ofNat (costNat wd m0 m1 j) := by
      intro j hj
      by_cases hjn : j ≤ n
      · show evalR1csLin ((cs ++ [_]).getD j R1csLin.zero) w = _
        rw [getD_append_lt (by omega)]
        exact hv j hjn
      · have hj1 : j = cs.length := by omega
        show evalR1csLin ((cs ++ [_]).getD j R1csLin.zero) w = _
        rw [hj1, getD_append_eq, evalR1csLin_linAdd, hLast, hv n (Nat.le_refl n), hNxv,
          ← Fp61.ofNat_add_ring, hl]
        rfl
    have := costsAux_sound hW hWl hM0 hM1 k (n + 1) cs' nx.2 hl' hv' (by omega) hRest
    rw [show n + 1 + k = n + (k + 1) by omega] at this
    exact this

theorem keeps_costsR (p : PlantH) (b : TB) : Keeps b (costsR p b).2 := keeps_costsAux _ _ _ _

/-- **`costsR`**: five entries, `costs[q] = costNat q`. -/
theorem costsR_sound {w : Nat → Fp61} {p : PlantH} {wd m0 m1 : Nat} {b : TB}
    (hW : evalR1csLin p.width w = Fp61.ofNat wd) (hWl : wd < 8)
    (hM0 : evalR1csLin p.m0.2 w = Fp61.ofNat m0) (hM1 : evalR1csLin p.m1.2 w = Fp61.ofNat m1)
    (h : Holds w (costsR p b).2) :
    (costsR p b).1.length = 5 ∧ ∀ j ≤ 4,
      evalR1csLin ((costsR p b).1.getD j R1csLin.zero) w = Fp61.ofNat (costNat wd m0 m1 j) := by
  have := costsAux_sound hW hWl hM0 hM1 4 0 [R1csLin.zero] b rfl
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact evalR1csLin_zero w)
    (by decide) (by rw [← List.range_eq_range']; exact h)
  rw [← List.range_eq_range'] at this
  exact this

/-! ## 5. Prices and the Bellman inequalities -/

/-- An integer as a field element. -/
def fpOfInt (z : Int) : Fp61 :=
  if 0 ≤ z then Fp61.ofNat z.toNat else CommRingOps.neg (Fp61.ofNat (-z).toNat)

/-- The public price wires hold `i16` values. -/
def PricesI16 (w : Nat → Fp61) (price : Nat → Nat → Int) : Prop :=
  ∀ t < 3, ∀ bus < 2, -2 ^ 15 ≤ price t bus ∧ price t bus < 2 ^ 15 ∧
    w (2 * t + bus) = fpOfInt (price t bus)

/-- `SHIFT - next · p`, non-negative for `next ≤ 4` and an `i16` price. -/
def shiftNat (next : Nat) (z : Int) : Nat := ((costShift : Int) - next * z).toNat

theorem shiftNat_le {next : Nat} {z : Int} (hn : next ≤ 4) (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    shiftNat next z ≤ 2 ^ 18 := by
  unfold shiftNat costShift
  obtain rfl | rfl | rfl | rfl | rfl : next = 0 ∨ next = 1 ∨ next = 2 ∨ next = 3 ∨ next = 4 := by
    omega
  all_goals omega

theorem evalR1csLin_shiftedPrice {w : Nat → Fp61} {t bus next : Nat} {z : Int} (hn : next ≤ 4)
    (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) (hw : w (2 * t + bus) = fpOfInt z) :
    evalR1csLin (shiftedPrice t bus next) w = Fp61.ofNat (shiftNat next z) := by
  simp only [shiftedPrice, priceWire, evalR1csLin_linSub, evalR1csLin_linScale, evalR1csLin_constNat,
    evalR1csLin_wire, hw]
  apply Fp61.ext
  unfold fpOfInt shiftNat costShift
  obtain rfl | rfl | rfl | rfl | rfl : next = 0 ∨ next = 1 ∨ next = 2 ∨ next = 3 ∨ next = 4 := by
    omega
  all_goals
    split
    · simp only [CommRingOps.sub, CommRingOps.mul, Fp61.sub_val, Fp61.mul_val, Fp61.ofNat, p61_val]
      omega
    · simp only [CommRingOps.sub, CommRingOps.mul, CommRingOps.neg, Fp61.sub_val, Fp61.mul_val,
        Fp61.neg_val, Fp61.ofNat, p61_val]
      omega

/-- The Bellman right-hand side on values. -/
def rhsNat (wd m0 m1 : Nat) (dpv : Nat → Nat) (t next : Nat) (z : Int) : Nat :=
  costNat wd m0 m1 next + shiftNat next z + (if t + 1 < 3 then dpv (5 * (t + 1) + next) else 0)

theorem keeps_bellPriorR (p : PlantH) (dp : List R1csLin) (t next : Nat) (notAv both rhs : R1csLin) :
    ∀ (priors : List Nat) (b : TB), Keeps b (bellPriorR p dp t next notAv both rhs priors b)
  | [], b => Keeps.refl b
  | _ :: priors, b => (keeps_inStepR _ _ _ _ _ b).trans ((keeps_ltBounded _ _ _ _).trans
      ((keeps_eqZero _ _ _).trans (keeps_bellPriorR p dp t next notAv both rhs priors _)))

/-- The `dp` table as fifteen values below `2^23`. -/
def DpVals (w : Nat → Fp61) (dp : List R1csLin) (dpv : Nat → Nat) : Prop :=
  ∀ j < 15, evalR1csLin (dp.getD j R1csLin.zero) w = Fp61.ofNat (dpv j) ∧ dpv j < 2 ^ 23

theorem bellPriorR_sound {w : Nat → Fp61} {p : PlantH} {dp : List R1csLin} {t next : Nat}
    {notAv both rhs : R1csLin} {mn cap up down R : Nat} {dpv : Nat → Nat}
    (hv : StepVals w p mn cap up down) (hn : next ≤ 4) (ht : t < 3) (hNA : IsBit w notAv)
    (hBo : IsBit w both) (hR : evalR1csLin rhs w = Fp61.ofNat R) (hRl : R < 2 ^ 25)
    (hdp : DpVals w dp dpv) :
    ∀ (priors : List Nat) (b : TB), Holds w (bellPriorR p dp t next notAv both rhs priors b) →
      ∀ prior ∈ priors, prior ≤ 4 →
        inStepNat mn cap up down (evalR1csLin notAv w).val (evalR1csLin both w).val prior next = false →
        dpv (5 * t + prior) ≤ R
  | [], _, _ => fun _ h => nomatch h
  | pr :: priors, b, h => by
    let illegal := inStepR p notAv both (R1csLin.constNat pr) (R1csLin.constNat next) b
    let over := ltBounded rhs (dp.getD (5 * t + pr) R1csLin.zero) 25 illegal.2
    have hRest : Holds w (bellPriorR p dp t next notAv both rhs priors
        (eqZero over.1 (notBit illegal.1) over.2)) := h
    have hEq : Holds w (eqZero over.1 (notBit illegal.1) over.2) :=
      Holds.of_keeps (keeps_bellPriorR _ _ _ _ _ _ _ _ _) hRest
    have hOv : Holds w over.2 := Holds.of_keeps (keeps_eqZero _ _ _) hEq
    have hIl : Holds w illegal.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hOv
    intro prior hmem hp4 hlegal
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hD := hdp (5 * t + prior) (by omega)
      have sIl : IsBit w illegal.1 ∧ (evalR1csLin illegal.1 w = Fp61.ofNat 1 ↔
          inStepNat mn cap up down (evalR1csLin notAv w).val (evalR1csLin both w).val prior next = true) :=
        inStepR_sound hv (evalR1csLin_constNat prior w) (evalR1csLin_constNat next w) (by omega)
          (by omega) hNA hBo hIl
      have sOv : IsBit w over.1 ∧ (evalR1csLin over.1 w = Fp61.ofNat 1 ↔ R < dpv (5 * t + prior)) :=
        ltBounded_sound hOv (by decide) hR hD.1 hRl (by have := hD.2; omega)
      have hZ := eqZero_sound hEq
      have hIl0 : evalR1csLin illegal.1 w = Fp61.ofNat 0 := by
        rcases sIl.1 with h0 | h1
        · exact h0
        · rw [sIl.2.mp h1] at hlegal; cases hlegal
      have hNot : evalR1csLin (notBit illegal.1) w = Fp61.ofNat 1 :=
        ((notBit_sound sIl.1).2).mpr hIl0
      rcases hZ with hO0 | hN0
      · have : ¬ R < dpv (5 * t + prior) := fun hlt => by
          have h1 := sOv.2.mpr hlt
          rw [hO0] at h1
          exact absurd h1 (by decide)
        omega
      · rw [hNot] at hN0; exact absurd hN0 (by decide)
    · exact bellPriorR_sound hv hn ht hNA hBo hR hRl hdp priors _ hRest prior hmem' hp4 hlegal

theorem keeps_bellNextR (p : PlantH) (costs dp : List R1csLin) (t : Nat) (notAv both : R1csLin) :
    ∀ (nexts : List Nat) (b : TB), Keeps b (bellNextR p costs dp t notAv both nexts b)
  | [], b => Keeps.refl b
  | _ :: nexts, b => (keeps_selectVal _ _ _ b).trans ((keeps_bellPriorR _ _ _ _ _ _ _ _ _).trans
      (keeps_bellNextR p costs dp t notAv both nexts _))

/-- The price a plant on bus `busV` pays in period `t`. -/
def busPrice (price : Nat → Nat → Int) (busV t : Nat) : Int :=
  if busV = 1 then price t 1 else price t 0

theorem bellNextR_sound {w : Nat → Fp61} {p : PlantH} {costs dp : List R1csLin} {t : Nat}
    {notAv both : R1csLin} {mn cap up down wd m0 m1 : Nat} {dpv : Nat → Nat}
    {price : Nat → Nat → Int}
    (hv : StepVals w p mn cap up down) (ht : t < 3) (hNA : IsBit w notAv) (hBo : IsBit w both)
    (hBus : IsBit w p.bus)
    (hCosts : ∀ j ≤ 4, evalR1csLin (costs.getD j R1csLin.zero) w = Fp61.ofNat (costNat wd m0 m1 j))
    (hm0 : m0 < 256) (hm1 : m1 < 256) (hdp : DpVals w dp dpv) (hPr : PricesI16 w price) :
    ∀ (nexts : List Nat) (b : TB), Holds w (bellNextR p costs dp t notAv both nexts b) →
      ∀ next ∈ nexts, next ≤ 4 → ∀ prior ≤ 4,
        inStepNat mn cap up down (evalR1csLin notAv w).val (evalR1csLin both w).val prior next = false →
        dpv (5 * t + prior) ≤
          rhsNat wd m0 m1 dpv t next (busPrice price (evalR1csLin p.bus w).val t)
  | [], _, _ => fun _ h => nomatch h
  | nx :: nexts, b, h => by
    let shifted := selectVal p.bus (shiftedPrice t 1 nx) (shiftedPrice t 0 nx) b
    have hRest : Holds w (bellNextR p costs dp t notAv both nexts
        (bellPriorR p dp t nx notAv both (bellRhs costs dp t nx shifted.1) (List.range 5) shifted.2)) := h
    have hPri : Holds w (bellPriorR p dp t nx notAv both (bellRhs costs dp t nx shifted.1)
        (List.range 5) shifted.2) := Holds.of_keeps (keeps_bellNextR _ _ _ _ _ _ _ _) hRest
    have hSh : Holds w shifted.2 := Holds.of_keeps (keeps_bellPriorR _ _ _ _ _ _ _ _ _) hPri
    intro next hmem hn4 prior hp4 hlegal
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · obtain ⟨p1a, p1b, p1w⟩ := hPr t ht 1 (by decide)
      obtain ⟨p0a, p0b, p0w⟩ := hPr t ht 0 (by decide)
      have sSh : evalR1csLin shifted.1 w = if evalR1csLin p.bus w = Fp61.ofNat 1
          then evalR1csLin (shiftedPrice t 1 next) w else evalR1csLin (shiftedPrice t 0 next) w :=
        selectVal_sound hSh hBus
      have hShv : evalR1csLin shifted.1 w =
          Fp61.ofNat (shiftNat next (busPrice price (evalR1csLin p.bus w).val t)) := by
        rw [sSh, busPrice]
        by_cases hb1 : (evalR1csLin p.bus w).val = 1
        · have hb : evalR1csLin p.bus w = Fp61.ofNat 1 := ofNat_one_iff.mpr hb1
          simp only [hb, ite_true]
          exact evalR1csLin_shiftedPrice hn4 p1a p1b p1w
        · have hb : ¬ evalR1csLin p.bus w = Fp61.ofNat 1 := fun h' => hb1 (ofNat_one_iff.mp h')
          simp only [hb, hb1, ite_false]
          exact evalR1csLin_shiftedPrice hn4 p0a p0b p0w
      have hShl : shiftNat next (busPrice price (evalR1csLin p.bus w).val t) ≤ 2 ^ 18 := by
        unfold busPrice
        split
        · exact shiftNat_le hn4 p1a p1b
        · exact shiftNat_le hn4 p0a p0b
      have hCn := hCosts next hn4
      have hCl := costNat_le wd m0 m1 hm0 hm1 next
      have hRv : evalR1csLin (bellRhs costs dp t next shifted.1) w =
          Fp61.ofNat (rhsNat wd m0 m1 dpv t next (busPrice price (evalR1csLin p.bus w).val t)) := by
        unfold bellRhs rhsNat
        split
        · rename_i htt
          rw [evalR1csLin_linAdd_ofNat (evalR1csLin_linAdd_ofNat hCn hShv)
            (hdp (5 * (t + 1) + next) (by omega)).1]
        · rename_i htt
          rw [evalR1csLin_linAdd_ofNat hCn hShv, Nat.add_zero]
      have hRl : rhsNat wd m0 m1 dpv t next (busPrice price (evalR1csLin p.bus w).val t) < 2 ^ 25 := by
        unfold rhsNat
        have hd : (if t + 1 < 3 then dpv (5 * (t + 1) + next) else 0) < 2 ^ 23 := by
          split
          · exact (hdp _ (by omega)).2
          · exact Nat.two_pow_pos 23
        have : (2 : Nat) ^ 25 = 33554432 := rfl
        have : (2 : Nat) ^ 23 = 8388608 := rfl
        have : (2 : Nat) ^ 18 = 262144 := rfl
        omega
      exact bellPriorR_sound hv hn4 ht hNA hBo hRv hRl hdp (List.range 5) _ hPri prior
        (List.mem_range.mpr (by omega)) hp4 hlegal
    · exact bellNextR_sound hv ht hNA hBo hBus hCosts hm0 hm1 hdp hPr nexts _ hRest next hmem' hn4
        prior hp4 hlegal

/-! ## 6. One period -/

theorem ofNat_mul_ring (a b : Nat) :
    Fp61.ofNat (a * b) = CommRingOps.mul (Fp61.ofNat a) (Fp61.ofNat b) := by
  apply Fp61.ext
  simp only [CommRingOps.mul, Fp61.mul_val, Fp61.ofNat]
  exact Nat.mul_mod a b p61

theorem inStepNat_false_le {mn cap up down a bo P Q : Nat}
    (h : inStepNat mn cap up down a bo P Q = false) : Q ≤ cap ∨ Q = 0 := by
  unfold inStepNat at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  omega

/-- Availability of period `t` as a value. -/
def availV (w : Nat → Fp61) (p : PlantH) (t : Nat) : Nat :=
  (evalR1csLin (p.avail.getD t R1csLin.zero) w).val

/-- The ramp applies in period `t` when the plant is available in `t` and (for `t > 0`) in `t - 1`. -/
def bothV (w : Nat → Fp61) (p : PlantH) (t : Nat) : Nat :=
  if t = 0 then availV w p 0 else availV w p t * availV w p (t - 1)

/-- The plan level of a period, and how the running state advances. -/
def injAdd (busV q t : Nat) : Nat := 2 ^ (6 * t) * (if busV = 1 then 8 * q else q)

theorem list_three {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem bitsNat_three_lt {w : Nat → Fp61} {x0 x1 x2 : R1csLin} (h0 : IsBit w x0) (h1 : IsBit w x1)
    (h2 : IsBit w x2) : bitsNat w [x0, x1, x2] < 8 := by
  have := isBit_val h0; have := isBit_val h1; have := isBit_val h2
  simp only [bitsNat]; omega

theorem keeps_periodR (p : PlantH) (costs dp : List R1csLin) (acc : PeriodAcc) (t : Nat) (b : TB) :
    Keeps b (periodR p costs dp acc t b).2 := by
  unfold periodR
  refine (keeps_unpackBits 3 b).trans (Keeps.trans ?_ ((keeps_inStepR _ _ _ _ _ _).trans
    ((keeps_linEq _ _ _).trans ((keeps_selectVal _ _ _ _).trans ((keeps_lookupR _ _ _).trans
    (keeps_bellNextR _ _ _ _ _ _ _ _))))))
  split
  · exact Keeps.refl _
  · exact keeps_andBit _ _ _

/-- **One period**: the plan level `Q < 8` is a legal step from the previous level, the running
    injections and cost advance by its injection and its cost, and the period's Bellman
    inequalities hold. -/
theorem periodR_sound {w : Nat → Fp61} {p : PlantH} {costs dp : List R1csLin} {acc : PeriodAcc}
    {t : Nat} {b : TB} {mn cap up down wd m0 m1 P I CO : Nat} {dpv : Nat → Nat}
    {price : Nat → Nat → Int}
    (hv : StepVals w p mn cap up down) (hcap4 : cap ≤ 4) (ht : t < 3)
    (hAv : ∀ t < 3, IsBit w (p.avail.getD t R1csLin.zero)) (hBus : IsBit w p.bus)
    (hCosts : ∀ j ≤ 4, evalR1csLin (costs.getD j R1csLin.zero) w = Fp61.ofNat (costNat wd m0 m1 j))
    (hm0 : m0 < 256) (hm1 : m1 < 256) (hdp : DpVals w dp dpv) (hPr : PricesI16 w price)
    (hP : evalR1csLin acc.prev w = Fp61.ofNat P) (hPl : P < 8)
    (hI : evalR1csLin acc.inj w = Fp61.ofNat I) (hCO : evalR1csLin acc.cost w = Fp61.ofNat CO)
    (h : Holds w (periodR p costs dp acc t b).2) :
    ∃ Q, Q < 8 ∧
      inStepNat mn cap up down (1 - availV w p t) (bothV w p t) P Q = false ∧
      evalR1csLin (periodR p costs dp acc t b).1.prev w = Fp61.ofNat Q ∧
      evalR1csLin (periodR p costs dp acc t b).1.inj w =
        Fp61.ofNat (I + injAdd (evalR1csLin p.bus w).val Q t) ∧
      evalR1csLin (periodR p costs dp acc t b).1.cost w = Fp61.ofNat (CO + costNat wd m0 m1 Q) ∧
      ∀ next ≤ 4, ∀ prior ≤ 4,
        inStepNat mn cap up down (1 - availV w p t) (bothV w p t) prior next = false →
        dpv (5 * t + prior) ≤ rhsNat wd m0 m1 dpv t next (busPrice price (evalR1csLin p.bus w).val t) := by
  let q := unpackBits 3 b
  let av := p.avail.getD t R1csLin.zero
  let notAv := notBit av
  let both := if t = 0 then (av, q.2) else andBit av (p.avail.getD (t - 1) R1csLin.zero) q.2
  let bad := inStepR p notAv both.1 acc.prev q.1.2 both.2
  let b1 := linEq bad.1 R1csLin.zero bad.2
  let inj := selectVal p.bus (linScale (Fp61.ofNat 8) q.1.2) q.1.2 b1
  let charge := lookupR q.1.1 costs inj.2
  have hB2 : Holds w (bellmanR p costs dp t notAv both.1 charge.2) := h
  have hCh : Holds w charge.2 := Holds.of_keeps (keeps_bellNextR _ _ _ _ _ _ _ _) hB2
  have hIn : Holds w inj.2 := Holds.of_keeps (keeps_lookupR _ _ _) hCh
  have hB1 : Holds w b1 := Holds.of_keeps (keeps_selectVal _ _ _ _) hIn
  have hBad : Holds w bad.2 := Holds.of_keeps (keeps_linEq _ _ _) hB1
  have hBothK : Keeps q.2 both.2 := by
    show Keeps q.2 (if t = 0 then (av, q.2) else andBit av _ q.2).2
    split
    · exact Keeps.refl _
    · exact keeps_andBit _ _ _
  have hBo : Holds w both.2 := Holds.of_keeps (keeps_inStepR _ _ _ _ _ _) hBad
  have hQ : Holds w q.2 := Holds.of_keeps hBothK hBo
  have sQ : UnpackOk w 3 q.1 := unpackBits_sound hQ
  obtain ⟨x0, x1, x2, hx⟩ := list_three sQ.1
  have hxb : IsBit w x0 ∧ IsBit w x1 ∧ IsBit w x2 := by
    have hb := sQ.2.1
    rw [hx] at hb
    exact ⟨hb x0 (by simp), hb x1 (by simp), hb x2 (by simp)⟩
  have hQv : evalR1csLin q.1.2 w = Fp61.ofNat (bitsNat w [x0, x1, x2]) := by rw [sQ.2.2.2, hx]
  have hQl := bitsNat_three_lt hxb.1 hxb.2.1 hxb.2.2
  have hAvt := hAv t ht
  have hNA : IsBit w notAv := (notBit_sound hAvt).1
  have hNAv : (evalR1csLin notAv w).val = 1 - availV w p t := by
    show (evalR1csLin (notBit (p.avail.getD t R1csLin.zero)) w).val = _
    unfold availV
    simp only [notBit, evalR1csLin_linSub, evalR1csLin_one]
    rcases hAvt with h0 | h1 <;> rw [show evalR1csLin (p.avail.getD t R1csLin.zero) w = _ from ‹_›] <;> decide
  have sBoth : IsBit w both.1 ∧ (evalR1csLin both.1 w).val = bothV w p t := by
    show IsBit w (if t = 0 then (av, q.2) else andBit av _ q.2).1 ∧
      (evalR1csLin (if t = 0 then (av, q.2) else andBit av _ q.2).1 w).val = _
    unfold bothV
    split
    · rename_i ht0
      subst ht0
      exact ⟨hAvt, rfl⟩
    · rename_i ht0
      have hAv' := hAv (t - 1) (by omega)
      have hBh : Holds w (andBit av (p.avail.getD (t - 1) R1csLin.zero) q.2).2 := by
        have : both = andBit av (p.avail.getD (t - 1) R1csLin.zero) q.2 := by
          show (if t = 0 then (av, q.2) else _) = _
          simp only [ht0, ite_false]
        rw [← this]; exact hBo
      have sA := andBit_sound hBh hAvt hAv'
      have hm := mulW_sound (x := av) (y := p.avail.getD (t - 1) R1csLin.zero) (b := q.2) hBh
      refine ⟨sA.1, ?_⟩
      unfold availV
      show (evalR1csLin (mulW av _ q.2).1 w).val = _
      rw [hm]
      rcases hAvt with h0 | h1 <;> rcases hAv' with h0' | h1' <;>
        simp only [av] at * <;> rw [‹evalR1csLin (p.avail.getD t R1csLin.zero) w = _›,
          ‹evalR1csLin (p.avail.getD (t - 1) R1csLin.zero) w = _›] <;> decide
  have sBad := inStepR_sound hv hP hQv hPl hQl hNA sBoth.1 hBad
  have hBad0 := linEq_sound (w := w) hB1
  rw [evalR1csLin_zero] at hBad0
  have hf : inStepNat mn cap up down (evalR1csLin notAv w).val (evalR1csLin both.1 w).val P
      (bitsNat w [x0, x1, x2]) = false := by
    cases hb : inStepNat mn cap up down (evalR1csLin notAv w).val (evalR1csLin both.1 w).val P
        (bitsNat w [x0, x1, x2])
    · rfl
    · have := sBad.2.mpr hb
      rw [hBad0] at this
      exact absurd this (by decide)
  refine ⟨bitsNat w [x0, x1, x2], hQl, ?_, hQv, ?_, ?_, ?_⟩
  · rw [← hNAv, ← sBoth.2]; exact hf
  · have sInj : evalR1csLin inj.1 w = if evalR1csLin p.bus w = Fp61.ofNat 1
        then evalR1csLin (linScale (Fp61.ofNat 8) q.1.2) w else evalR1csLin q.1.2 w :=
      selectVal_sound hIn hBus
    show evalR1csLin (linAdd acc.inj (linScale (Fp61.ofNat (2 ^ (6 * t))) inj.1)) w = _
    rw [evalR1csLin_linAdd, evalR1csLin_linScale, hI, sInj, evalR1csLin_linScale, hQv]
    unfold injAdd
    by_cases hb1 : (evalR1csLin p.bus w).val = 1
    · have hb : evalR1csLin p.bus w = Fp61.ofNat 1 := ofNat_one_iff.mpr hb1
      simp only [hb1, ite_true]
      simp only [hb, ite_true, Fp61.ofNat_add_ring, ofNat_mul_ring]
    · have hb : ¬ evalR1csLin p.bus w = Fp61.ofNat 1 := fun h' => hb1 (ofNat_one_iff.mp h')
      simp only [hb1, ite_false]
      simp only [hb, ite_false, Fp61.ofNat_add_ring, ofNat_mul_ring]
  · have hChS : Holds w (lookupR [x0, x1, x2] costs inj.2).2 := by rw [← hx]; exact hCh
    have hQ4 : bitsNat w [x0, x1, x2] ≤ 4 := by
      rcases inStepNat_false_le hf with h' | h' <;> omega
    have sL := lookupR_sound (b := inj.2) hxb.1 hxb.2.1 hxb.2.2 hCosts hQ4 hChS
    show evalR1csLin (linAdd acc.cost charge.1) w = _
    have hc : charge.1 = (lookupR [x0, x1, x2] costs inj.2).1 := by
      show (lookupR q.1.1 costs inj.2).1 = _
      rw [hx]
    rw [hc]
    exact evalR1csLin_linAdd_ofNat hCO sL
  · intro next hn prior hp hlegal
    rw [← hNAv, ← sBoth.2] at hlegal
    exact bellNextR_sound hv ht hNA sBoth.1 hBus hCosts hm0 hm1 hdp hPr (List.range 5) _ hB2 next
      (List.mem_range.mpr (by omega)) hn prior hp hlegal

/-! ## 7. The plant -/

theorem keeps_unpacksR (n : Nat) : ∀ (k : Nat) (b : TB), Keeps b (unpacksR n k b).2
  | 0, b => Keeps.refl b
  | k + 1, b => (keeps_unpackBits n b).trans (keeps_unpacksR n k _)

theorem unpacksR_sound {w : Nat → Fp61} (n : Nat) :
    ∀ (k : Nat) (b : TB), Holds w (unpacksR n k b).2 →
      (unpacksR n k b).1.length = k ∧ ∀ c ∈ (unpacksR n k b).1, UnpackOk w n c
  | 0, _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | k + 1, b, h => by
    obtain ⟨hl, hc⟩ := unpacksR_sound n k (unpackBits n b).2 h
    have hU : UnpackOk w n (unpackBits n b).1 :=
      unpackBits_sound (Holds.of_keeps (keeps_unpacksR n k _) h)
    refine ⟨by simp only [unpacksR, List.length_cons, hl], ?_⟩
    intro c hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hU
    · exact hc c hm'

theorem evalR1csLin_shiftSum {w : Nat → Fp61} :
    ∀ xs : List (R1csLin × Nat),
      evalR1csLin (shiftSum xs) w = Fp61.ofNat ((xs.map fun e => (evalR1csLin e.1 w).val * 2 ^ e.2).sum)
  | [] => evalR1csLin_zero w
  | (x, k) :: rest => by
    simp only [shiftSum, List.map_cons, List.sum_cons, evalR1csLin_linAdd, evalR1csLin_linScale,
      evalR1csLin_shiftSum rest]
    conv => lhs; rw [fp_eq_ofNat_val (evalR1csLin x w)]
    rw [← ofNat_mul_ring, ← Fp61.ofNat_add_ring, Nat.mul_comm]

theorem zipIdx_bits_sum {w : Nat → Fp61} :
    ∀ (l : List R1csLin) (k : Nat),
      ((l.zipIdx k).map fun e => (evalR1csLin e.1 w).val * 2 ^ e.2).sum = 2 ^ k * bitsNat w l
  | [], _ => by simp [bitsNat]
  | x :: xs, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_bits_sum xs (k + 1)]
    simp only [bitsNat, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
    rw [Nat.mul_comm (evalR1csLin x w).val, Nat.mul_comm 2 (bitsNat w xs)]

/-- The low packed limb, on the values of its parts. -/
theorem packedLo_eval {w : Nat → Fp61} {p : PlantH}
    {bus mn cap up down init width a0 a1 a2 m0 x0 x1 : Nat}
    (hb : (evalR1csLin p.bus w).val = bus) (hmn : (evalR1csLin p.min w).val = mn)
    (hcap : (evalR1csLin p.cap w).val = cap) (hup : (evalR1csLin p.up w).val = up)
    (hdown : (evalR1csLin p.down w).val = down) (hinit : (evalR1csLin p.initial w).val = init)
    (hwd : (evalR1csLin p.width w).val = width)
    (ha0 : (evalR1csLin (p.avail.getD 0 R1csLin.zero) w).val = a0)
    (ha1 : (evalR1csLin (p.avail.getD 1 R1csLin.zero) w).val = a1)
    (ha2 : (evalR1csLin (p.avail.getD 2 R1csLin.zero) w).val = a2)
    (hm0 : (evalR1csLin p.m0.2 w).val = m0)
    (hx0 : (evalR1csLin (p.m1.1.getD 0 R1csLin.zero) w).val = x0)
    (hx1 : (evalR1csLin (p.m1.1.getD 1 R1csLin.zero) w).val = x1) :
    evalR1csLin p.packedLo w = Fp61.ofNat ([bus * 2 ^ 0, mn * 2 ^ 1, cap * 2 ^ 4, up * 2 ^ 7,
      down * 2 ^ 10, init * 2 ^ 13, width * 2 ^ 16, a0 * 2 ^ 19, a1 * 2 ^ 20, a2 * 2 ^ 21,
      m0 * 2 ^ 22, x0 * 2 ^ 30, x1 * 2 ^ 31].sum) := by
  rw [PlantH.packedLo, evalR1csLin_shiftSum]
  dsimp only [List.map]
  rw [hb, hmn, hcap, hup, hdown, hinit, hwd, ha0, ha1, ha2, hm0, hx0, hx1]

theorem lo_lt {bus mn cap up down init width a0 a1 a2 m0 x0 x1 : Nat} (h1 : bus ≤ 1) (h2 : mn < 8)
    (h3 : cap < 8) (h4 : up < 8) (h5 : down < 8) (h6 : init < 8) (h7 : width < 8) (h8 : a0 ≤ 1)
    (h9 : a1 ≤ 1) (h10 : a2 ≤ 1) (h11 : m0 < 256) (h12 : x0 ≤ 1) (h13 : x1 ≤ 1) :
    [bus * 2 ^ 0, mn * 2 ^ 1, cap * 2 ^ 4, up * 2 ^ 7, down * 2 ^ 10, init * 2 ^ 13,
      width * 2 ^ 16, a0 * 2 ^ 19, a1 * 2 ^ 20, a2 * 2 ^ 21, m0 * 2 ^ 22, x0 * 2 ^ 30,
      x1 * 2 ^ 31].sum < 2 ^ 32 := by
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
    List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
    List.sum_cons, List.sum_nil]
  simp only [Nat.reducePow]
  omega

/-- The high packed limb: the bits of `m1` from bit 2. -/
theorem packedHi_eval {w : Nat → Fp61} {p : PlantH} :
    evalR1csLin p.packedHi w = Fp61.ofNat (bitsNat w (p.m1.1.drop 2)) := by
  rw [PlantH.packedHi, evalR1csLin_shiftSum, zipIdx_bits_sum, Nat.pow_zero, Nat.one_mul]

/-- The private plant: bus, the six 3-bit fields, the three availability bits, the two marginal
    costs and the eight salt limbs. -/
structure PlantVals where
  bus : Nat
  mn : Nat
  cap : Nat
  up : Nat
  down : Nat
  init : Nat
  width : Nat
  a0 : Nat
  a1 : Nat
  a2 : Nat
  m0 : Nat
  m1 : Nat
  salts : List Nat

/-- The availability bit of period `t`. -/
def PlantVals.a (v : PlantVals) (t : Nat) : Nat := if t = 0 then v.a0 else if t = 1 then v.a1 else v.a2

/-- The low `u32` limb of the packed plant word `Plant::pack`: `bus | fields << (1 + 3 i) |
    avail << (19 + t) | m0 << 22 | m1 << 30`, of which the low two bits of `m1` fit. -/
def PlantVals.lo (v : PlantVals) : Nat :=
  [v.bus * 2 ^ 0, v.mn * 2 ^ 1, v.cap * 2 ^ 4, v.up * 2 ^ 7, v.down * 2 ^ 10, v.init * 2 ^ 13,
    v.width * 2 ^ 16, v.a0 * 2 ^ 19, v.a1 * 2 ^ 20, v.a2 * 2 ^ 21, v.m0 * 2 ^ 22,
    v.m1 % 2 * 2 ^ 30, v.m1 / 2 % 2 * 2 ^ 31].sum

/-- The high limb: the top six bits of `m1`. -/
def PlantVals.hi (v : PlantVals) : Nat := v.m1 / 4

/-- Header limb pairs `(tag, epoch[0], epoch[1], slot)` (epoch as four `u32` limbs). -/
def localHeaderNat (epoch : List Nat) (slot tag : Nat) : List (Nat × Nat) :=
  [(tag, 0), (epoch.getD 0 0, epoch.getD 1 0), (epoch.getD 2 0, epoch.getD 3 0), (slot, 0)]

/-- The header-state parameters `start .. start + 16` hold the permuted header state of a seal
    with header `(tag, epoch, slot)` over `len` body words. -/
def StateOk (w : Nat → Fp61) (start : Nat) (epoch : List Nat) (slot tag len : Nat) : Prop :=
  (paramWires start 16).map (fun x => (evalR1csLin x w).val) =
    headerStateNat (localHeaderNat epoch slot tag) len

/-- The plant is in range, seals to the public plant digest, and is valid (`Plant::valid`). -/
def PlantOk (w : Nat → Fp61) (epoch : List Nat) (slot : Nat) (v : PlantVals) : Prop :=
  v.bus ≤ 1 ∧ v.mn < 8 ∧ v.cap < 8 ∧ v.up < 8 ∧ v.down < 8 ∧ v.init < 8 ∧ v.width < 8 ∧
  v.a0 ≤ 1 ∧ v.a1 ≤ 1 ∧ v.a2 ≤ 1 ∧ v.m0 < 256 ∧ v.m1 < 256 ∧ v.salts.length = 8 ∧
  (∀ l < 6, (w (6 + l)).val = Guardrail.at_ Guardrail.natOps
    (sealWordsNat (localHeaderNat epoch slot plantTag) ([(v.lo, v.hi)] ++ saltPairsNat v.salts)) l) ∧
  v.cap ≤ 4 ∧ v.up ≤ 4 ∧ v.down ≤ 4 ∧ v.mn ≤ v.cap ∧ v.init ≤ v.cap ∧ v.width ≤ v.cap ∧
  ¬ (0 < v.init ∧ v.init < v.mn)

theorem keeps_notLtR (x y : R1csLin) (b : TB) : Keeps b (notLtR x y b) :=
  (keeps_ltBounded _ _ _ b).trans (keeps_linEq _ _ _)

theorem notLtR_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} {A B : Nat}
    (hA : evalR1csLin x w = Fp61.ofNat A) (hB : evalR1csLin y w = Fp61.ofNat B) (hAl : A < 16)
    (hBl : B < 16) (h : Holds w (notLtR x y b)) : B ≤ A := by
  have hL : Holds w (ltBounded x y 4 b).2 := Holds.of_keeps (keeps_linEq _ _ _) h
  have s := ltBounded_sound hL (by decide) hA hB hAl hBl
  have hz := linEq_sound (w := w) h
  rw [evalR1csLin_zero] at hz
  have : ¬ A < B := fun hlt => by
    have h1 := s.2.mpr hlt
    rw [hz] at h1
    exact absurd h1 (by decide)
  omega

theorem list_six {α : Type} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a, b, c, d, e, f] := by
  match l, h with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩

theorem list_eight {α : Type} {l : List α} (h : l.length = 8) :
    ∃ a b, ∃ rest : List α, l = a :: b :: rest ∧ rest.length = 6 := by
  match l, h with
  | a :: b :: rest, h => exact ⟨a, b, rest, rfl, by simp at h; omega⟩

theorem unpack_val_lt {w : Nat → Fp61} {n : Nat} {r : List R1csLin × R1csLin} (h : UnpackOk w n r)
    (hn : n ≤ 60) : (evalR1csLin r.2 w).val = bitsNat w r.1 := by
  rw [h.2.2.2]; exact ofNat_val_of_lt (Nat.lt_trans h.2.2.1 (pow_le_p61 hn))

theorem isBit_of_lt2 {w : Nat → Fp61} {l : R1csLin} {v : Nat} (h : evalR1csLin l w = Fp61.ofNat v)
    (hv : v < 2) : IsBit w l := by
  unfold IsBit; rw [h]
  obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
  · exact .inl rfl
  · exact .inr rfl

/-- Facts about the plant handles that the rest of the relation uses. -/
structure PlantFacts (w : Nat → Fp61) (p : PlantH) (v : PlantVals) : Prop where
  bus : IsBit w p.bus ∧ (evalR1csLin p.bus w).val = v.bus
  step : StepVals w p v.mn v.cap v.up v.down
  initial : evalR1csLin p.initial w = Fp61.ofNat v.init
  width : evalR1csLin p.width w = Fp61.ofNat v.width
  initBits : ∃ x0 x1 x2, p.initBits = [x0, x1, x2] ∧ IsBit w x0 ∧ IsBit w x1 ∧ IsBit w x2 ∧
    bitsNat w [x0, x1, x2] = v.init
  avail : ∀ t < 3, IsBit w (p.avail.getD t R1csLin.zero) ∧ availV w p t = v.a t
  m0 : evalR1csLin p.m0.2 w = Fp61.ofNat v.m0
  m1 : evalR1csLin p.m1.2 w = Fp61.ofNat v.m1

theorem keeps_plantR (b : TB) : Keeps b (plantR b).2 := by
  unfold plantR
  exact (keeps_unpackBits 1 b).trans ((keeps_unpacksR 3 6 _).trans ((keeps_unpacksR 1 3 _).trans
    ((keeps_unpackBits 8 _).trans ((keeps_unpackBits 8 _).trans
    ((keeps_portR.keeps_allocBases_ 8 _).trans ((keeps_sealFromR _ _ _ _).trans
    ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans
    ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans
    ((keeps_ltBounded _ _ _ _).trans ((keeps_ltBounded _ _ _ _).trans ((keeps_andBit _ _ _).trans
    (keeps_linEq _ _ _))))))))))))))))

theorem unpack_lt_p61 {w : Nat → Fp61} {n : Nat} {r : List R1csLin × R1csLin} (h : UnpackOk w n r)
    (hn : n ≤ 60) : bitsNat w r.1 < p61 := Nat.lt_trans h.2.2.1 (pow_le_p61 hn)

theorem bitsNat_cons2 {w : Nat → Fp61} {x0 x1 : R1csLin} {rest : List R1csLin} (h0 : IsBit w x0)
    (h1 : IsBit w x1) :
    bitsNat w (x0 :: x1 :: rest) % 2 = (evalR1csLin x0 w).val ∧
    bitsNat w (x0 :: x1 :: rest) / 2 % 2 = (evalR1csLin x1 w).val ∧
    bitsNat w (x0 :: x1 :: rest) / 4 = bitsNat w rest := by
  have := isBit_val h0; have := isBit_val h1
  simp only [bitsNat]
  omega

/-- **The plant opening**: a satisfying assignment has a plant in range, sealed to the public
    plant digest and valid, and the plant handles evaluate to it. -/
theorem plantR_sound {w : Nat → Fp61} {b : TB} {epoch : List Nat} {slot : Nat}
    (hSt : StateOk w 18 epoch slot plantTag 5) (h : Holds w (plantR b).2) :
    ∃ v : PlantVals, PlantOk w epoch slot v ∧ PlantFacts w (plantR b).1 v := by
  let bus := unpackBits 1 b
  let fields := unpacksR 3 6 bus.2
  let avail := unpacksR 1 3 fields.2
  let m0 := unpackBits 8 avail.2
  let m1 := unpackBits 8 m0.2
  let salts := allocBases 8 m1.2
  let p : PlantH := ⟨bus.1.2, fields.1, avail.1.map (·.2), m0.1, m1.1⟩
  let sealed := sealFromR (paramWires 18 16) (pairsFlat ([(p.packedLo, p.packedHi)] ++ saltPairs salts.1))
    (paramWires 6 6) salts.2
  let four := R1csLin.constNat 4
  let v1 := notLtR four p.cap sealed
  let v2 := notLtR four p.up v1
  let v3 := notLtR four p.down v2
  let v4 := notLtR p.cap p.min v3
  let v5 := notLtR p.cap p.initial v4
  let v6 := notLtR p.cap p.width v5
  let initOn := ltBounded R1csLin.zero p.initial 4 v6
  let small := ltBounded p.initial p.min 4 initOn.2
  let inv := andBit initOn.1 small.1 small.2
  have hEnd : Holds w (linEq inv.1 R1csLin.zero inv.2) := h
  have hInv : Holds w inv.2 := Holds.of_keeps (keeps_linEq _ _ _) hEnd
  have hSm : Holds w small.2 := Holds.of_keeps (keeps_andBit _ _ _) hInv
  have hIo : Holds w initOn.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hSm
  have hV6 : Holds w v6 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hIo
  have hV5 : Holds w v5 := Holds.of_keeps (keeps_notLtR _ _ _) hV6
  have hV4 : Holds w v4 := Holds.of_keeps (keeps_notLtR _ _ _) hV5
  have hV3 : Holds w v3 := Holds.of_keeps (keeps_notLtR _ _ _) hV4
  have hV2 : Holds w v2 := Holds.of_keeps (keeps_notLtR _ _ _) hV3
  have hV1 : Holds w v1 := Holds.of_keeps (keeps_notLtR _ _ _) hV2
  have hSe : Holds w sealed := Holds.of_keeps (keeps_notLtR _ _ _) hV1
  have hSa : Holds w salts.2 := Holds.of_keeps (keeps_sealFromR _ _ _ _) hSe
  have hM1 : Holds w m1.2 := Holds.of_keeps (keeps_portR.keeps_allocBases_ 8 _) hSa
  have hM0 : Holds w m0.2 := Holds.of_keeps (keeps_unpackBits 8 _) hM1
  have hAv : Holds w avail.2 := Holds.of_keeps (keeps_unpackBits 8 _) hM0
  have hFi : Holds w fields.2 := Holds.of_keeps (keeps_unpacksR 1 3 _) hAv
  have hBu : Holds w bus.2 := Holds.of_keeps (keeps_unpacksR 3 6 _) hFi
  -- the openings
  have uB : UnpackOk w 1 bus.1 := unpackBits_sound hBu
  have uM0 : UnpackOk w 8 m0.1 := unpackBits_sound hM0
  have uM1 : UnpackOk w 8 m1.1 := unpackBits_sound hM1
  obtain ⟨hFl, hFu⟩ := unpacksR_sound 3 6 bus.2 hFi
  obtain ⟨hAl, hAu⟩ := unpacksR_sound 1 3 fields.2 hAv
  obtain ⟨f0, f1, f2, f3, f4, f5, hF⟩ := list_six hFl
  obtain ⟨c0, c1, c2, hA⟩ := list_three hAl
  have uF : ∀ f ∈ [f0, f1, f2, f3, f4, f5], UnpackOk w 3 f := by rw [← hF]; exact hFu
  have uA : ∀ c ∈ [c0, c1, c2], UnpackOk w 1 c := by rw [← hA]; exact hAu
  have u0 := uF f0 (by simp); have u1 := uF f1 (by simp); have u2 := uF f2 (by simp)
  have u3 := uF f3 (by simp); have u4 := uF f4 (by simp); have u5 := uF f5 (by simp)
  have ua0 := uA c0 (by simp); have ua1 := uA c1 (by simp); have ua2 := uA c2 (by simp)
  obtain ⟨y0, y1, rest, hM1l, hRest⟩ := list_eight uM1.1
  have hy0 : IsBit w y0 := uM1.2.1 y0 (by rw [hM1l]; simp)
  have hy1 : IsBit w y1 := uM1.2.1 y1 (by rw [hM1l]; simp)
  have hp : (plantR b).1 = p := rfl
  rw [hp]
  have pBus : p.bus = bus.1.2 := rfl
  have pMin : p.min = f0.2 := by show (fields.1.getD 0 _).2 = _; rw [hF]; rfl
  have pCap : p.cap = f1.2 := by show (fields.1.getD 1 _).2 = _; rw [hF]; rfl
  have pUp : p.up = f2.2 := by show (fields.1.getD 2 _).2 = _; rw [hF]; rfl
  have pDown : p.down = f3.2 := by show (fields.1.getD 3 _).2 = _; rw [hF]; rfl
  have pInit : p.initial = f4.2 := by show (fields.1.getD 4 _).2 = _; rw [hF]; rfl
  have pWidth : p.width = f5.2 := by show (fields.1.getD 5 _).2 = _; rw [hF]; rfl
  have pInitB : p.initBits = f4.1 := by show (fields.1.getD 4 _).1 = _; rw [hF]; rfl
  have pAvail : p.avail = [c0.2, c1.2, c2.2] := by show avail.1.map (·.2) = _; rw [hA]; rfl
  have pM0 : p.m0 = m0.1 := rfl
  have pM1 : p.m1 = m1.1 := rfl
  -- values
  have e3 : ∀ f : List R1csLin × R1csLin, UnpackOk w 3 f →
      evalR1csLin f.2 w = Fp61.ofNat (bitsNat w f.1) ∧ bitsNat w f.1 < 8 ∧
      (evalR1csLin f.2 w).val = bitsNat w f.1 := fun f hf =>
    ⟨hf.2.2.2, hf.2.2.1, unpack_val_lt hf (by decide)⟩
  have e1 : ∀ f : List R1csLin × R1csLin, UnpackOk w 1 f →
      evalR1csLin f.2 w = Fp61.ofNat (bitsNat w f.1) ∧ bitsNat w f.1 < 2 ∧
      (evalR1csLin f.2 w).val = bitsNat w f.1 ∧ IsBit w f.2 := fun f hf =>
    ⟨hf.2.2.2, hf.2.2.1, unpack_val_lt hf (by decide), isBit_of_lt2 hf.2.2.2 hf.2.2.1⟩
  have e8 : ∀ f : List R1csLin × R1csLin, UnpackOk w 8 f →
      evalR1csLin f.2 w = Fp61.ofNat (bitsNat w f.1) ∧ bitsNat w f.1 < 256 ∧
      (evalR1csLin f.2 w).val = bitsNat w f.1 := fun f hf =>
    ⟨hf.2.2.2, hf.2.2.1, unpack_val_lt hf (by decide)⟩
  obtain ⟨eB, lB, vB, iB⟩ := e1 _ uB
  obtain ⟨eA0, lA0, vA0, iA0⟩ := e1 _ ua0
  obtain ⟨eA1, lA1, vA1, iA1⟩ := e1 _ ua1
  obtain ⟨eA2, lA2, vA2, iA2⟩ := e1 _ ua2
  obtain ⟨eF0, lF0, vF0⟩ := e3 _ u0
  obtain ⟨eF1, lF1, vF1⟩ := e3 _ u1
  obtain ⟨eF2, lF2, vF2⟩ := e3 _ u2
  obtain ⟨eF3, lF3, vF3⟩ := e3 _ u3
  obtain ⟨eF4, lF4, vF4⟩ := e3 _ u4
  obtain ⟨eF5, lF5, vF5⟩ := e3 _ u5
  obtain ⟨eM0, lM0, vM0⟩ := e8 _ uM0
  obtain ⟨eM1, lM1, vM1⟩ := e8 _ uM1
  let v : PlantVals :=
    { bus := bitsNat w bus.1.1, mn := bitsNat w f0.1, cap := bitsNat w f1.1, up := bitsNat w f2.1,
      down := bitsNat w f3.1, init := bitsNat w f4.1, width := bitsNat w f5.1,
      a0 := bitsNat w c0.1, a1 := bitsNat w c1.1, a2 := bitsNat w c2.1,
      m0 := bitsNat w m0.1.1, m1 := bitsNat w m1.1.1,
      salts := salts.1.map fun x => (evalR1csLin x w).val }
  have hm1b := bitsNat_cons2 (w := w) (rest := rest) hy0 hy1
  rw [← hM1l] at hm1b
  -- the seal
  have hLoE : evalR1csLin p.packedLo w = Fp61.ofNat v.lo := by
    rw [packedLo_eval (rfl : (evalR1csLin p.bus w).val = _) (rfl : (evalR1csLin p.min w).val = _)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    have g0 : (p.avail.getD 0 R1csLin.zero) = c0.2 := by rw [pAvail]; rfl
    have g1 : (p.avail.getD 1 R1csLin.zero) = c1.2 := by rw [pAvail]; rfl
    have g2 : (p.avail.getD 2 R1csLin.zero) = c2.2 := by rw [pAvail]; rfl
    have gy0 : (p.m1.1.getD 0 R1csLin.zero) = y0 := by rw [pM1, hM1l]; rfl
    have gy1 : (p.m1.1.getD 1 R1csLin.zero) = y1 := by rw [pM1, hM1l]; rfl
    rw [g0, g1, g2, gy0, gy1, pBus, pMin, pCap, pUp, pDown, pInit, pWidth, pM0, vB, vF0, vF1, vF2,
      vF3, vF4, vF5, vA0, vA1, vA2, vM0, ← hm1b.1, ← hm1b.2.1]
    rfl
  have hLoLt : v.lo < p61 := by
    have := lo_lt (bus := v.bus) (mn := v.mn) (cap := v.cap) (up := v.up) (down := v.down)
      (init := v.init) (width := v.width) (a0 := v.a0) (a1 := v.a1) (a2 := v.a2) (m0 := v.m0)
      (x0 := v.m1 % 2) (x1 := v.m1 / 2 % 2) (by simp only [v]; omega) lF0 lF1 lF2 lF3 lF4 lF5
      (by simp only [v]; omega) (by simp only [v]; omega) (by simp only [v]; omega) lM0
      (by omega) (by omega)
    have h32 : (2 : Nat) ^ 32 < p61 := pow_le_p61 (by decide)
    exact Nat.lt_trans this h32
  have hHiE : evalR1csLin p.packedHi w = Fp61.ofNat v.hi := by
    rw [packedHi_eval, pM1, hM1l]
    show Fp61.ofNat (bitsNat w rest) = Fp61.ofNat (bitsNat w m1.1.1 / 4)
    rw [hm1b.2.2]
  have hHiLt : v.hi < p61 := by
    have : v.hi < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lM1
    rw [p61_val]; omega
  have hSeal : ∀ l < 6, (w (6 + l)).val = Guardrail.at_ Guardrail.natOps
      (sealWordsNat (localHeaderNat epoch slot plantTag) ([(v.lo, v.hi)] ++ saltPairsNat v.salts)) l := by
    intro l hl
    have hLen : ([(p.packedLo, p.packedHi)] ++ saltPairs salts.1).length = 5 := by
      rw [List.length_append, saltPairs_length, allocBases_length]; rfl
    have hS := sealFromR_words (w := w) (paramWires 18 16) (localHeaderNat epoch slot plantTag)
      ([(p.packedLo, p.packedHi)] ++ saltPairs salts.1) (paramWires 6 6) salts.2
      (by rw [hLen]; exact hSt) hSe l hl
    rw [paramWires_at hl, evalR1csLin_wire] at hS
    rw [hS, List.map_append, saltPairs_map (fun x => (evalR1csLin x w).val)]
    simp only [List.map_cons, List.map_nil, hLoE, hHiE, ofNat_val_of_lt hLoLt, ofNat_val_of_lt hHiLt]
    rfl
  -- validity
  have hFour : evalR1csLin four w = Fp61.ofNat 4 := evalR1csLin_constNat 4 w
  have hCapE : evalR1csLin p.cap w = Fp61.ofNat v.cap := by rw [pCap]; exact eF1
  have hUpE : evalR1csLin p.up w = Fp61.ofNat v.up := by rw [pUp]; exact eF2
  have hDownE : evalR1csLin p.down w = Fp61.ofNat v.down := by rw [pDown]; exact eF3
  have hMinE : evalR1csLin p.min w = Fp61.ofNat v.mn := by rw [pMin]; exact eF0
  have hInitE : evalR1csLin p.initial w = Fp61.ofNat v.init := by rw [pInit]; exact eF4
  have hWidthE : evalR1csLin p.width w = Fp61.ofNat v.width := by rw [pWidth]; exact eF5
  have l16 : ∀ x : Nat, x < 8 → x < 16 := fun _ h => by omega
  have kCap : v.cap ≤ 4 := notLtR_sound hFour hCapE (by decide) (l16 _ lF1) hV1
  have kUp : v.up ≤ 4 := notLtR_sound hFour hUpE (by decide) (l16 _ lF2) hV2
  have kDown : v.down ≤ 4 := notLtR_sound hFour hDownE (by decide) (l16 _ lF3) hV3
  have kMin : v.mn ≤ v.cap := notLtR_sound hCapE hMinE (l16 _ lF1) (l16 _ lF0) hV4
  have kInit : v.init ≤ v.cap := notLtR_sound hCapE hInitE (l16 _ lF1) (l16 _ lF4) hV5
  have kWidth : v.width ≤ v.cap := notLtR_sound hCapE hWidthE (l16 _ lF1) (l16 _ lF5) hV6
  have sIo := ltBounded_sound hIo (by decide) (evalR1csLin_zero w) hInitE (by decide) (l16 _ lF4)
  have sSm := ltBounded_sound hSm (by decide) hInitE hMinE (l16 _ lF4) (l16 _ lF0)
  have sInv := andBit_sound hInv sIo.1 sSm.1
  have hz := linEq_sound (w := w) hEnd
  rw [evalR1csLin_zero] at hz
  have kSmall : ¬ (0 < v.init ∧ v.init < v.mn) := fun ⟨ha, hb⟩ => by
    have h1 := sInv.2.mpr ⟨sIo.2.mpr ha, sSm.2.mpr hb⟩
    rw [hz] at h1
    exact absurd h1 (by decide)
  have hSaltsLen : v.salts.length = 8 := by
    show (salts.1.map _).length = 8
    rw [List.length_map]; exact allocBases_length 8 _
  refine ⟨v, ⟨by simp only [v]; omega, lF0, lF1, lF2, lF3, lF4, lF5, by simp only [v]; omega,
    by simp only [v]; omega, by simp only [v]; omega, lM0, lM1, hSaltsLen, hSeal, kCap, kUp, kDown,
    kMin, kInit, kWidth, kSmall⟩, ?_⟩
  refine ⟨⟨iB, vB⟩, ⟨hMinE, hCapE, hUpE, hDownE, lF0, lF1, lF2, lF3⟩, hInitE, hWidthE, ?_, ?_,
    eM0, eM1⟩
  · obtain ⟨x0, x1, x2, hx⟩ := list_three u4.1
    have hb := u4.2.1
    rw [hx] at hb
    refine ⟨x0, x1, x2, by rw [pInitB, hx], hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), ?_⟩
    show bitsNat w [x0, x1, x2] = bitsNat w f4.1
    rw [hx]
  · intro t ht
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · refine ⟨by rw [pAvail]; exact iA0, ?_⟩
      show (evalR1csLin (p.avail.getD 0 R1csLin.zero) w).val = _
      rw [pAvail]; exact vA0
    · refine ⟨by rw [pAvail]; exact iA1, ?_⟩
      show (evalR1csLin (p.avail.getD 1 R1csLin.zero) w).val = _
      rw [pAvail]; exact vA1
    · refine ⟨by rw [pAvail]; exact iA2, ?_⟩
      show (evalR1csLin (p.avail.getD 2 R1csLin.zero) w).val = _
      rw [pAvail]; exact vA2

/-! ## 8. The whole relation -/

/-- The level before period `t`: the initial level, then the plan's. -/
def prevLevel (v : PlantVals) (q : Nat → Nat) (t : Nat) : Nat := if t = 0 then v.init else q (t - 1)

/-- The ramp limits apply in period `t` when the plant is available in `t` and (for `t > 0`)
    in `t - 1`. -/
def bothNat (v : PlantVals) (t : Nat) : Nat := if t = 0 then v.a 0 else v.a t * v.a (t - 1)

/-- Level `cur` after `prev` is a legal step in period `t` (`Plant::step`). -/
def StepOk (v : PlantVals) (t prev cur : Nat) : Prop :=
  inStepNat v.mn v.cap v.up v.down (1 - v.a t) (bothNat v t) prev cur = false

/-- The packed injections of a plan: level `q t` in the 3-bit cell `2 t + bus`. -/
def planInj (v : PlantVals) (q : Nat → Nat) : Nat :=
  0 + injAdd v.bus (q 0) 0 + injAdd v.bus (q 1) 1 + injAdd v.bus (q 2) 2

/-- The cost of a plan. -/
def planCost (v : PlantVals) (q : Nat → Nat) : Nat :=
  0 + costNat v.width v.m0 v.m1 (q 0) + costNat v.width v.m0 v.m1 (q 1) +
    costNat v.width v.m0 v.m1 (q 2)

/-- The private opening of one provider's local certificate. -/
structure LocalOpen where
  plant : PlantVals
  q : Nat → Nat
  dp : Nat → Nat
  salts : List Nat

/-- The sealed port words `(packed injections, cost, lower bound, salt[0..4])`. -/
def LocalOpen.portBody (o : LocalOpen) : List (Nat × Nat) :=
  [(planInj o.plant o.q, 0), (planCost o.plant o.q, 0), (o.dp o.plant.init, 0)] ++
    saltPairsNat o.salts

/-- What a satisfying local tape means: a valid plant sealed to the plant digest (wires
    `11..16`); a plan of legal steps from the initial level; a table `dp` of 23-bit values
    satisfying every Bellman inequality of the price-reduced cost; and the port words (the plan's
    injections and cost, and the lower bound `dp[0][init]`) sealed to the port digest (wires
    `17..22`). -/
def LocalSpec (w : Nat → Fp61) (price : Nat → Nat → Int) (epoch : List Nat) (slot : Nat) : Prop :=
  ∃ o : LocalOpen, PlantOk w epoch slot o.plant ∧
    (∀ t < 3, o.q t < 8 ∧ StepOk o.plant t (prevLevel o.plant o.q t) (o.q t)) ∧
    (∀ j < 15, o.dp j < 2 ^ 23) ∧
    (∀ t < 3, ∀ next ≤ 4, ∀ prior ≤ 4, StepOk o.plant t prior next →
      o.dp (5 * t + prior) ≤
        rhsNat o.plant.width o.plant.m0 o.plant.m1 o.dp t next (busPrice price o.plant.bus t)) ∧
    o.salts.length = 8 ∧
    ∀ l < 6, (w (12 + l)).val =
      Guardrail.at_ Guardrail.natOps (sealWordsNat (localHeaderNat epoch slot portTag) o.portBody) l

theorem keeps_periodsR (p : PlantH) (costs dp : List R1csLin) :
    ∀ (ts : List Nat) (acc : PeriodAcc) (b : TB), Keeps b (periodsR p costs dp ts acc b).2
  | [], _, b => Keeps.refl b
  | _ :: ts, _, b => (keeps_periodR _ _ _ _ _ b).trans (keeps_periodsR p costs dp ts _ _)

theorem injAdd_lt {bus q t : Nat} (hq : q < 8) (ht : t < 3) : injAdd bus q t < 2 ^ 18 := by
  unfold injAdd
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  all_goals (split <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega)

theorem getD_map_snd {α β : Type} (l : List (α × β)) (j : Nat) (d : α × β) (h : j < l.length) :
    (l.map (·.2)).getD j d.2 = (l[j]'h).2 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

/-- **Soundness of the local tape**: every assignment satisfying `localCircuit` whose price
    wires hold `i16` prices satisfies `LocalSpec`. -/
theorem localR_sound (w : Nat → Fp61) (price : Nat → Nat → Int) (hPr : PricesI16 w price)
    {epoch : List Nat} {slot : Nat} (hPlantSt : StateOk w 18 epoch slot plantTag 5)
    (hPortSt : StateOk w 34 epoch slot portTag 7)
    (h : evalR1csTape localCircuit.tape w = true) : LocalSpec w price epoch slot := by
  have hH : Holds w localB := holds_of_finish h
  let pub := allocBases localNumParams TB.empty
  let plant := plantR pub.2
  let p := plant.1
  let salts := allocBases 8 plant.2
  let costs := costsR p salts.2
  let dp := unpacksR 23 15 costs.2
  let dpL := dp.1.map (·.2)
  let acc0 : PeriodAcc := ⟨p.initial, R1csLin.zero, R1csLin.zero⟩
  let r0 := periodR p costs.1 dpL acc0 0 dp.2
  let r1 := periodR p costs.1 dpL r0.1 1 r0.2
  let r2 := periodR p costs.1 dpL r1.1 2 r1.2
  let lower := lookupR p.initBits (dpL.take 5) r2.2
  have hSeal : Holds w (sealFromR (paramWires 34 16)
      (pairsFlat ([(r2.1.inj, R1csLin.zero), (r2.1.cost, R1csLin.zero), (lower.1, R1csLin.zero)] ++
        saltPairs salts.1))
      (paramWires 12 6) lower.2) := hH
  have hLo : Holds w lower.2 := Holds.of_keeps (keeps_sealFromR _ _ _ _) hSeal
  have hR2 : Holds w r2.2 := Holds.of_keeps (keeps_lookupR _ _ _) hLo
  have hR1 : Holds w r1.2 := Holds.of_keeps (keeps_periodR _ _ _ _ _ _) hR2
  have hR0 : Holds w r0.2 := Holds.of_keeps (keeps_periodR _ _ _ _ _ _) hR1
  have hDp : Holds w dp.2 := Holds.of_keeps (keeps_periodR _ _ _ _ _ _) hR0
  have hCo : Holds w costs.2 := Holds.of_keeps (keeps_unpacksR 23 15 _) hDp
  have hSa : Holds w salts.2 := Holds.of_keeps (keeps_costsR _ _) hCo
  have hPl : Holds w plant.2 := Holds.of_keeps (keeps_portR.keeps_allocBases_ 8 _) hSa
  obtain ⟨v, hOk, hF⟩ := plantR_sound hPlantSt hPl
  obtain ⟨hbus, hmn, hcap, hup, hdown, hinit, hwd, ha0, ha1, ha2, hm0, hm1, hsl, hpseal, hcap4,
    hup4, hdown4, hmnc, hinc, hwdc, hsmall⟩ := hOk
  -- costs and the dp table
  obtain ⟨_, hCosts⟩ := costsR_sound hF.width hwd hF.m0 hF.m1 hCo
  obtain ⟨hDl, hDu⟩ := unpacksR_sound 23 15 costs.2 hDp
  let dpv : Nat → Nat := fun j => bitsNat w (dp.1.getD j ([], R1csLin.zero)).1
  have hDv : DpVals w dpL dpv := by
    intro j hj
    have hj' : j < dp.1.length := by rw [hDl]; exact hj
    have hU := hDu (dp.1[j]'hj') (List.getElem_mem hj')
    have hg : dp.1.getD j ([], R1csLin.zero) = dp.1[j]'hj' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    refine ⟨?_, ?_⟩
    · show evalR1csLin ((dp.1.map (·.2)).getD j (([] : List R1csLin), R1csLin.zero).2) w = _
      rw [getD_map_snd _ _ _ hj', hU.2.2.2]
      show _ = Fp61.ofNat (bitsNat w (dp.1.getD j ([], R1csLin.zero)).1)
      rw [hg]
    · show bitsNat w (dp.1.getD j ([], R1csLin.zero)).1 < 2 ^ 23
      rw [hg]; exact hU.2.2.1
  -- the three periods
  have hAvB : ∀ t < 3, IsBit w (p.avail.getD t R1csLin.zero) := fun t ht => (hF.avail t ht).1
  have hAvV : ∀ t < 3, availV w p t = v.a t := fun t ht => (hF.avail t ht).2
  have hBoth : ∀ t < 3, bothV w p t = bothNat v t := by
    intro t ht
    unfold bothV bothNat
    split
    · rename_i h0; subst h0; exact hAvV 0 (by decide)
    · rw [hAvV t ht, hAvV (t - 1) (by omega)]
  have hBusV : (evalR1csLin p.bus w).val = v.bus := hF.bus.2
  have hm0' : v.m0 < 256 := hm0
  have hm1' : v.m1 < 256 := hm1
  have hZ : evalR1csLin R1csLin.zero w = Fp61.ofNat 0 := evalR1csLin_zero w
  obtain ⟨Q0, hQ0, hS0, hP0, hI0, hC0, hB0⟩ := periodR_sound (t := 0) (b := dp.2) (acc := acc0)
    hF.step hcap4 (by decide) hAvB hF.bus.1 hCosts hm0' hm1' hDv hPr hF.initial hinit hZ hZ hR0
  obtain ⟨Q1, hQ1, hS1, hP1, hI1, hC1, hB1⟩ := periodR_sound (t := 1) (b := r0.2) (acc := r0.1)
    hF.step hcap4 (by decide) hAvB hF.bus.1 hCosts hm0' hm1' hDv hPr hP0 hQ0 hI0 hC0 hR1
  obtain ⟨Q2, hQ2, hS2, _, hI2, hC2, hB2⟩ := periodR_sound (t := 2) (b := r1.2) (acc := r1.1)
    hF.step hcap4 (by decide) hAvB hF.bus.1 hCosts hm0' hm1' hDv hPr hP1 hQ1 hI1 hC1 hR2
  rw [hBusV] at hI0 hI1 hI2 hB0 hB1 hB2
  let q : Nat → Nat := fun t => if t = 0 then Q0 else if t = 1 then Q1 else Q2
  -- the lower bound
  obtain ⟨x0, x1, x2, hIb, hx0, hx1, hx2, hxv⟩ := hF.initBits
  have hTab : ∀ j ≤ 4, evalR1csLin ((dpL.take 5).getD j R1csLin.zero) w = Fp61.ofNat (dpv j) := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_take]
    simp only [show j < 5 from by omega, ite_true]
    rw [← List.getD_eq_getElem?_getD]
    exact (hDv j (by omega)).1
  have hLowE : evalR1csLin lower.1 w = Fp61.ofNat (dpv v.init) := by
    have hL : Holds w (lookupR [x0, x1, x2] (dpL.take 5) r2.2).2 := by rw [← hIb]; exact hLo
    have := lookupR_sound hx0 hx1 hx2 hTab (by rw [hxv]; omega) hL
    rw [hxv] at this
    show evalR1csLin (lookupR p.initBits (dpL.take 5) r2.2).1 w = _
    rw [hIb]; exact this
  -- the port seal
  let o : LocalOpen := ⟨v, q, dpv, salts.1.map fun x => (evalR1csLin x w).val⟩
  have hInjLt : planInj v q < p61 := by
    have := injAdd_lt (bus := v.bus) hQ0 (by decide : 0 < 3)
    have := injAdd_lt (bus := v.bus) hQ1 (by decide : 1 < 3)
    have := injAdd_lt (bus := v.bus) hQ2 (by decide : 2 < 3)
    show 0 + injAdd v.bus Q0 0 + injAdd v.bus Q1 1 + injAdd v.bus Q2 2 < p61
    rw [p61_val]
    omega
  have hCostLt : planCost v q < p61 := by
    have := costNat_le v.width v.m0 v.m1 hm0' hm1' Q0
    have := costNat_le v.width v.m0 v.m1 hm0' hm1' Q1
    have := costNat_le v.width v.m0 v.m1 hm0' hm1' Q2
    show 0 + costNat v.width v.m0 v.m1 Q0 + costNat v.width v.m0 v.m1 Q1 +
      costNat v.width v.m0 v.m1 Q2 < p61
    rw [p61_val]
    omega
  have hLowLt : dpv v.init < p61 := by
    have := (hDv v.init (by omega)).2
    rw [p61_val]; omega
  have hPortSeal : ∀ l < 6, (w (12 + l)).val =
      Guardrail.at_ Guardrail.natOps (sealWordsNat (localHeaderNat epoch slot portTag) o.portBody) l := by
    intro l hl
    have hLen : ([(r2.1.inj, R1csLin.zero), (r2.1.cost, R1csLin.zero), (lower.1, R1csLin.zero)] ++
        saltPairs salts.1).length = 7 := by
      rw [List.length_append, saltPairs_length, allocBases_length]; rfl
    have hS := sealFromR_words (w := w) (paramWires 34 16) (localHeaderNat epoch slot portTag)
      ([(r2.1.inj, R1csLin.zero), (r2.1.cost, R1csLin.zero), (lower.1, R1csLin.zero)] ++
        saltPairs salts.1) (paramWires 12 6) lower.2 (by rw [hLen]; exact hPortSt) hSeal l hl
    rw [paramWires_at hl, evalR1csLin_wire] at hS
    have hInjE : evalR1csLin r2.1.inj w = Fp61.ofNat (planInj v q) := by rw [hI2]; rfl
    have hCostE : evalR1csLin r2.1.cost w = Fp61.ofNat (planCost v q) := by rw [hC2]; rfl
    have h0 : (evalR1csLin R1csLin.zero w).val = 0 := by rw [hZ]; rfl
    rw [hS, List.map_append, saltPairs_map (fun x => (evalR1csLin x w).val)]
    simp only [List.map_cons, List.map_nil, hInjE, hCostE, hLowE, h0, ofNat_val_of_lt hInjLt,
      ofNat_val_of_lt hCostLt, ofNat_val_of_lt hLowLt]
    rfl
  -- assemble
  have hSteps : ∀ t < 3, StepOk v t (prevLevel v q t) (q t) := by
    intro t ht
    unfold StepOk
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · rw [← hAvV 0 (by decide), ← hBoth 0 (by decide)]; exact hS0
    · rw [← hAvV 1 (by decide), ← hBoth 1 (by decide)]; exact hS1
    · rw [← hAvV 2 (by decide), ← hBoth 2 (by decide)]; exact hS2
  refine ⟨o, ⟨hbus, hmn, hcap, hup, hdown, hinit, hwd, ha0, ha1, ha2, hm0, hm1, hsl, hpseal, hcap4,
    hup4, hdown4, hmnc, hinc, hwdc, hsmall⟩, ?_, fun j hj => (hDv j hj).2, ?_,
    by show (salts.1.map _).length = 8; rw [List.length_map]; exact allocBases_length 8 _,
    hPortSeal⟩
  · intro t ht
    refine ⟨?_, hSteps t ht⟩
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · exact hQ0
    · exact hQ1
    · exact hQ2
  · intro t ht next hn prior hp hlegal
    unfold StepOk at hlegal
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · rw [← hAvV 0 (by decide), ← hBoth 0 (by decide)] at hlegal; exact hB0 next hn prior hp hlegal
    · rw [← hAvV 1 (by decide), ← hBoth 1 (by decide)] at hlegal; exact hB1 next hn prior hp hlegal
    · rw [← hAvV 2 (by decide), ← hBoth 2 (by decide)] at hlegal; exact hB2 next hn prior hp hlegal

/-- The price-reduced cost of a plan: `Σ_t cost(q t) + SHIFT - q t · price[t][bus]`. -/
def reducedCost (v : PlantVals) (price : Nat → Nat → Int) (r : Nat → Nat) : Nat :=
  (costNat v.width v.m0 v.m1 (r 0) + shiftNat (r 0) (busPrice price v.bus 0)) +
  (costNat v.width v.m0 v.m1 (r 1) + shiftNat (r 1) (busPrice price v.bus 1)) +
  (costNat v.width v.m0 v.m1 (r 2) + shiftNat (r 2) (busPrice price v.bus 2))

/-- **What the certificate certifies**: the sealed lower bound `dp[0][init]` is at most the
    price-reduced cost of every plan of legal steps from the initial level (the declared plan
    among them). -/
theorem localSpec_lower_le {w : Nat → Fp61} {price : Nat → Nat → Int} {o : LocalOpen}
    {epoch : List Nat} {slot : Nat} (hOk : PlantOk w epoch slot o.plant)
    (hBell : ∀ t < 3, ∀ next ≤ 4, ∀ prior ≤ 4, StepOk o.plant t prior next →
      o.dp (5 * t + prior) ≤
        rhsNat o.plant.width o.plant.m0 o.plant.m1 o.dp t next (busPrice price o.plant.bus t))
    (r : Nat → Nat) (hr : ∀ t < 3, StepOk o.plant t (prevLevel o.plant r t) (r t)) :
    o.dp o.plant.init ≤ reducedCost o.plant price r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcap4, _, _, _, hinc, _, _⟩ := hOk
  have hle : ∀ t < 3, r t ≤ 4 := by
    intro t ht
    rcases inStepNat_false_le (hr t ht) with h | h <;> omega
  have e0 := hBell 0 (by decide) (r 0) (hle 0 (by decide)) o.plant.init (by omega) (hr 0 (by decide))
  have e1 := hBell 1 (by decide) (r 1) (hle 1 (by decide)) (r 0) (hle 0 (by decide)) (hr 1 (by decide))
  have e2 := hBell 2 (by decide) (r 2) (hle 2 (by decide)) (r 1) (hle 1 (by decide)) (hr 2 (by decide))
  simp only [rhsNat, show (0 : Nat) + 1 < 3 from by decide, show (1 : Nat) + 1 < 3 from by decide,
    show ¬ ((2 : Nat) + 1 < 3) from by decide, ite_true, ite_false] at e0 e1 e2
  rw [show 5 * 0 + o.plant.init = o.plant.init from by omega,
    show 5 * (0 + 1) + r 0 = 5 * 1 + r 0 from rfl] at e0
  rw [show 5 * (1 + 1) + r 1 = 5 * 2 + r 1 from rfl] at e1
  unfold reducedCost
  omega

/-! ## 9. The instantiated circuit -/

/-- A local statement: the epoch as four `u32` limbs, the slot, the prices, and the six limbs of
    the expected plant and port digests. -/
structure LocalStmt where
  epoch : List Nat
  slot : Nat
  price : Nat → Nat → Int
  plant : List Nat
  port : List Nat

/-- The parameter values the loader fixes (`localCircuit`'s parameter layout). -/
def LocalStmt.params (s : LocalStmt) : List Fp61 :=
  (List.range 6).map (fun k => fpOfInt (s.price (k / 2) (k % 2))) ++ s.plant.map Fp61.ofNat ++
    s.port.map Fp61.ofNat ++
    (headerStateNat (localHeaderNat s.epoch s.slot plantTag) 5).map Fp61.ofNat ++
    (headerStateNat (localHeaderNat s.epoch s.slot portTag) 7).map Fp61.ofNat

/-- Statements the loader accepts: `u32` epoch limbs and slot, `i16` prices, six canonical limbs
    per digest. -/
def LocalStmt.WF (s : LocalStmt) : Prop :=
  s.epoch.length = 4 ∧ (∀ x ∈ s.epoch, x < 2 ^ 32) ∧ s.slot < 2 ^ 32 ∧
  (∀ t < 3, ∀ bus < 2, -2 ^ 15 ≤ s.price t bus ∧ s.price t bus < 2 ^ 15) ∧
  s.plant.length = 6 ∧ (∀ x ∈ s.plant, x < p61) ∧ s.port.length = 6 ∧ (∀ x ∈ s.port, x < p61)

theorem LocalStmt.params_length (s : LocalStmt) (hs : s.WF) : s.params.length = 50 := by
  obtain ⟨_, _, _, _, hP, _, hQ, _⟩ := hs
  simp only [LocalStmt.params, List.length_append, List.length_map, List.length_range, hP, hQ,
    headerStateNat_length]

/-- The parameter environment at the five blocks of `LocalStmt.params`. -/
theorem LocalStmt.env (s : LocalStmt) (hs : s.WF) (w : Nat → Fp61) :
    (∀ k < 6, paramEnv s.params w k = fpOfInt (s.price (k / 2) (k % 2))) ∧
    (∀ l < 6, paramEnv s.params w (6 + l) = Fp61.ofNat (s.plant.getD l 0)) ∧
    (∀ l < 6, paramEnv s.params w (12 + l) = Fp61.ofNat (s.port.getD l 0)) ∧
    (∀ j < 16, paramEnv s.params w (18 + j) =
      Fp61.ofNat ((headerStateNat (localHeaderNat s.epoch s.slot plantTag) 5).getD j 0)) ∧
    (∀ j < 16, paramEnv s.params w (34 + j) =
      Fp61.ofNat ((headerStateNat (localHeaderNat s.epoch s.slot portTag) 7).getD j 0)) := by
  have hL := s.params_length hs
  obtain ⟨_, _, _, _, hP, _, hQ, _⟩ := hs
  have lA : ((List.range 6).map (fun k => fpOfInt (s.price (k / 2) (k % 2)))).length = 6 := by simp
  have lB : (s.plant.map Fp61.ofNat).length = 6 := by simp [hP]
  have lC : (s.port.map Fp61.ofNat).length = 6 := by simp [hQ]
  have lD : ((headerStateNat (localHeaderNat s.epoch s.slot plantTag) 5).map Fp61.ofNat).length = 16 := by
    simp [headerStateNat_length]
  have lE : ((headerStateNat (localHeaderNat s.epoch s.slot portTag) 7).map Fp61.ofNat).length = 16 := by
    simp [headerStateNat_length]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [paramEnv_lt (by omega), LocalStmt.params, getD_append_left' (by simp; omega),
      getD_append_left' (by simp; omega), getD_append_left' (by simp; omega),
      getD_append_left' (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
  · intro l hl
    rw [paramEnv_lt (by omega), LocalStmt.params, getD_append_left' (by simp; omega),
      getD_append_left' (by simp; omega), getD_append_left' (by simp; omega),
      getD_append_right' (by simp), lA, show 6 + l - 6 = l by omega, getD_map_ofNat (by omega)]
  · intro l hl
    rw [paramEnv_lt (by omega), LocalStmt.params, getD_append_left' (by simp [hP]; omega),
      getD_append_left' (by simp [hP]; omega), getD_append_right' (by simp [hP]),
      List.length_append, lA, lB, show 12 + l - (6 + 6) = l by omega, getD_map_ofNat (by omega)]
  · intro j hj
    rw [paramEnv_lt (by omega), LocalStmt.params, getD_append_left' (by simp [hP, hQ, headerStateNat_length]; omega),
      getD_append_right' (by simp [hP, hQ, headerStateNat_length]), List.length_append, List.length_append, lA, lB, lC,
      show 18 + j - (6 + 6 + 6) = j by omega, getD_map_ofNat (by have := headerStateNat_length (localHeaderNat s.epoch s.slot plantTag) 5; have := headerStateNat_length (localHeaderNat s.epoch s.slot portTag) 7; omega)]
  · intro j hj
    rw [paramEnv_lt (by omega), LocalStmt.params, getD_append_right' (by simp [hP, hQ, headerStateNat_length]),
      List.length_append, List.length_append, List.length_append, lA, lB, lC, lD,
      show 34 + j - (6 + 6 + 6 + 16) = j by omega, getD_map_ofNat (by have := headerStateNat_length (localHeaderNat s.epoch s.slot plantTag) 5; have := headerStateNat_length (localHeaderNat s.epoch s.slot portTag) 7; omega)]

theorem localHeader_lt (s : LocalStmt) (hs : s.WF) (tag : Nat) (ht : tag < p61) :
    ∀ x ∈ pairsFlat (localHeaderNat s.epoch s.slot tag), x < p61 := by
  obtain ⟨hE, hEl, hS, _⟩ := hs
  have h32 : (2 : Nat) ^ 32 < p61 := pow_le_p61 (by decide)
  have hg : ∀ i, s.epoch.getD i 0 < p61 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : s.epoch[i]? with
    | none => simp only [Option.getD_none]; rw [p61_val]; omega
    | some x => exact Nat.lt_trans (hEl x (List.mem_of_getElem? h)) h32
  intro x hx
  simp only [localHeaderNat, pairsFlat, List.mem_cons, List.not_mem_nil, or_false] at hx
  have h0 : (0 : Nat) < p61 := by rw [p61_val]; omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht
  · exact h0
  · exact hg 0
  · exact hg 1
  · exact hg 2
  · exact hg 3
  · exact Nat.lt_trans hS h32
  · exact h0

/-- **Soundness of the instantiated local circuit.** For a well-formed statement, every
    assignment satisfying `localCircuit` with its parameters fixed to `s.params` satisfies
    `LocalSpec` for the statement's prices, epoch and slot, and the digest wires that spec seals
    to are the statement's digests. -/
theorem localInst_sound (s : LocalStmt) (hs : s.WF) (w : Nat → Fp61)
    (h : evalR1csTape (instTape s.params localCircuit.tape) w = true) :
    LocalSpec (paramEnv s.params w) s.price s.epoch s.slot ∧
    (∀ l < 6, (paramEnv s.params w (6 + l)).val = s.plant.getD l 0) ∧
    (∀ l < 6, (paramEnv s.params w (12 + l)).val = s.port.getD l 0) := by
  rw [evalR1csTape_instTape] at h
  obtain ⟨eP, ePl, ePo, eS1, eS2⟩ := s.env hs w
  have hs' := hs
  obtain ⟨_, _, _, hPr, hPL, hPLt, hQL, hQLt⟩ := hs'
  have hGd : ∀ (l : List Nat), (∀ x ∈ l, x < p61) → ∀ i, l.getD i 0 < p61 := by
    intro l hl i
    rw [List.getD_eq_getElem?_getD]
    cases hh : l[i]? with
    | none => simp only [Option.getD_none]; rw [p61_val]; omega
    | some x => exact hl x (List.mem_of_getElem? hh)
  have hPrices : PricesI16 (paramEnv s.params w) s.price := by
    intro t ht bus hb
    refine ⟨(hPr t ht bus hb).1, (hPr t ht bus hb).2, ?_⟩
    rw [eP (2 * t + bus) (by omega), show (2 * t + bus) / 2 = t by omega,
      show (2 * t + bus) % 2 = bus by omega]
  have hTag1 : plantTag < p61 := by unfold plantTag; rw [p61_val]; omega
  have hTag2 : portTag < p61 := by unfold portTag; rw [p61_val]; omega
  have hSt1 : StateOk (paramEnv s.params w) 18 s.epoch s.slot plantTag 5 :=
    stateOk_of_params (headerStateNat_length _ _)
      (headerStateNat_lt _ _ (localHeader_lt s hs plantTag hTag1)) eS1
  have hSt2 : StateOk (paramEnv s.params w) 34 s.epoch s.slot portTag 7 :=
    stateOk_of_params (headerStateNat_length _ _)
      (headerStateNat_lt _ _ (localHeader_lt s hs portTag hTag2)) eS2
  refine ⟨localR_sound _ s.price hPrices hSt1 hSt2 h, ?_, ?_⟩
  · intro l hl; rw [ePl l hl]; exact ofNat_val_of_lt (hGd _ hPLt l)
  · intro l hl; rw [ePo l hl]; exact ofNat_val_of_lt (hGd _ hQLt l)

end Dsig.DarkCoord.Dispatch

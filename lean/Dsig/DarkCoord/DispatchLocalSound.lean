import Dsig.DarkCoord.DispatchLocal

/-! # `Dsig.DarkCoord.DispatchLocalSound` — what a satisfying local tape means (in progress)

Soundness of the pieces of `localCircuit` (`Dsig.DarkCoord.DispatchLocal`), each from the gadget
lemmas of `R1csGadgets`. Proved: the step-legality indicator (`inStepR_sound`, against
`inStepNat`, which is `Plant::step` negated), three-bit equality and the cost lookup
(`bitEq3R_sound`, `lookupR_sound`), the cost table (`costsR_sound`), the shifted prices of `i16`
public prices (`evalR1csLin_shiftedPrice`), the Bellman inequalities of a period
(`bellPriorR_sound`, `bellNextR_sound`: for every legal `prior → next`,
`dp[t][prior] ≤ costs[next] + SHIFT - next · price + dp[t+1][next]`), and one period
(`periodR_sound`: the plan level is a legal step, the running injections and cost advance by its
injection and cost, and the period's Bellman inequalities hold).

**Open** (the move M5 is not finished until these exist): the plant opening (`plantR_sound`: the
packed plant limbs `PlantVals.lo` / `hi`, the plant seal and `PlantOk`), the fold over the three
periods, and the top-level `localR_sound : evalR1csTape localCircuit.tape w = true → PricesI16 w
price → LocalSpec w price`. The definitions `PlantVals`, `PlantOk`, `PlantFacts` below are the
statement they are to prove; a first attempt at the packed-limb evaluation over the
`zipIdx`-built `PlantH.packedLo` made the kernel time out, so the next step is to write
`packedLo` as an explicit thirteen-term list and evaluate it term by term.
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
    w (5 + 2 * t + bus) = fpOfInt (price t bus)

/-- `SHIFT - next · p`, non-negative for `next ≤ 4` and an `i16` price. -/
def shiftNat (next : Nat) (z : Int) : Nat := ((costShift : Int) - next * z).toNat

theorem shiftNat_le {next : Nat} {z : Int} (hn : next ≤ 4) (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) :
    shiftNat next z ≤ 2 ^ 18 := by
  unfold shiftNat costShift
  obtain rfl | rfl | rfl | rfl | rfl : next = 0 ∨ next = 1 ∨ next = 2 ∨ next = 3 ∨ next = 4 := by
    omega
  all_goals omega

theorem evalR1csLin_shiftedPrice {w : Nat → Fp61} {t bus next : Nat} {z : Int} (hn : next ≤ 4)
    (h1 : -2 ^ 15 ≤ z) (h2 : z < 2 ^ 15) (hw : w (5 + 2 * t + bus) = fpOfInt z) :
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

/-- The low `u32` limb of the packed plant word `Plant::pack`. -/
def PlantVals.lo (v : PlantVals) : Nat :=
  v.bus + v.mn * 2 ^ 1 + v.cap * 2 ^ 4 + v.up * 2 ^ 7 + v.down * 2 ^ 10 + v.init * 2 ^ 13 +
    v.width * 2 ^ 16 + v.a0 * 2 ^ 19 + v.a1 * 2 ^ 20 + v.a2 * 2 ^ 21 + v.m0 * 2 ^ 22 +
    v.m1 % 4 * 2 ^ 30

/-- The high limb: the top six bits of `m1`. -/
def PlantVals.hi (v : PlantVals) : Nat := v.m1 / 4

/-- Header limb pairs `(tag, epoch[0], epoch[1], slot)` from the public wires. -/
def localHeaderNat (w : Nat → Fp61) (tag : Nat) : List (Nat × Nat) :=
  [(tag, 0), ((w 0).val, (w 1).val), ((w 2).val, (w 3).val), ((w 4).val, 0)]

/-- The plant is in range, seals to the public plant digest, and is valid (`Plant::valid`). -/
def PlantOk (w : Nat → Fp61) (v : PlantVals) : Prop :=
  v.bus ≤ 1 ∧ v.mn < 8 ∧ v.cap < 8 ∧ v.up < 8 ∧ v.down < 8 ∧ v.init < 8 ∧ v.width < 8 ∧
  v.a0 ≤ 1 ∧ v.a1 ≤ 1 ∧ v.a2 ≤ 1 ∧ v.m0 < 256 ∧ v.m1 < 256 ∧ v.salts.length = 8 ∧
  (∀ l < 6, (w (11 + l)).val = Guardrail.at_ Guardrail.natOps
    (sealWordsNat (localHeaderNat w plantTag) ([(v.lo, v.hi)] ++ saltPairsNat v.salts)) l) ∧
  v.cap ≤ 4 ∧ v.up ≤ 4 ∧ v.down ≤ 4 ∧ v.mn ≤ v.cap ∧ v.init ≤ v.cap ∧ v.width ≤ v.cap ∧
  ¬ (0 < v.init ∧ v.init < v.mn)

theorem localHeader_eval (w : Nat → Fp61) (tag : Nat) (ht : tag < p61) :
    (plantR.portHeaderR' tag).map (fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val)) =
      localHeaderNat w tag := by
  have h0 : (Fp61.ofNat 0).val = 0 := rfl
  simp only [plantR.portHeaderR', localHeaderNat, List.map, evalR1csLin_constNat, evalR1csLin_zero,
    evalR1csLin_wire, h0, ofNat_val_of_lt ht]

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
    ((keeps_portR.keeps_allocBases_ 8 _).trans ((keeps_sealWordsR _ _ _ _).trans
    ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans
    ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans ((keeps_notLtR _ _ _).trans
    ((keeps_ltBounded _ _ _ _).trans ((keeps_ltBounded _ _ _ _).trans ((keeps_andBit _ _ _).trans
    (keeps_linEq _ _ _))))))))))))))))

end Dsig.DarkCoord.Dispatch

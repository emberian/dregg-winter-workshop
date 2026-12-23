import PanZk.Zkvm.TransparentLinksSpec
import PanZk.Zkvm.TransparentSheetpan
import Dsig.Piop.PointerLinkOneTrue

/-! # The pointer link's transparent verifier refines the verifier model

`TransparentLinks.verify` is the transparent verifier program of `PointerLinkCo::verify_in`;
`Dsig.Piop.PointerLink.One` is a model of the same verifier at the consumers' shape (one indexed
part, one host, separate batches, bound), whose soundness `pointer_link_sound` counts. This file
proves that the program, at that shape (`OneShape`), accepts only when the model accepts.

* `shapeOf L`: the model's shape of the link; `shapeOf_valid`: it is `One.Shape.Valid` when
  `Link.ok` holds.
* `chalOf S L cur`, `proverOf S L cur`: the model's challenges and prover messages read from the
  streams at the offsets the program reads them, from a duplex position `cur` after an absorb.
* `rrVal_eq_nodeNext`, `scRun_rnd`: the program's round (Lagrange weights per node) is the model's
  `nodeNext` over `GF(2^320)` with the nodes `TransparentVm.node`.
* `entry_eq`, `colW_eq`, `rowT_eq`, `summ_eq`, `gather_eq`, `ptr_eq`: the values the program
  computes (`TransparentLinksSpec.VChecks`) are the model's formulas (`mSent`, `wT`, `rowT`, `summ`,
  `wH`, `wP`).
* **`verify_refines`**: if the program `verify L` built from `cur` accepts the streams `S`, then
  `One.V.Accepts (shapeOf L) (proverOf S L cur) node (chalOf S L cur)` and the exports stream holds
  the three claims `verify_in` returns (`claimsOf`: each lifted point, then the value sent).

The program side is `TransparentLinksSpec.verify_accepts_iff`; the emitted shapes satisfy the
hypotheses (`TransparentLinksSoundShapes`). -/

namespace PanZk.Zkvm.TransparentLinksSound

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling
open PanZk.Zkvm.TransparentLinks PanZk.Zkvm.TransparentLinksSpec
open Dsig.BinField Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink

set_option autoImplicit false

/-! ## The round of the program is the model's round -/

theorem sub_eq_add' (a b : BinExt320) : CommRingOps.sub a b = a + b := by
  show a - b = a + b; grind

theorem foldl_filter_mul (f : Nat → BinExt320) (i : Nat) (y : BinExt320) : ∀ n,
    ((List.range n).filter (· != i)).foldl (fun acc j => acc * f j) y = y * prodSkip f i n
  | 0 => by show y = y * 1; grind
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.foldl_append, foldl_filter_mul f i y n]
    show _ = y * (prodSkip f i n * (if n = i then 1 else f n))
    by_cases h : n = i
    · subst h; simp; grind
    · have : (n != i) = true := by simpa using h
      simp only [List.filter_cons, this, ↓reduceIte, List.filter_nil, List.foldl_cons, List.foldl_nil, h]
      grind

theorem foldl_sum_map (g : Nat → BinExt320 × BinExt320) : ∀ n,
    ((List.range n).map g).foldl (fun acc p => acc + p.1 * p.2) 0 = sumTo (fun i => (g i).1 * (g i).2) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_sum_map g n]
    rfl

/-- **The program's round is the model's**: `rrVal` (Lagrange weights per node) is `nodeNext`
(`interpolate_at` of the decoded values) over `GF(2^320)` with the nodes `node i`. -/
theorem rrVal_eq_nodeNext (d : Nat) (c : BinExt320) (ms : List BinExt320) (hm : ms.length = d) (r : BinExt320) :
    rrVal d c ms r = nodeNext (TransparentVm.node (F := bin320)) c ms r := by
  unfold rrVal nodeNext interpAt
  rw [foldl_sum_map, hm]
  refine sumTo_congr _ fun i hi => ?_
  have hW : (cachedWeights bin320 d).getD i 0 = LawfulField.inv (prodSkip (fun j => node (F := bin320) i + node (F := bin320) j) i (d + 1)) := by
    rw [cachedWeights_eq, lagrangeWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    rw [foldl_filter_mul, Lean.Grind.Semiring.one_mul]
    rfl
  have hN : rrNum d (rrYs c ms) r i = (rrYs c ms).getD i 0 * prodSkip (fun j => node (F := bin320) j + 1 * r) i (d + 1) :=
    foldl_filter_mul _ i _ (d + 1)
  have hY : (rrYs c ms).getD i 0 = decodeRound c ms i := by
    unfold rrYs decodeRound
    rcases i with _ | _ | i
    · simp; rfl
    · simp [sub_eq_add']; rfl
    · simp [List.getD_eq_getElem?_getD]; rfl
  have hP1 : prodSkip (fun j => node (F := bin320) j + 1 * r) i (d + 1) = prodSkip (fun j => CommRingOps.sub r (node (F := bin320) j)) i (d + 1) := by
    congr 1; funext j; rw [sub_eq_add']; grind
  have hP2 : prodSkip (fun j => node (F := bin320) i + node (F := bin320) j) i (d + 1) = prodSkip (fun j => CommRingOps.sub (node (F := bin320) i) (node (F := bin320) j)) i (d + 1) := by
    congr 1
  dsimp only
  rw [hW, hN, hY, hP1, hP2]
  generalize LawfulField.inv (prodSkip (fun j => CommRingOps.sub (node (F := bin320) i) (node (F := bin320) j)) i (d + 1)) = A
  generalize decodeRound c ms i = B
  generalize prodSkip (fun j => CommRingOps.sub r (node (F := bin320) j)) i (d + 1) = C
  show A * (B * C) = B * (C * A)
  grind

/-- **The node-value sum-check on the stream's messages** ends at the claim the program reduces to. -/
theorem scRun_rnd (S : Streams) (a b d : Nat) (hd : 0 < d) (x : BinExt320) : ∀ n,
    scRunNodes (TransparentVm.node (F := bin320)) (fun pref => rndMsg (F := bin320) S a d pref.length) (fun _ => d) [] x
      ((List.range n).map (roundCh (F := bin320) S b)) = some (rndClaim (F := bin320) S a b d x n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, scRunNodes_snoc, scRun_rnd S a b d hd x n]
    have hl : ([] ++ (List.range n).map (roundCh (F := bin320) S b)).length = n := by simp
    have hm : (rndMsg (F := bin320) S a d n).length = d := by simp [rndMsg]
    simp only [nodeStep, hl, hm, hd, and_self, ↓reduceIte]
    rw [rndClaim, rrVal_eq_nodeNext d _ _ hm]

/-! ## Values: the program's forms are the model's -/

section Values

open CommRingOps

theorem shiftRight_succ' (a j : Nat) : a >>> j / 2 = a >>> (j + 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem prodL_facs_eqTab : ∀ (xs : List BinExt320) (a j : Nat), prodL (facs a xs j) = eqTab xs (a >>> j)
  | [], _, _ => rfl
  | x :: xs, a, j => by
    show (if a.testBit j then x else 1 + x) * prodL (facs a xs (j + 1)) =
      CommRingOps.mul (if a >>> j % 2 = 1 then x else CommRingOps.sub one x) (eqTab xs (a >>> j / 2))
    rw [prodL_facs_eqTab xs a (j + 1), shiftRight_succ', Nat.testBit_eq_decide_div_mod_eq,
      ← Nat.shiftRight_eq_div_pow]
    by_cases h : a >>> j % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, sub_eq_add']
      show (1 + x) * _ = (1 + x) * _
      rfl

theorem mle_ind_facs (xs : List BinExt320) (a : Nat) (ha : a < 2 ^ xs.length) :
    mle (PointerLink.ind a) xs = prodL (facs a xs 0) := by
  rw [mle_ind_eqTab xs a ha, prodL_facs_eqTab, Nat.shiftRight_zero]

theorem eqBit_char2 (a b : BinExt320) : eqBit a b = 1 + a + b := by
  show a * b + (1 - a) * (1 - b) = 1 + a + b
  grind

/-- `eq` of two points is the product of the factors `1 + a_i + b_i`. -/
theorem eqPoints_zip : ∀ (a b : List BinExt320), eqPoints a b = prodL (List.zipWith (fun x y => 1 + x + y) a b)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show eqBit x y * eqPoints xs ys = (1 + x + y) * prodL _
    rw [eqBit_char2, eqPoints_zip xs ys]

theorem eqPoints_append : ∀ (a b x : List BinExt320),
    eqPoints (a ++ b) x = eqPoints a (x.take a.length) * eqPoints b (x.drop a.length)
  | [], b, x => by show eqPoints b x = 1 * eqPoints b x; grind
  | a :: as, b, [] => by
    have e : ∀ c : List BinExt320, eqPoints c [] = 1 := fun c => by cases c <;> rfl
    rw [e, List.take_nil, List.drop_nil, e, e]; grind
  | a :: as, b, y :: ys => by
    show eqBit a y * eqPoints (as ++ b) ys = eqBit a y * eqPoints as (ys.take as.length) * eqPoints b (ys.drop as.length)
    rw [eqPoints_append as b ys]; grind

/-- `eq` of a Boolean point against `y` is the product of the factors the point's bits pick. -/
theorem eqPoints_bits (a : Nat) : ∀ (y : List BinExt320) (j : Nat),
    eqPoints ((List.range y.length).map fun i => (bitVal (a.testBit (j + i)) : BinExt320)) y = prodL (facs a y j)
  | [], _ => rfl
  | x :: xs, j => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show eqBit (bitVal (a.testBit (j + 0))) x * eqPoints _ xs = (if a.testBit j then x else 1 + x) * prodL _
    have ih := eqPoints_bits a xs (j + 1)
    rw [show ((fun i => (bitVal (a.testBit (j + i)) : BinExt320)) ∘ Nat.succ) =
      fun i => bitVal (a.testBit (j + 1 + i)) from funext fun i => by simp [Nat.add_assoc, Nat.add_comm 1 i], ih,
      Nat.add_zero, eqBit_char2]
    cases a.testBit j
    · show (1 + 0 + x) * _ = (1 + x) * _; grind
    · show (1 + 1 + x) * _ = x * _
      grind

theorem facs_shift (a : Nat) : ∀ (xs : List BinExt320) (j k : Nat), facs a xs (j + k) = facs (a >>> k) xs j
  | [], _, _ => rfl
  | x :: xs, j, k => by
    show (if a.testBit (j + k) then x else 1 + x) :: facs a xs (j + k + 1) =
      (if (a >>> k).testBit j then x else 1 + x) :: facs (a >>> k) xs (j + 1)
    rw [Nat.testBit_shiftRight, show j + k + 1 = j + 1 + k by omega, facs_shift a xs (j + 1) k, Nat.add_comm k j]

/-- The factors of a word `A + 2^k B` with `A < 2^k`: those of `A` on the first `k` coordinates,
then those of `B`. -/
theorem facs_split (A B k : Nat) (hA : A < 2 ^ k) (y : List BinExt320) (hy : k ≤ y.length) :
    facs (A + B * 2 ^ k) y 0 = facs A (y.take k) 0 ++ facs B (y.drop k) 0 := by
  conv => lhs; rw [← List.take_append_drop k y]
  rw [facs_append, List.length_take, Nat.min_eq_left hy, Nat.zero_add]
  have hw : A + B * 2 ^ k = 2 ^ k * B + A := by rw [Nat.mul_comm, Nat.add_comm]
  congr 1
  · refine facs_congr _ 0 fun i hi => ?_
    rw [List.length_take] at hi
    rw [hw, Nat.testBit_two_pow_mul_add _ hA, ite_eq_left (by omega)]
  · rw [show k = 0 + k from (Nat.zero_add k).symm, facs_shift, Nat.zero_add]
    congr 1
    rw [hw]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ hA, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem linComb_wsum : ∀ (xs gs : List BinExt320) (a : BinExt320), linComb a xs gs = a + wsum xs gs
  | [], _, a => by show a = a + 0; grind
  | _ :: _, [], a => by show a = a + 0; grind
  | x :: xs, g :: gs, a => by
    show linComb (CommRingOps.add a (CommRingOps.mul g x)) xs gs = a + (x * g + wsum xs gs)
    rw [linComb_wsum xs gs]
    show a + g * x + wsum xs gs = _
    grind

theorem wsum_sumTo : ∀ (as bs : List BinExt320), bs.length ≤ as.length →
    wsum as bs = sumTo (fun i => as.getD i 0 * bs.getD i 0) bs.length
  | as, [], _ => by cases as <;> rfl
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
    rw [wsum_cons, List.length_cons, sumTo_succ_left', wsum_sumTo as bs (by simp at h; omega)]
    rfl

theorem sumL_take (l : List BinExt320) : ∀ P, P ≤ l.length → sumL (l.take P) = sumTo (fun i => l.getD i 0) P
  | 0, _ => rfl
  | P + 1, h => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have e : ∀ (xs : List BinExt320) (y : BinExt320), sumL (xs ++ [y]) = sumL xs + y := by
      intro xs y; induction xs with
      | nil => show y + 0 = 0 + y; grind
      | cons x xs ih => show x + sumL (xs ++ [y]) = x + sumL xs + y; rw [ih]; grind
    rw [e, sumL_take l P (by omega)]
    show _ = _ + l.getD P 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

/-- The sum of the first `P` entries of the `eq` table. -/
theorem sumL_take_eqTabL (τ : List BinExt320) (P : Nat) (hP : P ≤ 2 ^ τ.length) :
    sumL ((eqTabL τ).take P) = sumTo (eqTab τ) P := by
  obtain ⟨hl, hv⟩ := eqTabL_getD τ
  rw [sumL_take _ P (by rw [hl]; exact hP)]
  exact sumTo_congr P fun i hi => by rw [hv i (by omega), prodL_facs_eqTab, Nat.shiftRight_zero]

end Values

#assert_std_axioms rrVal_eq_nodeNext scRun_rnd prodL_facs_eqTab mle_ind_facs eqPoints_zip eqPoints_append
  eqPoints_bits facs_split linComb_wsum wsum_sumTo sumL_take_eqTabL

/-! ## The shape -/

/-- The model's shape of a link of one part and one host: the part's entry, slot and segment
variables and columns, the chunk widths, the host's lane, stride and port variables, and per port
its `en` word, value words and address word. -/
def shapeOf (L : Link) : One.Shape :=
  let p := L.parts.headD default
  let h := L.hosts.headD default
  { wk := p.entryVars, sv := p.slotVars, tv := p.seg.vars, cols := p.columns, ws := L.widths,
    m := h.laneVars, st := h.strideVars, pv := h.portVars,
    ports := h.ports.map fun q => (q.enWord, q.valWords, q.addrWord.getD 0) }

/-- The consumers' shape: one part, one host, an indexed target, separate batches, a shape
`PointerLinkCo::new` accepts. -/
structure OneShape (L : Link) (p : Part) (h : Host) : Prop where
  parts : L.parts = [p]
  hosts : L.hosts = [h]
  shared : L.shared = false
  indexed : L.indexed = true
  ok : L.ok = true

theorem ceilLog2_pow (k : Nat) : ceilLog2 (2 ^ k) = k := by
  unfold ceilLog2
  cases k with
  | zero => rfl
  | succ k =>
    have h1 := Nat.one_lt_two_pow (n := k + 1) (by omega)
    rw [ite_eq_right (by omega)]
    have : (2 ^ (k + 1) - 1).log2 = k := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor <;> rw [Nat.pow_succ] <;> have := Nat.one_le_two_pow (n := k) <;> omega
    omega

theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := n - 1); omega

/-- What `Link.ok` says of a link of one part and one host. -/
structure OneFacts (L : Link) (p : Part) (h : Host) : Prop where
  placement : L.placement = (max p.entryVars 1, [0])
  ncols : L.ncols = p.columns.length
  coords : L.coords = p.columns.length + 1
  ws_ne : L.widths ≠ []
  w32 : max p.entryVars 1 ≤ 32
  wsum : L.widths.sum = max p.entryVars 1
  wd6 : ∀ x ∈ L.widths, x ≤ 6
  desc : L.widths.Pairwise fun a b => b ≤ a
  chunks64 : (L.widths.map (2 ^ ·)).sum ≤ 64
  tseg : p.seg.vars ≤ L.bitVars ∧ p.seg.sel < 2 ^ (L.bitVars - p.seg.vars)
  sv6 : 6 ≤ p.slotVars
  fits : p.slotVars + p.entryVars ≤ p.seg.vars
  cols_ne : p.columns ≠ []
  cols : ∀ x ∈ p.columns, ((x % 64 = 0 ∧ x < 2 ^ p.seg.vars) ∧ x % 2 ^ p.slotVars + 64 ≤ 2 ^ p.slotVars) ∧
    x / 2 ^ p.slotVars % 2 ^ p.entryVars = 0
  hseg : h.seg.vars ≤ L.bitVars ∧ h.seg.sel < 2 ^ (L.bitVars - h.seg.vars)
  pseg : h.ptrSeg.vars ≤ L.bitVars ∧ h.ptrSeg.sel < 2 ^ (L.bitVars - h.ptrSeg.vars)
  st6 : 6 ≤ h.strideVars
  hvars : h.seg.vars = h.laneVars + h.strideVars
  pvars : h.ptrSeg.vars = h.laneVars + 6 + h.portVars
  ports_ne : h.ports ≠ []
  ports : ∀ x ∈ h.ports, (x.valWords.length = p.columns.length ∧ x.addrWord.isSome = true) ∧
    x.enWord < 2 ^ (h.strideVars - 6) ∧ ∀ y ∈ x.coordWords, y < 2 ^ (h.strideVars - 6)

theorem OneShape.facts {L : Link} {p : Part} {h : Host} (H : OneShape L p h) : OneFacts L p h := by
  have hpl : L.placement = (max p.entryVars 1, [0]) := by
    unfold Link.placement; simp [H.parts, ceilLog2_pow]
  have hok := H.ok
  simp [Link.ok, H.parts, H.hosts, H.indexed, Link.entryVars, hpl, Link.ncols] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hws, hw32⟩, hwsum⟩, hwd⟩, hdesc⟩, h64⟩, ⟨⟨⟨⟨ht, hsv⟩, hfit⟩, hcne⟩, hcols⟩⟩, ⟨⟨⟨⟨⟨⟨hhs, hps⟩, hst⟩, hhv⟩, hpv⟩,
    hpne⟩, hports⟩⟩ := hok
  exact
    { placement := hpl, ncols := by simp [Link.ncols, H.parts],
      coords := by simp [Link.coords, Link.ncols, H.parts, H.indexed], ws_ne := hws, w32 := hw32, wsum := hwsum,
      wd6 := hwd, desc := hdesc, chunks64 := h64, tseg := ht, sv6 := hsv, fits := hfit, cols_ne := hcne, cols := hcols,
      hseg := hhs, pseg := hps, st6 := hst, hvars := hhv, pvars := hpv, ports_ne := hpne, ports := hports }

theorem OneShape.entryVars {L : Link} {p : Part} {h : Host} (H : OneShape L p h) :
    L.entryVars = max p.entryVars 1 := by
  rw [Link.entryVars, H.facts.placement]

theorem shapeOf_eq {L : Link} {p : Part} {h : Host} (H : OneShape L p h) :
    shapeOf L =
      { wk := p.entryVars, sv := p.slotVars, tv := p.seg.vars, cols := p.columns, ws := L.widths,
        m := h.laneVars, st := h.strideVars, pv := h.portVars,
        ports := h.ports.map fun q => (q.enWord, q.valWords, q.addrWord.getD 0) } := by
  simp [shapeOf, H.parts, H.hosts]

theorem dvd_sum_of (a : Nat) : ∀ (l : List Nat), (∀ x ∈ l, a ∣ x) → a ∣ l.sum
  | [], _ => Nat.dvd_zero a
  | x :: l, h => by
    rw [List.sum_cons]
    exact Nat.dvd_add (h x (List.mem_cons_self ..)) (dvd_sum_of a l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The shape is valid.** `Link.ok` checks everything `One.Shape.Valid` asks; the alignment of the chunk
offsets follows from the chunk widths being non-increasing (as `PointerLinkCo::chunk_widths` makes them). -/
theorem shapeOf_valid {L : Link} {p : Part} {h : Host} (H : OneShape L p h) :
    (shapeOf L).Valid := by
  have F := H.facts
  rw [shapeOf_eq H]
  have hcol : ∀ c, c < p.columns.length → p.columns.getD c 0 ∈ p.columns := fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact List.getElem_mem hc
  have hwi : ∀ i, i < L.widths.length → L.widths.getD i 0 ∈ L.widths := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  refine
    { sv6 := F.sv6, fits := F.fits, cols_ne := F.cols_ne,
      col64 := fun c hc => (F.cols _ (hcol c hc)).1.1.1,
      colTop := fun c hc => (F.cols _ (hcol c hc)).1.1.2,
      colSlot := fun c hc => (F.cols _ (hcol c hc)).1.2,
      colEntry := fun c hc => (F.cols _ (hcol c hc)).2,
      ws_ne := F.ws_ne, wsum := F.wsum, w32 := by show L.widths.sum ≤ 32; rw [F.wsum]; exact F.w32,
      wd6 := fun i hi => F.wd6 _ (hwi i hi), chunks64 := F.chunks64,
      aligned := fun i hi => ?_, st6 := F.st6,
      ports_ne := by simpa using F.ports_ne,
      pvP := by
        show (h.ports.map _).length ≤ 2 ^ h.portVars
        rw [List.length_map, Host.portVars]
        have := le_pow_ceilLog2 (max h.ports.length 1); omega,
      valLen := fun q hq => ?_, words := fun q col hq _ => ?_ }
  · show ((L.widths.take i).map (2 ^ ·)).sum % 2 ^ L.widths.getD i 0 = 0
    refine Nat.mod_eq_zero_of_dvd (dvd_sum_of _ _ fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_take] at hk
    rw [List.getElem_take]
    have hi' : i < L.widths.length := hi
    have hle : L.widths.getD i 0 ≤ L.widths[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact List.pairwise_iff_getElem.mp F.desc k i (by omega) hi' (by omega)
    exact Nat.pow_dvd_pow 2 hle
  · simp only [One.Shape.valW, One.Shape.P, List.length_map] at hq ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]
    exact (F.ports _ (List.getElem_mem hq)).1.1
  · simp only [One.Shape.colW, One.Shape.enW, One.Shape.valW, One.Shape.addrW, One.Shape.P, One.Shape.lw,
      List.length_map] at hq ⊢
    have e : (h.ports.map fun q => (q.enWord, q.valWords, q.addrWord.getD 0)).getD q (0, [], 0) =
        (h.ports[q].enWord, h.ports[q].valWords, h.ports[q].addrWord.getD 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl
    rw [e]
    have hp := F.ports _ (List.getElem_mem hq)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp.1.2
    have hall : ∀ y ∈ (h.ports[q].enWord :: h.ports[q].valWords) ++ [h.ports[q].addrWord.getD 0],
        y < 2 ^ (h.strideVars - 6) := by
      intro y hy
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hy
      rcases hy with (hy | hy) | hy
      · rw [hy]; exact hp.2.1
      · exact hp.2.2 y (by simp [Port.coordWords, hy])
      · rw [hy, ha]; exact hp.2.2 a (by simp [Port.coordWords, ha])
    by_cases hc : col < ((h.ports[q].enWord :: h.ports[q].valWords) ++ [h.ports[q].addrWord.getD 0]).length
    · have := hall _ (List.getElem_mem hc)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc), Option.getD_none]
      exact Nat.two_pow_pos _

#assert_std_axioms ceilLog2_pow OneShape.facts shapeOf_valid

/-! ## The model's prover and challenges read from the streams -/

/-- The duplex positions of `verify L` run from `cur`. -/
def posL (L : Link) (cur : Cursor) : Pos := pos L (L.parts.headD default) (L.hosts.headD default) cur.apos cur.sblocks

/-- The values `verify L` reads when run from `cur`. -/
def runL (S : Streams) (L : Link) (cur : Cursor) : Run :=
  run S L (L.parts.headD default) (L.hosts.headD default) (posL L cur)

/-- Challenge `k` of the model, in `verify_in`'s order: the coins `bind` draws are consecutive
words from `17 b₀`; every later challenge is the first draw after an absorb, at `17 b` for the
drawn-from calls `b` before it, except `λ₂`, five words after `λ`. -/
def coin (S : Streams) (L : Link) (cur : Cursor) (k : Nat) : BinExt320 :=
  let Sh := shapeOf L
  let P := posL L cur
  if k < Sh.c1 then extAt (F := bin320) S 1 (17 * P.b0 + 5 * k)
  else if k ≤ Sh.c3 then extAt (F := bin320) S 1 (17 * (P.b1 + (k - Sh.c1)))
  else if k = Sh.c3 + 1 then extAt (F := bin320) S 1 (17 * P.b3 + 5)
  else extAt (F := bin320) S 1 (17 * (P.b3 + (k - Sh.c3 - 1)))

/-- The model's challenges: every value `verify L` draws, in order. -/
def chalOf (S : Streams) (L : Link) (cur : Cursor) : List BinExt320 := (List.range (shapeOf L).N).map (coin S L cur)

/-- The model's prover: every message `verify L` reads, at its offset in the absorbed stream. A
round's message depends on its prefix of challenges only through the prefix's length. -/
def proverOf (S : Streams) (L : Link) (cur : Cursor) : One.Prover BinExt320 :=
  let Sh := shapeOf L
  let P := posL L cur
  let R := runL S L cur
  { rv := fun _ => R.rv, idx := fun q => rndMsg (F := bin320) S (P.a0 + 5) 2 (q.length - Sh.c1), tval := fun _ => R.tv,
    access := fun _ => R.acc, tb := fun q => rndMsg (F := bin320) S P.a2 2 (q.length - (Sh.c2 + 1)), tbv := fun _ => R.tbv,
    shares := fun _ => (R.s0, R.s1), row := fun q => rndMsg (F := bin320) S P.a3 Sh.D (q.length - (Sh.c3 + 2)),
    vals := fun _ => R.vals, hb := fun q => rndMsg (F := bin320) S P.a4 2 (q.length - (Sh.c4 + 1)), hbv := fun _ => R.hbv,
    pb := fun q => rndMsg (F := bin320) S P.a5 2 (q.length - (Sh.c5 + 1)), pbv := fun _ => R.pbv }

theorem seg_map {α : Type} (f : Nat → α) (N m k : Nat) (h : m + k ≤ N) :
    Twist.seg ((List.range N).map f) m k = (List.range k).map fun i => f (m + i) := by
  unfold Twist.seg
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp

theorem getD_map {α : Type} (f : Nat → α) (N k : Nat) (z : α) (h : k < N) : ((List.range N).map f).getD k z = f k := by
  simp [List.getD_eq_getElem?_getD, h]

section Shape

variable {L : Link} {p : Part} {h : Host} (H : OneShape L p h)
include H

theorem sh_w : (shapeOf L).w = L.entryVars := by
  show L.widths.sum = _; rw [H.facts.wsum, H.entryVars]
theorem sh_C : (shapeOf L).C = L.ncols := by
  rw [shapeOf_eq H, H.facts.ncols]; rfl
theorem sh_K : (shapeOf L).K = L.coords := by
  rw [One.Shape.K, sh_C H, H.facts.coords, H.facts.ncols]
theorem sh_n : (shapeOf L).n = h.rowVars := by rw [shapeOf_eq H]; rfl
theorem sh_ft : (shapeOf L).ft = p.seg.vars - p.entryVars := by rw [shapeOf_eq H]; rfl
theorem sh_st : (shapeOf L).st = h.strideVars := by rw [shapeOf_eq H]
theorem sh_pv : (shapeOf L).pv = h.portVars := by rw [shapeOf_eq H]
theorem sh_P : (shapeOf L).P = h.ports.length := by rw [shapeOf_eq H]; simp [One.Shape.P]
theorem posL_eq (cur : Cursor) : posL L cur = pos L p h cur.apos cur.sblocks := by
  simp [posL, H.parts, H.hosts]
theorem runL_eq (S : Streams) (cur : Cursor) : runL S L cur = run S L p h (pos L p h cur.apos cur.sblocks) := by
  simp [runL, posL_eq H, H.parts, H.hosts]

end Shape

#assert_std_axioms seg_map getD_map sh_w sh_C sh_K posL_eq runL_eq

section Access

variable {L : Link} {p : Part} {h : Host} (H : OneShape L p h) (S : Streams) (cur : Cursor)
include H


theorem c_eqs : (shapeOf L).c1 = 7 + h.rowVars + 1 + L.widths.length ∧
    (shapeOf L).c2 = (shapeOf L).c1 + L.entryVars ∧
    (shapeOf L).c3 = (shapeOf L).c1 + L.entryVars + 1 + (p.seg.vars - p.entryVars) ∧
    (shapeOf L).c4 = (shapeOf L).c3 + 2 + h.rowVars ∧ (shapeOf L).c5 = (shapeOf L).c4 + 1 + h.strideVars ∧
    (shapeOf L).N = (shapeOf L).c5 + 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · show 7 + (shapeOf L).n + 1 + (shapeOf L).d = _; rw [sh_n H]; rfl
  · show (shapeOf L).c1 + (shapeOf L).w = _; rw [sh_w H]
  · show (shapeOf L).c1 + (shapeOf L).w + 1 + (shapeOf L).ft = _; rw [sh_w H, sh_ft H]
  · show (shapeOf L).c3 + 2 + (shapeOf L).n = _; rw [sh_n H]
  · show (shapeOf L).c4 + 1 + (shapeOf L).st = _; rw [sh_st H]

theorem coin_lo (k : Nat) (hk : k < (shapeOf L).c1) : coin S L cur k = extAt (F := bin320) S 1 (17 * cur.sblocks + 5 * k) := by
  unfold coin; rw [posL_eq H]; simp only [hk, ↓reduceIte]; rfl

theorem coin_mid (k : Nat) (h1 : (shapeOf L).c1 ≤ k) (h2 : k ≤ (shapeOf L).c3) :
    coin S L cur k = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b1 + (k - (shapeOf L).c1))) := by
  unfold coin; rw [posL_eq H]; simp only [Nat.not_lt.mpr h1, h2, ↓reduceIte]

theorem coin_31 : coin S L cur ((shapeOf L).c3 + 1) = extAt (F := bin320) S 1 (17 * (pos L p h cur.apos cur.sblocks).b3 + 5) := by
  unfold coin; rw [posL_eq H]
  have := (c_eqs H).2.2.1
  simp only [show ¬ (shapeOf L).c3 + 1 < (shapeOf L).c1 by omega, show ¬ (shapeOf L).c3 + 1 ≤ (shapeOf L).c3 by omega, ↓reduceIte]

theorem coin_hi (k : Nat) (hk : (shapeOf L).c3 + 2 ≤ k) :
    coin S L cur k = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b3 + (k - (shapeOf L).c3 - 1))) := by
  unfold coin; rw [posL_eq H]
  have := (c_eqs H).2.2.1
  simp only [show ¬ k < (shapeOf L).c1 by omega, show ¬ k ≤ (shapeOf L).c3 by omega, show ¬ k = (shapeOf L).c3 + 1 by omega, ↓reduceIte]

omit H in
theorem len_chalOf : (chalOf S L cur).length = (shapeOf L).N := by simp [chalOf]

theorem acc_tb : One.V.τb (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).tb := by
  have := c_eqs H
  show (chalOf S L cur).take 6 = (List.range 6).map fun j => extAt (F := bin320) S 1 (17 * cur.sblocks + 5 * (0 + j))
  unfold chalOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  exact List.map_congr_left fun j hj => by rw [coin_lo H S cur j (by simp at hj; omega), Nat.zero_add]

theorem acc_ga : One.V.γ (shapeOf L) (chalOf S L cur) =
    pows (run S L p h (pos L p h cur.apos cur.sblocks)).ga L.coords := by
  have := c_eqs H
  unfold One.V.γ chalOf
  rw [getD_map _ _ _ _ (by omega), coin_lo H S cur _ (by omega), sh_K H]; rfl

theorem acc_tau : One.V.τ (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).tau := by
  have := c_eqs H
  unfold One.V.τ chalOf
  rw [seg_map _ _ _ _ (by rw [One.Shape.oτ, sh_n H]; omega), sh_n H]
  exact List.map_congr_left fun j hj => by
    rw [coin_lo H S cur _ (by rw [One.Shape.oτ]; simp at hj; omega), One.Shape.oτ]; rfl

theorem acc_mu : One.V.μ (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).mu := by
  have := c_eqs H
  unfold One.V.μ chalOf
  rw [getD_map _ _ _ _ (by rw [One.Shape.oμ, One.Shape.oτ, sh_n H]; omega),
    coin_lo H S cur _ (by rw [One.Shape.oμ, One.Shape.oτ, sh_n H]; omega), One.Shape.oμ, One.Shape.oτ,
    sh_n H]; rfl

theorem acc_al : One.V.α (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).al := by
  have := c_eqs H
  unfold One.V.α chalOf
  have hd : (shapeOf L).d = L.widths.length := rfl
  rw [seg_map _ _ _ _ (by rw [One.Shape.oα, One.Shape.oμ, One.Shape.oτ, sh_n H, hd]; omega), hd]
  exact List.map_congr_left fun j hj => by
    rw [coin_lo H S cur _ (by rw [One.Shape.oα, One.Shape.oμ, One.Shape.oτ, sh_n H]; simp at hj; omega),
      One.Shape.oα, One.Shape.oμ, One.Shape.oτ, sh_n H]; rfl

theorem acc_rI : One.V.rI (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).r := by
  have := c_eqs H
  unfold One.V.rI chalOf
  rw [seg_map _ _ _ _ (by rw [sh_w H]; omega), sh_w H]
  exact List.map_congr_left fun j hj => by
    rw [coin_mid H S cur _ (by omega) (by simp at hj; omega)]; simp [roundCh]

theorem acc_bt : One.V.βt (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).bt := by
  have := c_eqs H
  unfold One.V.βt chalOf
  rw [getD_map _ _ _ _ (by omega), coin_mid H S cur _ (by omega) (by omega), this.2.1, Nat.add_sub_cancel_left]; rfl

theorem acc_xt : One.V.xt (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).xt := by
  have := c_eqs H
  unfold One.V.xt chalOf
  rw [seg_map _ _ _ _ (by rw [sh_ft H]; omega), sh_ft H]
  exact List.map_congr_left fun j hj => by
    simp at hj
    rw [coin_mid H S cur _ (by omega) (by omega)]
    show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b1 + L.entryVars + 1 + j))
    congr 2; omega

theorem acc_lam : One.V.lam (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).lam := by
  have := c_eqs H
  unfold One.V.lam chalOf
  rw [getD_map _ _ _ _ (by omega), coin_mid H S cur _ (by omega) (by omega)]
  show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b1 + L.entryVars + 1 + (p.seg.vars - p.entryVars)))
  congr 2; omega

theorem acc_lam2 : One.V.lam2 (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).lam2 := by
  have := c_eqs H
  unfold One.V.lam2 chalOf
  rw [getD_map _ _ _ _ (by omega), coin_31 H S cur]; rfl

theorem acc_rpt : One.V.rpt (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).pt := by
  have := c_eqs H
  unfold One.V.rpt chalOf
  rw [seg_map _ _ _ _ (by rw [sh_n H]; omega), sh_n H]
  exact List.map_congr_left fun j hj => by
    simp at hj
    rw [coin_hi H S cur _ (by omega)]
    show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b3 + 1 + j))
    congr 2; omega

theorem acc_bh : One.V.βh (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).bh := by
  have := c_eqs H
  unfold One.V.βh chalOf
  rw [getD_map _ _ _ _ (by omega), coin_hi H S cur _ (by omega)]
  show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b3 + 1 + h.rowVars))
  congr 2; omega

theorem acc_xh : One.V.xh (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).xh := by
  have := c_eqs H
  unfold One.V.xh chalOf
  rw [seg_map _ _ _ _ (by rw [sh_st H]; omega), sh_st H]
  exact List.map_congr_left fun j hj => by
    simp at hj
    rw [coin_hi H S cur _ (by omega)]
    show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b3 + 1 + h.rowVars + 1 + j))
    congr 2; omega

theorem acc_bp : One.V.βp (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).bp := by
  have := c_eqs H
  unfold One.V.βp chalOf
  rw [getD_map _ _ _ _ (by omega), coin_hi H S cur _ (by omega)]
  show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b3 + 1 + h.rowVars + 1 + h.strideVars))
  congr 2; omega

theorem acc_xp : One.V.xp (shapeOf L) (chalOf S L cur) = (run S L p h (pos L p h cur.apos cur.sblocks)).xp := by
  have := c_eqs H
  unfold One.V.xp chalOf
  rw [seg_map _ _ _ _ (by omega)]
  exact List.map_congr_left fun j hj => by
    simp at hj
    rw [coin_hi H S cur _ (by omega)]
    show _ = extAt (F := bin320) S 1 (17 * ((pos L p h cur.apos cur.sblocks).b3 + 1 + h.rowVars + 1 + h.strideVars + 1 + j))
    congr 2; omega

theorem prover_eq : proverOf S L cur =
    { rv := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).rv,
      idx := fun q => rndMsg (F := bin320) S ((pos L p h cur.apos cur.sblocks).a0 + 5) 2 (q.length - (shapeOf L).c1),
      tval := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).tv,
      access := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).acc,
      tb := fun q => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a2 2 (q.length - ((shapeOf L).c2 + 1)),
      tbv := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).tbv,
      shares := fun _ => ((run S L p h (pos L p h cur.apos cur.sblocks)).s0,
        (run S L p h (pos L p h cur.apos cur.sblocks)).s1),
      row := fun q => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a3 (shapeOf L).D (q.length - ((shapeOf L).c3 + 2)),
      vals := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).vals,
      hb := fun q => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a4 2 (q.length - ((shapeOf L).c4 + 1)),
      hbv := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).hbv,
      pb := fun q => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a5 2 (q.length - ((shapeOf L).c5 + 1)),
      pbv := fun _ => (run S L p h (pos L p h cur.apos cur.sblocks)).pbv } := by
  unfold proverOf; rw [posL_eq H, runL_eq H]

omit H in
/-- The prefix of the challenges through `k`, extended by the rounds' challenges so far, has length
`k` plus the rounds. -/
theorem len_pref (k : Nat) (hk : k ≤ (shapeOf L).N) (pref : List BinExt320) :
    ((chalOf S L cur).take k ++ pref).length - k = pref.length := by
  rw [List.length_append, List.length_take, len_chalOf, Nat.min_eq_left hk]; omega

end Access

#assert_std_axioms coin_lo coin_mid coin_31 coin_hi acc_tb acc_ga acc_tau acc_mu acc_al acc_rI acc_bt acc_xt
  acc_lam acc_lam2 acc_rpt acc_bh acc_xh acc_bp acc_xp prover_eq

/-! ## The model's formulas, as the program computes them -/

section Forms

open CommRingOps

theorem sumL_pair (a b : BinExt320) : sumL [a, b] = a + b := by show a + (b + 0) = a + b; grind

theorem powV_succ (g : BinExt320) (n : Nat) : powV g (n + 2) = powV g (n + 1) * g := by
  show (List.range (n + 1)).foldl (fun acc _ => acc * g) g = (List.range n).foldl (fun acc _ => acc * g) g * g
  rw [List.range_succ, List.foldl_append]; rfl

/-- The program's power of `γ` is the model's weight of the address: the last of the powers. -/
theorem powV_pows (g : BinExt320) : ∀ n, powV g (n + 1) = (pows g (n + 2)).getD (n + 1) zero
  | 0 => by
    show g = mul g one
    exact (LawfulCommRing.mul_one g).symm
  | n + 1 => by
    rw [powV_succ, powV_pows g n, getD_pows_succ g (n + 2) (n + 1)]
    exact LawfulCommRing.mul_comm _ _

/-- **`entry_eval`**: the program's `M~(r)` is the model's `mSent`. -/
theorem entry_eq (tb r : List BinExt320) (g t : BinExt320) (wk C K : Nat) (htb : tb.length = 6) (hr : r.length ≤ 64)
    (hC : 0 < C) (hK : K = C + 1) :
    sumL [prodL (t :: facs 0 (r.drop wk) 0), powV g C * wsum (eqTabL tb) r] =
      add (mul (mle (PointerLink.ind 0) (r.drop wk)) t)
        (mul ((pows g K).getD C zero) (mle (compress tb) r)) := by
  obtain ⟨n, rfl⟩ : ∃ n, C = n + 1 := ⟨C - 1, by omega⟩
  subst hK
  have hc : mle (compress tb) r = idxEvalRs (eqTab tb) r := (idxEvalRs_eq tb htb r hr).symm
  rw [sumL_pair, mle_ind_facs _ 0 (Nat.two_pow_pos _), hc, ← powV_pows]
  unfold idxEvalRs
  rw [idxEvalAux_eq]
  obtain ⟨hl, hv⟩ := eqTabL_getD tb
  rw [wsum_sumTo (eqTabL tb) r (by rw [hl, htb]; exact hr)]
  have e : sumTo (fun i => (eqTabL tb).getD i 0 * r.getD i 0) r.length =
      sumTo (fun i => mul (eqTab tb (0 + i)) (r.getD i zero)) r.length :=
    sumTo_congr _ fun i hi => by
      rw [hv i (by rw [htb]; omega), prodL_facs_eqTab, Nat.shiftRight_zero, Nat.zero_add]; rfl
  rw [e]
  show t * prodL (facs 0 (List.drop wk r) 0) + powV g (n + 1) * _ =
    prodL (facs 0 (List.drop wk r) 0) * t + powV g (n + 1) * (0 + _)
  grind

theorem bitsPt_eq_range (a k : Nat) :
    (One.bitsPt a k : List BinExt320) = (List.range k).map fun i => (bitVal (a.testBit (0 + i)) : BinExt320) := by
  simp [One.bitsPt]

theorem eqPoints_bitsPt (a : Nat) (y : List BinExt320) :
    eqPoints (One.bitsPt a y.length) y = prodL (facs a y 0) := by
  rw [bitsPt_eq_range]; exact eqPoints_bits a y 0

/-- **A column's weight**: `eq` of `τ_b`, the column's word in the slot and its bits above the
entries, against the free point, is the program's product of factors. -/
theorem colW_eq (tb xt : List BinExt320) (A B k1 k2 : Nat) (htb : tb.length = 6) (hx : xt.length = 6 + k1 + k2)
    (hA : A < 2 ^ k1) :
    mle (eqTab (tb ++ One.bitsPt A k1 ++ One.bitsPt B k2)) xt =
      prodL (List.zipWith (fun a b => 1 + a + b) tb (xt.take 6) ++ facs (A + B * 2 ^ k1) (xt.drop 6) 0) := by
  rw [mle_eqTab _ _ (by simp [htb, One.bitsPt]; omega), List.append_assoc, eqPoints_append, htb,
    eqPoints_zip, prodL_append, eqPoints_append, facs_split A B k1 hA _ (by simp; omega), prodL_append]
  have h1 : (One.bitsPt A k1 : List BinExt320).length = k1 := by simp [One.bitsPt]
  rw [h1]
  have l1 : ((List.drop 6 xt).take k1).length = k1 := by simp; omega
  have l2 : ((List.drop 6 xt).drop k1).length = k2 := by simp; omega
  have b1 := eqPoints_bitsPt A ((List.drop 6 xt).take k1)
  have b2 := eqPoints_bitsPt B ((List.drop 6 xt).drop k1)
  rw [l1] at b1
  rw [l2] at b2
  rw [b1, b2]

theorem map_range_getD {α : Type} (f : Nat → α) (l : List Nat) :
    (List.range l.length).map (fun i => f (l.getD i 0)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]; rfl

end Forms

#assert_std_axioms entry_eq colW_eq map_range_getD

section Forms2

open CommRingOps

theorem piW_eq : ∀ (xs : List BinExt320), piW xs = prodL (xs.map fun x => x * (1 + x))
  | [] => rfl
  | x :: xs => by
    show CommRingOps.mul (CommRingOps.mul x (CommRingOps.sub one x)) (piW xs) = x * (1 + x) * prodL _
    rw [piW_eq xs, sub_eq_add']; rfl

theorem prodL_prodTo : ∀ (l : List BinExt320), prodL l = prodTo (fun i => l.getD i 0) l.length
  | [] => rfl
  | x :: l => by
    show x * prodL l = _
    rw [prodL_prodTo l, List.length_cons]
    have : ∀ n (f : Nat → BinExt320) (a : BinExt320), a * prodTo f n = prodTo (fun i => if i = 0 then a else f (i - 1)) (n + 1) := by
      intro n f a
      induction n with
      | zero => show a * 1 = 1 * a; grind
      | succ n ih =>
        show a * (prodTo f n * f n) = prodTo _ (n + 1) * (if n + 1 = 0 then a else f (n + 1 - 1))
        rw [← ih]; simp; grind
    rw [this]
    exact prodTo_congr _ fun i _ => by cases i <;> simp

/-- **`row_target`**: the program's target is the model's. -/
theorem rowT_eq (L : Link) (al r tau : List BinExt320) (pv P : Nat) (s0 s1 lam lam2 : BinExt320)
    (hal : al.length = L.widths.length) (hP : P ≤ 2 ^ (tau.take pv).length) :
    s0 + s1 * lam2 + lam * sumL ((eqTabL (tau.take pv)).take P) *
        wsum al (L.widths.zipIdx.map fun q => prodL ((sliceV L r q.1 q.2).map fun x => x * (1 + x))) =
      rowTargetModel L.widths.length (fun i => al.getD i zero)
        (fun i => piW ((r.drop ((L.widths.take i).sum)).take (L.widths.getD i 0))) lam lam2 s0 s1
        (sumTo (eqTab (tau.take pv)) P) := by
  rw [sumL_take_eqTabL _ _ hP, wsum_sumTo _ _ (by simp [hal])]
  unfold rowTargetModel
  simp only [List.length_map, List.length_zipIdx]
  have e : sumTo (fun i => al.getD i 0 *
        (L.widths.zipIdx.map fun q => prodL ((sliceV L r q.1 q.2).map fun x => x * (1 + x))).getD i 0)
        L.widths.length =
      sumTo (fun i => mul (al.getD i zero) (piW ((r.drop ((L.widths.take i).sum)).take (L.widths.getD i 0))))
        L.widths.length :=
    sumTo_congr _ fun i hi => by
      have hg : (L.widths.zipIdx.map fun q => prodL ((sliceV L r q.1 q.2).map fun x => x * (1 + x))).getD i 0 =
          prodL ((sliceV L r L.widths[i] i).map fun x => x * (1 + x)) := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hw : L.widths.getD i 0 = L.widths[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hg, hw, piW_eq]; rfl
  rw [e]
  show _ = s0 + lam2 * s1 + lam * sumTo (eqTab (tau.take pv)) P * _
  grind

/-- **`row_summand`**: the program's summand is the model's. -/
theorem summ_eq (d : Nat) (vals al : List BinExt320) (mu lam lam2 : BinExt320) (hv : vals.length = 2 + 2 * d)
    (hal : al.length = d) :
    vals.getD 0 0 * (prodL ((vals.drop 2).take d) + vals.getD 1 0 * lam2) * mu +
        wsum (List.zipWith (· * ·) ((vals.drop 2).take d) (vals.drop (2 + d))) al * lam =
      rowSummandModel d mu (vals.getD 0 zero) (vals.getD 1 zero)
        ((List.range d).foldl (fun acc i => mul acc (vals.getD (2 + i) zero)) one)
        (fun i => al.getD i zero) (fun i => vals.getD (2 + i) zero) (fun i => vals.getD (2 + d + i) zero)
        lam lam2 := by
  have hch : prodL ((vals.drop 2).take d) = (List.range d).foldl (fun acc i => mul acc (vals.getD (2 + i) zero)) one := by
    rw [foldl_range_mul, prodL_prodTo, show ((vals.drop 2).take d).length = d by simp; omega, LawfulCommRing.one_mul]
    exact prodTo_congr d fun i hi => by
      simp [List.getD_eq_getElem?_getD, hi]; rfl
  have hz : (List.zipWith (· * ·) ((vals.drop 2).take d) (vals.drop (2 + d))).length = d := by
    simp; omega
  rw [hch, wsum_sumTo (List.zipWith (· * ·) ((vals.drop 2).take d) (vals.drop (2 + d))) al
    (by rw [hz, hal]; exact Nat.le_refl d)]
  have e : sumTo (fun i => (List.zipWith (· * ·) ((vals.drop 2).take d) (vals.drop (2 + d))).getD i 0 *
        al.getD i 0) al.length =
      sumTo (fun i => mul (mul (al.getD i zero) (vals.getD (2 + i) zero)) (vals.getD (2 + d + i) zero)) d := by
    rw [hal]
    refine sumTo_congr d fun i hi => ?_
    have hzi : (List.zipWith (· * ·) ((vals.drop 2).take d) (vals.drop (2 + d))).getD i 0 =
        vals.getD (2 + i) 0 * vals.getD (2 + d + i) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hz]; exact hi), List.getElem_zipWith,
        List.getElem_take, List.getElem_drop, List.getElem_drop, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hzi]
    show _ = al.getD i 0 * vals.getD (2 + i) 0 * vals.getD (2 + d + i) 0
    grind
  rw [e]
  unfold rowSummandModel
  show _ = mu * vals.getD 0 0 * (_ + lam2 * vals.getD 1 0) + lam * _
  grind

theorem eq_zip (a b : List BinExt320) (h : a.length = b.length) :
    prodL (List.zipWith (fun x y => 1 + x + y) a b) = mle (eqTab a) b := by
  rw [mle_eqTab _ _ h, eqPoints_zip]

end Forms2

#assert_std_axioms piW_eq prodL_prodTo rowT_eq summ_eq eq_zip

section Forms3

open CommRingOps

theorem mle_low0 (a : List BinExt320) (ha : a.length = 6) :
    mle (fun lo => if lo % 64 = 0 then (one : BinExt320) else zero) a = prodL (facs 0 a 0) := by
  rw [← mle_ind_facs a 0 (Nat.two_pow_pos _)]
  refine mle_congr a fun i hi => ?_
  rw [ha] at hi
  rw [Nat.mod_eq_of_lt (by simpa using hi)]
  simp [PointerLink.ind, bitVal]

theorem mle_lowCo (tb a : List BinExt320) (htb : tb.length = 6) (ha : a.length = 6) :
    mle (fun lo => eqTab tb (lo % 64)) a = prodL (List.zipWith (fun x y => 1 + x + y) tb a) := by
  rw [eq_zip _ _ (by rw [htb, ha])]
  refine mle_congr a fun i hi => ?_
  rw [ha] at hi
  rw [Nat.mod_eq_of_lt (by simpa using hi)]

/-- **A `Gather` weight**: the extension of the model's gather table at a lane point is the
program's product. -/
theorem gather_eq (tb pi xh : List BinExt320) (cw : Nat → Nat) (P col : Nat) (words : List (List Nat))
    (htb : tb.length = 6) (hxh : 6 ≤ xh.length) (hP : P ≤ 2 ^ pi.length) (hwl : words.length = P)
    (hw : ∀ q, q < P → (words.getD q []).getD col 0 = cw q) (hcw : ∀ q, q < P → cw q < 2 ^ (xh.length - 6)) :
    mle (fun x => mul (if col = 0 then (if x % 64 = 0 then one else zero) else eqTab tb (x % 64))
        (sumTo (fun q => if x / 64 = cw q then eqTab pi q else zero) P)) xh =
      gatherV tb (eqTabL pi) xh words col := by
  have hl6 : (xh.take 6).length = 6 := by simp; omega
  conv => lhs; rw [← List.take_append_drop 6 xh]
  rw [mle_append, hl6]
  let low : Nat → BinExt320 := fun lo => if col = 0 then (if lo % 64 = 0 then one else zero) else eqTab tb (lo % 64)
  let G : Nat → BinExt320 := fun hi => sumTo (fun q => if hi = cw q then eqTab pi q else zero) P
  have hin : ∀ hi, mle (fun lo => mul (if col = 0 then (if (lo + 2 ^ 6 * hi) % 64 = 0 then one else zero)
        else eqTab tb ((lo + 2 ^ 6 * hi) % 64))
        (sumTo (fun q => if (lo + 2 ^ 6 * hi) / 64 = cw q then eqTab pi q else zero) P)) (xh.take 6) =
      mul (mle low (xh.take 6)) (G hi) := by
    intro hi
    rw [← One.mle_mul_const_right]
    refine mle_congr _ fun lo hlo => ?_
    rw [hl6] at hlo
    have e1 : (lo + 2 ^ 6 * hi) % 64 = lo % 64 := by omega
    have e2 : (lo + 2 ^ 6 * hi) / 64 = hi := by omega
    rw [e1, e2]
  rw [show (fun hi => mle (fun lo => mul (if col = 0 then (if (lo + 2 ^ 6 * hi) % 64 = 0 then one else zero)
        else eqTab tb ((lo + 2 ^ 6 * hi) % 64))
        (sumTo (fun q => if (lo + 2 ^ 6 * hi) / 64 = cw q then eqTab pi q else zero) P)) (xh.take 6)) =
      fun hi => mul (mle low (xh.take 6)) (G hi) from funext hin, mle_scale]
  have hG : mle G (xh.drop 6) = sumTo (fun q => mul (eqTab pi q) (prodL (facs (cw q) (xh.drop 6) 0))) P := by
    have e : G = fun hi => sumTo (fun q => mul (eqTab pi q) (PointerLink.ind (cw q) hi)) P := by
      funext hi
      refine sumTo_congr P fun q _ => ?_
      by_cases hq : hi = cw q
      · simp [hq, PointerLink.ind, bitVal, LawfulCommRing.mul_one]
      · simp [hq, PointerLink.ind, bitVal, LawfulCommRing.mul_zero]
    rw [e, mle_sumTo]
    refine sumTo_congr P fun q hq => ?_
    rw [mle_scale, mle_ind_facs _ _ (by rw [List.length_drop]; exact hcw q hq)]
  rw [hG]
  unfold gatherV
  obtain ⟨hTl, hTv⟩ := eqTabL_getD pi
  rw [wsum_sumTo _ _ (by rw [List.length_map, hwl, hTl]; exact hP), List.length_map, hwl]
  have hs : sumTo (fun i => (eqTabL pi).getD i 0 *
        (words.map fun ws => prodL (facs (ws.getD col 0) (xh.drop 6) 0)).getD i 0) P =
      sumTo (fun q => mul (eqTab pi q) (prodL (facs (cw q) (xh.drop 6) 0))) P :=
    sumTo_congr P fun q hq => by
      have hql : q < words.length := by omega
      have hwq : words[q].getD col 0 = cw q := by
        have := hw q hq
        rwa [List.getD_eq_getElem?_getD (l := words), List.getElem?_eq_getElem hql, Option.getD_some] at this
      have hm : (words.map fun ws => prodL (facs (ws.getD col 0) (xh.drop 6) 0)).getD q 0 =
          prodL (facs (cw q) (xh.drop 6) 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hql, Option.map_some,
          Option.getD_some, hwq]
      rw [hTv q (by omega), prodL_facs_eqTab, Nat.shiftRight_zero, hm]; rfl
  rw [hs]
  show CommRingOps.mul _ _ = _ * prodL _
  by_cases h0 : col = 0
  · subst h0
    have : mle low (xh.take 6) = prodL (facs 0 (xh.take 6) 0) := by
      rw [← mle_low0 _ hl6]; rfl
    rw [this]; simp only [beq_self_eq_true, ↓reduceIte]; exact LawfulCommRing.mul_comm _ _
  · have : mle low (xh.take 6) = prodL (List.zipWith (fun x y => 1 + x + y) tb (xh.take 6)) := by
      rw [← mle_lowCo _ _ htb hl6]; simp only [low, h0, ↓reduceIte]
    rw [this]
    simp only [show (col == 0) = false by simpa using h0, Bool.false_eq_true, ↓reduceIte]
    exact LawfulCommRing.mul_comm _ _

theorem prodL_tailV (fs : List BinExt320) : prodL (tailV fs) = prodL fs := by
  unfold tailV
  cases fs with
  | nil => rfl
  | cons f fs => show prodL (f :: fs) * 1 = _; grind

theorem eqPoints_mirror : ∀ (a b : List BinExt320), eqPoints (mirrorPt a) b = prodL (List.zipWith (· + ·) a b)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show eqBit (CommRingOps.sub one x) y * eqPoints (mirrorPt xs) ys = (x + y) * prodL _
    rw [eqBit_char2, eqPoints_mirror xs ys, sub_eq_add']
    show (1 + (1 + x) + y) * _ = _
    grind

/-- **A chunk's two weights**: `eq` of `r_i ++ tail` and of `(1 - r_i) ++ tail` against the pointer
batch's point are the program's products. -/
theorem ptr_eq (ri xp : List BinExt320) (wd a : Nat) (hri : ri.length = wd) (hwd : wd ≤ 6) (hxp : xp.length = 6) :
    mle (eqTab (ri ++ One.bitsPt a (6 - wd))) xp =
        prodL (List.zipWith (fun x y => 1 + x + y) ri (xp.take wd) ++ tailV (facs a (xp.drop wd) 0)) ∧
      mle (eqTab (mirrorPt ri ++ One.bitsPt a (6 - wd))) xp =
        prodL (List.zipWith (· + ·) ri (xp.take wd) ++ tailV (facs a (xp.drop wd) 0)) := by
  have hl : (xp.drop wd).length = 6 - wd := by simp [hxp]
  have hb : eqPoints (One.bitsPt a (6 - wd)) (xp.drop wd) = prodL (facs a (xp.drop wd) 0) := by
    rw [← hl]; exact eqPoints_bitsPt a _
  constructor
  · rw [mle_eqTab _ _ (by simp [One.bitsPt, hri, hxp]; omega), eqPoints_append, hri, eqPoints_zip, hb, prodL_append,
      prodL_tailV]
  · rw [mle_eqTab _ _ (by simp [One.bitsPt, mirrorPt, hri, hxp]; omega), eqPoints_append,
      show (mirrorPt ri).length = wd by simp [mirrorPt, hri], eqPoints_mirror, hb, prodL_append, prodL_tailV]

end Forms3

#assert_std_axioms gather_eq ptr_eq

section Lists

theorem colW_spec {L : Link} {p : Part} {h : Host} (H : OneShape L p h) (q col : Nat) (hq : q < h.ports.length) :
    (shapeOf L).colW q col = (h.ports[q].enWord :: h.ports[q].coordWords).getD col 0 ∧
      (shapeOf L).colW q col < 2 ^ (h.strideVars - 6) := by
  have F := H.facts
  rw [shapeOf_eq H]
  simp only [One.Shape.colW, One.Shape.enW, One.Shape.valW, One.Shape.addrW]
  have e : (h.ports.map fun q => (q.enWord, q.valWords, q.addrWord.getD 0)).getD q (0, [], 0) =
      (h.ports[q].enWord, h.ports[q].valWords, h.ports[q].addrWord.getD 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl
  rw [e]
  have hp := F.ports _ (List.getElem_mem hq)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp.1.2
  have hl : (h.ports[q].enWord :: h.ports[q].valWords) ++ [h.ports[q].addrWord.getD 0] =
      h.ports[q].enWord :: h.ports[q].coordWords := by
    simp [Port.coordWords, ha]
  dsimp only
  rw [hl]
  refine ⟨rfl, ?_⟩
  by_cases hc : col < (h.ports[q].enWord :: h.ports[q].coordWords).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    have hm := List.getElem_mem hc
    rcases List.mem_cons.mp hm with e | e
    · rw [e]; exact hp.2.1
    · exact hp.2.2 _ e
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc), Option.getD_none]
    exact Nat.two_pow_pos _

theorem range_getD_take (l : List BinExt320) (n : Nat) (h : n ≤ l.length) :
    (List.range n).map (fun c => l.getD c CommRingOps.zero) = l.take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp at h1; omega)]; rfl

theorem zipIdx_eq_range (l : List Nat) : l.zipIdx = (List.range l.length).map fun i => (l.getD i 0, i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h1)]; rfl

theorem ptrVals_eq (vals : List BinExt320) (d : Nat) (hv : vals.length = 2 + 2 * d) :
    (List.range d).flatMap (fun i => [vals.getD (2 + i) CommRingOps.zero, vals.getD (2 + d + i) CommRingOps.zero]) =
      (((vals.drop 2).take d).zip (vals.drop (2 + d))).flatMap fun q => [q.1, q.2] := by
  have hz : ((vals.drop 2).take d).zip (vals.drop (2 + d)) =
      (List.range d).map fun i => (vals.getD (2 + i) CommRingOps.zero, vals.getD (2 + d + i) CommRingOps.zero) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp at h2
      simp [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      constructor <;> rfl
  rw [hz, List.flatMap_map]

end Lists

/-! ## The bridge -/

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sum_take_getD_le (l : List Nat) (i : Nat) (hi : i < l.length) : (l.take i).sum + l.getD i 0 ≤ l.sum := by
  have e : (l.take i).sum + l.getD i 0 = (l.take (i + 1)).sum := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append, List.sum_singleton,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [e]
  conv => rhs; rw [← List.take_append_drop (i + 1) l]
  rw [List.sum_append]; omega

theorem bitsV_eq (v k : Nat) : bitsV v k = (One.bitsPt v k : List BinExt320) := rfl

theorem pointV_full (sh xs : List BinExt320) (lo : Nat) (h : xs.length = lo) : pointV lo sh xs = xs ++ sh := by
  unfold pointV; rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

theorem mul_congr2 {a b c d : BinExt320} (h1 : a = c) (h2 : b = d) : a * b = CommRingOps.mul c d := by
  rw [h1, h2]; rfl

/-- One claim batches to itself. -/
theorem rlc_one (β a : BinExt320) : Dsig.Spine.rlc β [a] = a := by
  show a + β * 0 = a; grind

theorem sh_wk {L : Link} {p : Part} {h : Host} (H : OneShape L p h) : (shapeOf L).wk = p.entryVars := by
  rw [shapeOf_eq H]
theorem sh_sv {L : Link} {p : Part} {h : Host} (H : OneShape L p h) : (shapeOf L).sv = p.slotVars := by
  rw [shapeOf_eq H]
theorem sh_tv {L : Link} {p : Part} {h : Host} (H : OneShape L p h) : (shapeOf L).tv = p.seg.vars := by
  rw [shapeOf_eq H]

/-- The claims `verify L` exports, in the model's terms: the part's, the host's and the pointer
segment's lifted points (`Layout::lift`: the segment point, then the bits of the segment's block),
each followed by the value the prover sent for the segment's extension there. -/
def claimsOf (L : Link) (P : One.Prover BinExt320) (u : List BinExt320) : List (List BinExt320) :=
  let Sh := shapeOf L
  let p := L.parts.headD default
  let h := L.hosts.headD default
  [One.V.ptT Sh u ++ One.bitsPt p.seg.sel (L.bitVars - p.seg.vars) ++ [One.V.tbv Sh P u],
   One.V.ptH Sh u ++ One.bitsPt h.seg.sel (L.bitVars - h.seg.vars) ++ [One.V.hbv Sh P u],
   One.V.ptP Sh u ++ One.bitsPt h.ptrSeg.sel (L.bitVars - h.ptrSeg.vars) ++ [One.V.pbv Sh P u]]

/-- The exports stream from `e` holds the claims, each field value in six words. -/
def ExportsClaims (S : Streams) (e : Nat) : List (List BinExt320) → Prop
  | [] => True
  | c :: cs => ExportsAt S e c ∧ ExportsClaims S (e + 6 * c.length) cs

/-- **The transparent verifier refines the model.** Run from a position after an absorb at the
consumers' shape, if the program `verify L` accepts the streams, then the model verifier accepts
the prover whose messages and the challenges are the stream values at the offsets the program
reads (`proverOf`, `chalOf`), with the interpolation nodes `node i`, and the exports stream holds
the three claims of `verify_in` (the lifted points and the values). -/
theorem verify_refines {L : Link} {p : Part} {h : Host} (H : OneShape L p h) (S : Streams) (cur : Cursor)
    (hq : cur.squeezing = false) (epos : Nat) (hacc : accepts ((verify (F := bin320) L).run { cur, epos }).2.prog S) :
    One.V.Accepts (shapeOf L) (proverOf S L cur) (TransparentVm.node (F := bin320)) (chalOf S L cur) ∧
      ExportsClaims S epos (claimsOf L (proverOf S L cur) (chalOf S L cur)) := by
  have F := H.facts
  have hev := H.entryVars
  have hcl : 0 < p.columns.length := List.length_pos_iff.mpr F.cols_ne
  have hco : ∀ q ∈ h.ports, q.coordWords.length = L.coords := by
    intro q hq'
    have hp := F.ports q hq'
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp.1.2
    simp [Port.coordWords, ha, hp.1.1, F.coords]
  have hwd : ∀ q ∈ h.ports, ∀ w ∈ q.enWord :: q.coordWords, w < 2 ^ (h.strideVars - 6) := by
    intro q hq' w hw
    have hp := F.ports q hq'
    rcases List.mem_cons.mp hw with e | e
    · rw [e]; exact hp.2.1
    · exact hp.2.2 w e
  have hV := (verify_accepts_iff L p h H.parts H.hosts H.shared H.indexed (by rw [F.placement])
    (by rw [hev]; exact Nat.le_max_left _ _) (by unfold Link.rowDegree; omega)
    F.hvars F.pvars F.ports_ne hco hwd cur hq epos).mp hacc
  dsimp only [VChecks] at hV
  obtain ⟨cI, cT, cS0, cS1, cR, cH, cP, e1, e2, e3⟩ := hV
  have hS := c_eqs H
  rw [prover_eq H S cur]
  refine ⟨⟨?I, ?T, ?S, ?R, ?Hh, ?P⟩, ?E⟩
  case I =>
    show scRunNodes (TransparentVm.node (F := bin320))
        (fun pref => rndMsg (F := bin320) S ((pos L p h cur.apos cur.sblocks).a0 + 5) 2
          ((List.take (shapeOf L).c1 (chalOf S L cur) ++ pref).length - (shapeOf L).c1))
        (fun _ => 2) [] (run S L p h (pos L p h cur.apos cur.sblocks)).rv (One.V.rI (shapeOf L) (chalOf S L cur)) = _
    have hQ : (fun pref => rndMsg (F := bin320) S ((pos L p h cur.apos cur.sblocks).a0 + 5) 2
          ((List.take (shapeOf L).c1 (chalOf S L cur) ++ pref).length - (shapeOf L).c1)) =
        fun pref => rndMsg (F := bin320) S ((pos L p h cur.apos cur.sblocks).a0 + 5) 2 pref.length :=
      funext fun pref => by rw [len_pref (L := L) S cur _ (by omega)]
    rw [hQ, acc_rI H S cur]
    have hr : (run S L p h (pos L p h cur.apos cur.sblocks)).r =
        (List.range L.entryVars).map (roundCh (F := bin320) S (pos L p h cur.apos cur.sblocks).b1) := rfl
    rw [hr, scRun_rnd S _ _ 2 (by decide)]
    refine congrArg some ?_
    rw [TransparentSheetpan.eq_of_add_eq_zero cI]
    show _ * _ = CommRingOps.mul _ (One.V.mSent (shapeOf L) _ (chalOf S L cur))
    unfold One.V.mSent
    rw [acc_rI H S cur, acc_ga H S cur, acc_tb H S cur, sh_wk H, sh_C H]
    rw [← entry_eq _ _ _ _ _ _ _ (by simp [TransparentLinksSpec.run]) (by simp [TransparentLinksSpec.run]; have := F.w32; omega)
      (by rw [F.ncols]; exact hcl) (by rw [F.coords, F.ncols])]
    rfl
  case T =>
    show scRunNodes (TransparentVm.node (F := bin320))
        (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a2 2
          ((List.take ((shapeOf L).c2 + 1) (chalOf S L cur) ++ pref).length - ((shapeOf L).c2 + 1)))
        (fun _ => 2) [] (run S L p h (pos L p h cur.apos cur.sblocks)).tv
        (One.V.xt (shapeOf L) (chalOf S L cur)) = _
    have hQ : (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a2 2
          ((List.take ((shapeOf L).c2 + 1) (chalOf S L cur) ++ pref).length - ((shapeOf L).c2 + 1))) =
        fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a2 2 pref.length :=
      funext fun pref => by rw [len_pref (L := L) S cur _ (by omega)]
    rw [hQ, acc_xt H S cur]
    rw [rlc_one, rlc_one] at cT
    have hx : (run S L p h (pos L p h cur.apos cur.sblocks)).xt =
        (List.range (p.seg.vars - p.entryVars)).map
          (roundCh (F := bin320) S ((pos L p h cur.apos cur.sblocks).b1 + L.entryVars + 1)) := rfl
    rw [hx, scRun_rnd S _ _ 2 (by decide)]
    refine congrArg some ?_
    rw [TransparentSheetpan.eq_of_add_eq_zero cT]
    show _ * _ = CommRingOps.mul _ (One.V.wT (shapeOf L) (chalOf S L cur))
    unfold One.V.wT
    rw [acc_xt H S cur, acc_ga H S cur,
      linComb_pows _ _ _ (by rw [List.length_map, List.length_range, sh_C H, F.coords, F.ncols]; omega)]
    refine congrArg (CommRingOps.mul _) (congrArg (Dsig.Spine.rlc _) ?_)
    rw [sh_C H, F.ncols, ← map_range_getD _ p.columns]
    refine List.map_congr_left fun c hc => ?_
    have hc' : c < p.columns.length := List.mem_range.mp hc
    unfold One.V.colPt
    have hb : (shapeOf L).base c = p.columns.getD c 0 := by rw [shapeOf_eq H]; rfl
    rw [acc_tb H S cur, sh_sv H, sh_wk H, sh_tv H, hb]
    have hsv := F.sv6
    have hfit := F.fits
    rw [colW_eq _ _ _ _ _ _ (by simp [TransparentLinksSpec.run]) (by simp [TransparentLinksSpec.run]; omega)
      (by
        have h1 : p.columns.getD c 0 % 2 ^ p.slotVars < 2 ^ p.slotVars := Nat.mod_lt _ (Nat.two_pow_pos _)
        have h2 : 2 ^ p.slotVars = 64 * 2 ^ (p.slotVars - 6) := by
          rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, show 6 + (p.slotVars - 6) = p.slotVars by omega]
        exact Nat.div_lt_of_lt_mul (by omega))]
    rfl
  case S =>
    rw [sumL_pair] at cS0 cS1
    exact ⟨(TransparentSheetpan.eq_of_add_eq_zero cS0).symm, (TransparentSheetpan.eq_of_add_eq_zero cS1).symm⟩
  case R =>
    show scRunNodes (TransparentVm.node (F := bin320))
        (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a3 (shapeOf L).D
          ((List.take ((shapeOf L).c3 + 2) (chalOf S L cur) ++ pref).length - ((shapeOf L).c3 + 2)))
        (fun _ => (shapeOf L).D) [] (One.V.rowT (shapeOf L) _ (chalOf S L cur)) (One.V.rpt (shapeOf L) (chalOf S L cur)) = _
    have hQ : (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a3 (shapeOf L).D
          ((List.take ((shapeOf L).c3 + 2) (chalOf S L cur) ++ pref).length - ((shapeOf L).c3 + 2))) =
        fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a3 (shapeOf L).D pref.length :=
      funext fun pref => by rw [len_pref (L := L) S cur _ (by omega)]
    have hT : One.V.rowT (shapeOf L) (proverOf S L cur) (chalOf S L cur) =
        (run S L p h (pos L p h cur.apos cur.sblocks)).s0 + (run S L p h (pos L p h cur.apos cur.sblocks)).s1 *
          (run S L p h (pos L p h cur.apos cur.sblocks)).lam2 + (run S L p h (pos L p h cur.apos cur.sblocks)).lam *
          sumL ((eqTabL ((run S L p h (pos L p h cur.apos cur.sblocks)).tau.take h.portVars)).take h.ports.length) *
          wsum (run S L p h (pos L p h cur.apos cur.sblocks)).al (L.widths.zipIdx.map fun q =>
            prodL ((sliceV L (run S L p h (pos L p h cur.apos cur.sblocks)).r q.1 q.2).map fun x => x * (1 + x))) := by
      rw [prover_eq H S cur]
      unfold One.V.rowT One.V.ri
      rw [acc_al H S cur, acc_rI H S cur, acc_lam H S cur, acc_lam2 H S cur, acc_tau H S cur, sh_pv H, sh_P H]
      refine (rowT_eq L _ _ _ _ _ _ _ _ _ (by simp [TransparentLinksSpec.run]) ?_).symm
      have hlen : ((run S L p h (pos L p h cur.apos cur.sblocks)).tau.take h.portVars).length = h.portVars := by
        simp [TransparentLinksSpec.run, Host.rowVars]
      rw [hlen, Host.portVars]
      exact Nat.le_trans (Nat.le_max_left _ _) (le_pow_ceilLog2 _)
    rw [prover_eq H S cur] at hT
    rw [hQ, acc_rpt H S cur, hT]
    have hpt : (run S L p h (pos L p h cur.apos cur.sblocks)).pt =
        (List.range h.rowVars).map (roundCh (F := bin320) S ((pos L p h cur.apos cur.sblocks).b3 + 1)) := rfl
    rw [hpt, scRun_rnd S _ _ _ (by unfold One.Shape.D; omega)]
    refine congrArg some ?_
    rw [← hpt]
    show rndClaim (F := bin320) S _ _ L.rowDegree _ _ = _
    rw [TransparentSheetpan.eq_of_add_eq_zero cR]
    rw [show ∀ (a : BinExt320) l, prodL (a :: l) = a * prodL l from fun _ _ => rfl]
    refine mul_congr2 ?_ ?_
    rotate_left
    · rw [acc_tau H S cur]
      exact eq_zip (run S L p h (pos L p h cur.apos cur.sblocks)).tau (run S L p h (pos L p h cur.apos cur.sblocks)).pt
        (by simp [TransparentLinksSpec.run])
    unfold One.V.summ One.V.vEn One.V.vV One.V.vCh One.V.vMi One.V.vals
    rw [acc_mu H S cur, acc_al H S cur, acc_lam H S cur, acc_lam2 H S cur]
    exact summ_eq L.widths.length _ _ _ _ _ (by simp [TransparentLinksSpec.run])
      (by simp [TransparentLinksSpec.run])
  case Hh =>
    show scRunNodes (TransparentVm.node (F := bin320))
        (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a4 2
          ((List.take ((shapeOf L).c4 + 1) (chalOf S L cur) ++ pref).length - ((shapeOf L).c4 + 1)))
        (fun _ => 2) []
        (Dsig.Spine.rlc (One.V.βh (shapeOf L) (chalOf S L cur)) ((List.range 2).map fun col =>
          (run S L p h (pos L p h cur.apos cur.sblocks)).vals.getD col CommRingOps.zero))
        (One.V.xh (shapeOf L) (chalOf S L cur)) = _
    have hQ : (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a4 2
          ((List.take ((shapeOf L).c4 + 1) (chalOf S L cur) ++ pref).length - ((shapeOf L).c4 + 1))) =
        fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a4 2 pref.length :=
      funext fun pref => by rw [len_pref (L := L) S cur _ (by omega)]
    rw [hQ, acc_xh H S cur, acc_bh H S cur,
      range_getD_take _ _ (by simp [TransparentLinksSpec.run])]
    have hx : (run S L p h (pos L p h cur.apos cur.sblocks)).xh =
        (List.range h.strideVars).map (roundCh (F := bin320) S ((pos L p h cur.apos cur.sblocks).b3 + 1 + h.rowVars + 1)) := rfl
    rw [hx, scRun_rnd S _ _ 2 (by decide)]
    refine congrArg some ?_
    rw [TransparentSheetpan.eq_of_add_eq_zero cH]
    refine mul_congr2 rfl ?_
    have hpvl : ((run S L p h (pos L p h cur.apos cur.sblocks)).pt.take h.portVars).length = h.portVars := by
      simp [TransparentLinksSpec.run, Host.rowVars]
    have hgt : ∀ col, mle (One.V.gatherTab (shapeOf L) (chalOf S L cur) col) (run S L p h (pos L p h cur.apos cur.sblocks)).xh =
        gatherV (run S L p h (pos L p h cur.apos cur.sblocks)).tb
          (eqTabL ((run S L p h (pos L p h cur.apos cur.sblocks)).pt.take h.portVars))
          (run S L p h (pos L p h cur.apos cur.sblocks)).xh (h.ports.map fun q => q.enWord :: q.coordWords) col := by
      intro col
      unfold One.V.gatherTab
      rw [acc_tb H S cur, acc_rpt H S cur, sh_pv H, sh_P H]
      refine gather_eq _ _ _ (fun q => (shapeOf L).colW q col) h.ports.length col _ (by simp [TransparentLinksSpec.run])
        (by simp [TransparentLinksSpec.run]; exact F.st6)
        (by rw [hpvl, Host.portVars]; exact Nat.le_trans (Nat.le_max_left _ _) (le_pow_ceilLog2 _))
        (by simp) (fun q hq' => ?_) (fun q hq' => ?_)
      · have hwq : (List.map (fun q => q.enWord :: q.coordWords) h.ports).getD q [] =
            h.ports[q].enWord :: h.ports[q].coordWords := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq']; rfl
        rw [hwq, (colW_spec H q col hq').1]
      · have := (colW_spec H q col hq').2
        simpa [TransparentLinksSpec.run] using this
    unfold One.V.wH One.V.wV
    rw [acc_bh H S cur, acc_xh H S cur, acc_ga H S cur, sh_K H,
      linComb_pows _ _ _ (by rw [List.length_map, List.length_range]; exact Nat.le_refl _)]
    simp only [hgt]
  case P =>
    show scRunNodes (TransparentVm.node (F := bin320))
        (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a5 2
          ((List.take ((shapeOf L).c5 + 1) (chalOf S L cur) ++ pref).length - ((shapeOf L).c5 + 1)))
        (fun _ => 2) []
        (Dsig.Spine.rlc (One.V.βp (shapeOf L) (chalOf S L cur)) ((List.range (shapeOf L).d).flatMap fun i =>
          [(run S L p h (pos L p h cur.apos cur.sblocks)).vals.getD (2 + i) CommRingOps.zero,
           (run S L p h (pos L p h cur.apos cur.sblocks)).vals.getD (2 + (shapeOf L).d + i)
             CommRingOps.zero]))
        (One.V.xp (shapeOf L) (chalOf S L cur)) = _
    have hQ : (fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a5 2
          ((List.take ((shapeOf L).c5 + 1) (chalOf S L cur) ++ pref).length - ((shapeOf L).c5 + 1))) =
        fun pref => rndMsg (F := bin320) S (pos L p h cur.apos cur.sblocks).a5 2 pref.length :=
      funext fun pref => by rw [len_pref (L := L) S cur _ (by omega)]
    have hd : (shapeOf L).d = L.widths.length := rfl
    rw [hQ, acc_xp H S cur, acc_bp H S cur, hd,
      ptrVals_eq _ L.widths.length (by simp [TransparentLinksSpec.run])]
    have hx : (run S L p h (pos L p h cur.apos cur.sblocks)).xp =
        (List.range 6).map (roundCh (F := bin320) S ((pos L p h cur.apos cur.sblocks).b3 + 1 + h.rowVars + 1 + h.strideVars + 1)) :=
      rfl
    rw [hx, scRun_rnd S _ _ 2 (by decide)]
    refine congrArg some ?_
    rw [TransparentSheetpan.eq_of_add_eq_zero cP]
    refine mul_congr2 rfl ?_
    unfold One.V.wP One.V.ptrPts
    rw [acc_bp H S cur, acc_xp H S cur]
    refine congrArg (Dsig.Spine.rlc _) ?_
    rw [List.map_flatMap, zipIdx_eq_range, List.flatMap_map]
    refine flatMap_congr' _ fun i hi => ?_
    have hi' : i < L.widths.length := List.mem_range.mp hi
    unfold One.V.ri One.V.tail
    rw [acc_rI H S cur]
    have hwd : L.widths.getD i 0 ≤ 6 := F.wd6 _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi')
    have hsl : (sliceV L (run S L p h (pos L p h cur.apos cur.sblocks)).r (L.widths.getD i 0) i).length =
        L.widths.getD i 0 := by
      have := sum_take_getD_le L.widths i hi'
      have hrl : (run S L p h (pos L p h cur.apos cur.sblocks)).r.length = L.entryVars := by
        show List.length (List.map _ (List.range _)) = _; simp
      rw [sliceV, List.length_take, List.length_drop, hrl, Link.chunkShift]
      rw [F.wsum, ← hev] at this; omega
    have hxl : (run S L p h (pos L p h cur.apos cur.sblocks)).xp.length = 6 := by
      show List.length (List.map _ (List.range _)) = _; simp
    obtain ⟨hd', hm⟩ := ptr_eq _ _ _ (L.chunkOffset i / 2 ^ L.widths.getD i 0) hsl hwd hxl
    show ptrW L (run S L p h (pos L p h cur.apos cur.sblocks)).r (run S L p h (pos L p h cur.apos cur.sblocks)).xp
        (L.widths.getD i 0) i =
      [mle (eqTab (sliceV L (run S L p h (pos L p h cur.apos cur.sblocks)).r (L.widths.getD i 0) i ++
          One.bitsPt (L.chunkOffset i / 2 ^ L.widths.getD i 0) (6 - L.widths.getD i 0)))
          (run S L p h (pos L p h cur.apos cur.sblocks)).xp,
        mle (eqTab (mirrorPt (sliceV L (run S L p h (pos L p h cur.apos cur.sblocks)).r (L.widths.getD i 0) i) ++
          One.bitsPt (L.chunkOffset i / 2 ^ L.widths.getD i 0) (6 - L.widths.getD i 0)))
          (run S L p h (pos L p h cur.apos cur.sblocks)).xp]
    rw [hd', hm]
    unfold ptrW
    rw [Nat.shiftRight_eq_div_pow]
  case E =>
    rw [← prover_eq H S cur]
    have hpd : L.parts.headD default = p := by rw [H.parts]; rfl
    have hhd : L.hosts.headD default = h := by rw [H.hosts]; rfl
    unfold claimsOf
    simp only [hpd, hhd]
    have l1 : One.V.ptT (shapeOf L) (chalOf S L cur) ++ One.bitsPt p.seg.sel (L.bitVars - p.seg.vars) ++
        [One.V.tbv (shapeOf L) (proverOf S L cur) (chalOf S L cur)] =
        pointV p.slotVars ((run S L p h (pos L p h cur.apos cur.sblocks)).r.take p.entryVars)
          (run S L p h (pos L p h cur.apos cur.sblocks)).xt ++ bitsV p.seg.sel (L.bitVars - p.seg.vars) ++
          [(run S L p h (pos L p h cur.apos cur.sblocks)).tbv] := by
      unfold One.V.ptT
      rw [acc_xt H S cur, acc_rI H S cur, sh_sv H, sh_wk H, bitsV_eq, prover_eq H S cur]; rfl
    have l2 : One.V.ptH (shapeOf L) (chalOf S L cur) ++ One.bitsPt h.seg.sel (L.bitVars - h.seg.vars) ++
        [One.V.hbv (shapeOf L) (proverOf S L cur) (chalOf S L cur)] =
        pointV h.strideVars ((run S L p h (pos L p h cur.apos cur.sblocks)).pt.drop h.portVars)
          (run S L p h (pos L p h cur.apos cur.sblocks)).xh ++ bitsV h.seg.sel (L.bitVars - h.seg.vars) ++
          [(run S L p h (pos L p h cur.apos cur.sblocks)).hbv] := by
      unfold One.V.ptH
      rw [acc_xh H S cur, acc_rpt H S cur, sh_pv H, bitsV_eq, prover_eq H S cur,
        pointV_full _ _ _ (by show List.length (List.map _ (List.range _)) = _; simp)]; rfl
    have l3 : One.V.ptP (shapeOf L) (chalOf S L cur) ++ One.bitsPt h.ptrSeg.sel (L.bitVars - h.ptrSeg.vars) ++
        [One.V.pbv (shapeOf L) (proverOf S L cur) (chalOf S L cur)] =
        pointV 6 (run S L p h (pos L p h cur.apos cur.sblocks)).pt
          (run S L p h (pos L p h cur.apos cur.sblocks)).xp ++ bitsV h.ptrSeg.sel (L.bitVars - h.ptrSeg.vars) ++
          [(run S L p h (pos L p h cur.apos cur.sblocks)).pbv] := by
      unfold One.V.ptP
      rw [acc_xp H S cur, acc_rpt H S cur, bitsV_eq, prover_eq H S cur,
        pointV_full _ _ _ (by show List.length (List.map _ (List.range _)) = _; simp)]; rfl
    rw [l1, l2, l3]
    exact ⟨e1, e2, e3, trivial⟩

#assert_std_axioms verify_refines

end PanZk.Zkvm.TransparentLinksSound

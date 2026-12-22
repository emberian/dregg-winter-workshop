import PanZk.Zkvm.TransparentLinksSound
import Dsig.Piop.PointerLinkOneBinExt

/-! # The pointer link's lowered verifier rows and the model's soundness

`TransparentSheetpanEmit` lowers `TransparentLinks.verify L`, built from a fresh duplex (`progOf`), to
the rows of a `dsig-sheetpan` piece; `TransparentSheetpan.lower_sound` says rows that hold, with their
input cells and public words, make the program accept its streams. This file composes that with
`TransparentLinksSound.verify_refines` and the model's soundness at the consumers' shape.

* `mle_lift`: `Layout::lift` — the slab's extension at a segment point followed by the bits of the
  segment's block is the segment's extension (`segWords`) at the point.
* `accepts_congr`: the model's verdict and claimed values depend on the prover only at the prefixes of
  the challenges it reads.
* `streamsOf L P u W`: the streams of a model prover `P` at challenges `u` (its messages fitted to the
  lengths the transcript carries, `fitP`, as five-word cells; the challenges at the offsets the program
  draws them; the claims true of the slab `W`, six words a value). `chal_streams`: the program's
  challenges read from them are `u`; `streams_agree`: its prover agrees with `fitP P` at every prefix
  of `u` the model reads; `values_true`, `claims_lift`: the values it exports are the segments'
  extensions at the model's points.
* **`lowered_sound`**: if the lowered rows hold on a segment with `streamsOf L P u W`, the model accepts
  `fitP P` at `u` and its claims hold on the segment tables of `W` (`tablesOf`).
* **`lowered_count`**: when the segment tables of `W` do not satisfy the pointer relation (`One.Good`),
  the tuples `u` over `GF(2^320)` for which the lowered rows hold on some segment are at most
  `errorNumerator / 2^320` of all, by `One.pointer_link_sound_binExt` for `fitP P`.

The emitted shapes satisfy `OneShape` and the widths hypothesis (`TransparentLinksSoundShapes`). -/

namespace PanZk.Zkvm.TransparentLinksLowered

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentVmSumcheck PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling
open PanZk.Zkvm.TransparentLinks PanZk.Zkvm.TransparentLinksSpec PanZk.Zkvm.TransparentLinksSound
open Dsig.BinField Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink
open PanZk.Zkvm.BinExtVole (limbOf)

set_option autoImplicit false

/-! ## The lift -/

/-- The words of a segment of the slab `W`: its block `sel` of `2^vars` bits. -/
def segWords (W : Nat → Nat) (s : Seg) : Nat → Nat := fun j => W (s.sel * 2 ^ (s.vars - 6) + j)

/-- **`Layout::lift`.** The slab's extension at a segment point followed by the bits of the
segment's block is the segment's extension at the point. -/
theorem mle_lift (W : Nat → Nat) (s : Seg) (bv : Nat) (pt : List BinExt320) (hpt : pt.length = s.vars)
    (h6 : 6 ≤ s.vars) (hsel : s.sel < 2 ^ (bv - s.vars)) :
    mle (One.bits W) (pt ++ One.bitsPt s.sel (bv - s.vars)) = mle (One.bits (segWords W s)) pt := by
  rw [One.mle_bitsPt_right _ _ _ _ hsel, hpt]
  refine mle_congr _ fun lo hlo => ?_
  rw [hpt] at hlo
  have e : 2 ^ s.vars = 64 * 2 ^ (s.vars - 6) := by
    rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, show 6 + (s.vars - 6) = s.vars by omega]
  unfold One.bits segWords
  rw [e]
  have h1 : (lo + 64 * 2 ^ (s.vars - 6) * s.sel) / 64 = s.sel * 2 ^ (s.vars - 6) + lo / 64 := by
    rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]; rw [Nat.mul_comm]; omega
  have h2 : (lo + 64 * 2 ^ (s.vars - 6) * s.sel) % 64 = lo % 64 := by
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [h1, h2]

/-! ## Streams of field values -/

/-- A stream of field values in cells of `k ≥ 5` words: cell `i` holds value `i`'s five limbs. -/
def cells (k : Nat) (f : Nat → BinExt320) : Nat → BitVec 64 := fun off => BitVec.ofNat 64 (limbOf (f (off / k)) (off % k))

theorem extAt_cells (k : Nat) (hk : 5 ≤ k) (f : Nat → BinExt320) (S : Streams) (s i : Nat) (hS : S s = cells k f) :
    extAt (F := bin320) S s (k * i) = f i := by
  rw [extAt_bin320]
  rw [hS]
  unfold cells
  have hd : ∀ l, l < k → (k * i + l) / k = i := fun l hl => by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hl]; omega
  have hm : ∀ l, l < k → (k * i + l) % k = l := fun l hl => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  rw [show k * i = k * i + 0 from rfl, hd 0 (by omega), hm 0 (by omega), hd 1 (by omega), hm 1 (by omega),
    hd 2 (by omega), hm 2 (by omega), hd 3 (by omega), hm 3 (by omega), hd 4 (by omega), hm 4 (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (TransparentSheetpan.limbOf_lt _ _)]
  exact TransparentSheetpan.ofWords_limbOf _

/-! ## The model depends on the prover only at the challenges' prefixes -/

section Congr

variable {R : Type} [LawfulField R]

theorem scRun_congr (node : Nat → R) (Q Q' : List R → List R) (deg : Nat → Nat) :
    ∀ (rs pref : List R) (c : R), (∀ i, i < rs.length → Q (pref ++ rs.take i) = Q' (pref ++ rs.take i)) →
      scRunNodes node Q deg pref c rs = scRunNodes node Q' deg pref c rs
  | [], _, _, _ => rfl
  | r :: rs, pref, c, h => by
    have h0 : Q pref = Q' pref := by simpa using h 0 (by simp)
    simp only [scRunNodes, h0]
    split
    · exact scRun_congr node Q Q' deg rs (pref ++ [r]) _ fun i hi => by
        have := h (i + 1) (by simp; omega)
        simpa [List.take_succ_cons] using this
    · rfl

omit [LawfulField R] in
theorem take_seg (u : List R) (m k i : Nat) (hi : i ≤ k) : u.take m ++ (Twist.seg u m k).take i = u.take (m + i) := by
  unfold Twist.seg
  rw [List.take_take, Nat.min_eq_left hi, List.take_add]

/-- **Congruence.** Two provers whose messages agree at the prefixes of `u` the verifier reads
have the same verdict at `u` and send the same claimed values. -/
theorem accepts_congr (Sh : One.Shape) (P P' : One.Prover R) (node : Nat → R) (u : List R) (hu : u.length = Sh.N)
    (hrv : P.rv (u.take Sh.c1) = P'.rv (u.take Sh.c1))
    (hidx : ∀ i, i < Sh.w → P.idx (u.take (Sh.c1 + i)) = P'.idx (u.take (Sh.c1 + i)))
    (htv : P.tvals (u.take Sh.c2) = P'.tvals (u.take Sh.c2))
    (hacc : P.access (u.take Sh.c2) = P'.access (u.take Sh.c2))
    (htb : ∀ i, i < Sh.ft → P.tb (u.take (Sh.c2 + 1 + i)) = P'.tb (u.take (Sh.c2 + 1 + i)))
    (htbv : P.tbv (u.take Sh.c3) = P'.tbv (u.take Sh.c3))
    (hsh : P.shares (u.take Sh.c3) = P'.shares (u.take Sh.c3))
    (hrow : ∀ i, i < Sh.n → P.row (u.take (Sh.c3 + 2 + i)) = P'.row (u.take (Sh.c3 + 2 + i)))
    (hvals : P.vals (u.take Sh.c4) = P'.vals (u.take Sh.c4))
    (hhb : ∀ i, i < Sh.st → P.hb (u.take (Sh.c4 + 1 + i)) = P'.hb (u.take (Sh.c4 + 1 + i)))
    (hhbv : P.hbv (u.take Sh.c5) = P'.hbv (u.take Sh.c5))
    (hpb : ∀ i, i < 6 → P.pb (u.take (Sh.c5 + 1 + i)) = P'.pb (u.take (Sh.c5 + 1 + i)))
    (hpbv : P.pbv (u.take Sh.N) = P'.pbv (u.take Sh.N)) :
    (One.V.Accepts Sh P node u ↔ One.V.Accepts Sh P' node u) ∧ One.V.tbv Sh P u = One.V.tbv Sh P' u ∧
      One.V.hbv Sh P u = One.V.hbv Sh P' u ∧ One.V.pbv Sh P u = One.V.pbv Sh P' u := by
  have hc : Sh.c1 + Sh.w ≤ Sh.N ∧ Sh.c2 + 1 + Sh.ft ≤ Sh.N ∧ Sh.c3 + 2 + Sh.n ≤ Sh.N ∧ Sh.c4 + 1 + Sh.st ≤ Sh.N ∧
      Sh.c5 + 1 + 6 ≤ Sh.N := by
    simp only [One.Shape.N, One.Shape.c5, One.Shape.c4, One.Shape.c3, One.Shape.c2]; omega
  have run_eq : ∀ (f g : List R → List R) (m k : Nat) (deg : Nat → Nat) (c : R), m + k ≤ Sh.N →
      (∀ i, i < k → f (u.take (m + i)) = g (u.take (m + i))) →
      scRunNodes node (fun pref => f (u.take m ++ pref)) deg [] c (Twist.seg u m k) =
        scRunNodes node (fun pref => g (u.take m ++ pref)) deg [] c (Twist.seg u m k) := by
    intro f g m k deg c hmk hfg
    refine scRun_congr node _ _ deg _ [] c fun i hi => ?_
    have hl : (Twist.seg u m k).length = k := by unfold Twist.seg; simp; omega
    rw [hl] at hi
    simp only [List.nil_append]
    rw [take_seg u m k i (by omega)]
    exact hfg i hi
  have hco : One.V.vCo Sh P u = One.V.vCo Sh P' u := by funext c; simp [One.V.vCo, One.V.vals, hvals]
  have hch : One.V.vCh Sh P u = One.V.vCh Sh P' u := by funext c; simp [One.V.vCh, One.V.vals, hvals]
  have hmi : One.V.vMi Sh P u = One.V.vMi Sh P' u := by funext c; simp [One.V.vMi, One.V.vals, hvals]
  refine ⟨?_, htbv, hhbv, hpbv⟩
  unfold One.V.Accepts One.V.ChkI One.V.ChkT One.V.ChkS One.V.ChkR One.V.ChkH One.V.ChkP One.V.runI One.V.runT
    One.V.runR One.V.runH One.V.runP One.V.rI One.V.xt One.V.rpt One.V.xh One.V.xp
  rw [run_eq P.idx P'.idx _ _ _ _ hc.1 hidx, run_eq P.tb P'.tb _ _ _ _ hc.2.1 htb,
    run_eq P.row P'.row _ _ _ _ hc.2.2.1 hrow, run_eq P.hb P'.hb _ _ _ _ hc.2.2.2.1 hhb,
    run_eq P.pb P'.pb _ _ _ _ hc.2.2.2.2 hpb]
  simp only [One.V.rvM, One.V.tv, One.V.acc, One.V.tbv, One.V.shr, One.V.vals, One.V.hbv, One.V.pbv, One.V.mSent,
    One.V.rowT, One.V.summ, One.V.vEn, One.V.ptrVals, hco, hch, hmi, hrv, htv, hacc, htbv, hsh,
    hvals, hhbv, hpbv]

end Congr

/-! ## The streams of a model prover -/

/-- A message fitted to `d` values: the transcript carries exactly `d`. -/
def fitL (d : Nat) (l : List BinExt320) : List BinExt320 := (l ++ List.replicate d 0).take d

theorem fitL_length (d : Nat) (l : List BinExt320) : (fitL d l).length = d := by simp [fitL]

theorem fitL_of_length (d : Nat) (l : List BinExt320) (h : l.length = d) : fitL d l = l := by
  simp [fitL, ← h]

/-- The prover whose messages are `P`'s fitted to the lengths the transcript carries; a prover whose
messages have those lengths is its own fit (`fitL_of_length`). -/
def fitP (Sh : One.Shape) (P : One.Prover BinExt320) : One.Prover BinExt320 :=
  { P with
    idx := fun q => fitL 2 (P.idx q), tvals := fun q => fitL Sh.C (P.tvals q), tb := fun q => fitL 2 (P.tb q),
    row := fun q => fitL Sh.D (P.row q), vals := fun q => fitL (1 + Sh.K + 2 * Sh.d) (P.vals q),
    hb := fun q => fitL 2 (P.hb q), pb := fun q => fitL 2 (P.pb q) }

/-- The absorbed values in order, value `j` in cell `j` (words `5 j .. 5 j + 4`): `rv`, the index
rounds, the part's values, `access`, the target rounds, its value, the shares, the row rounds, the
row values, the host rounds, its value, the pointer rounds, its value. -/
def absVal (Sh : One.Shape) (P : One.Prover BinExt320) (u : List BinExt320) (j : Nat) : BinExt320 :=
  let iTv := 1 + 2 * Sh.w
  let iAcc := iTv + Sh.C
  let iTb := iAcc + 1
  let iTbv := iTb + 2 * Sh.ft
  let iSh := iTbv + 1
  let iRow := iSh + 2
  let iVals := iRow + Sh.D * Sh.n
  let iHb := iVals + (1 + Sh.K + 2 * Sh.d)
  let iHbv := iHb + 2 * Sh.st
  let iPb := iHbv + 1
  let iPbv := iPb + 12
  if j = 0 then P.rv (u.take Sh.c1)
  else if j < iTv then (fitL 2 (P.idx (u.take (Sh.c1 + (j - 1) / 2)))).getD ((j - 1) % 2) 0
  else if j < iAcc then (fitL Sh.C (P.tvals (u.take Sh.c2))).getD (j - iTv) 0
  else if j = iAcc then P.access (u.take Sh.c2)
  else if j < iTbv then (fitL 2 (P.tb (u.take (Sh.c2 + 1 + (j - iTb) / 2)))).getD ((j - iTb) % 2) 0
  else if j = iTbv then P.tbv (u.take Sh.c3)
  else if j = iSh then (P.shares (u.take Sh.c3)).1
  else if j = iSh + 1 then (P.shares (u.take Sh.c3)).2
  else if j < iVals then (fitL Sh.D (P.row (u.take (Sh.c3 + 2 + (j - iRow) / Sh.D)))).getD ((j - iRow) % Sh.D) 0
  else if j < iHb then (fitL (1 + Sh.K + 2 * Sh.d) (P.vals (u.take Sh.c4))).getD (j - iVals) 0
  else if j < iHbv then (fitL 2 (P.hb (u.take (Sh.c4 + 1 + (j - iHb) / 2)))).getD ((j - iHb) % 2) 0
  else if j = iHbv then P.hbv (u.take Sh.c5)
  else if j < iPbv then (fitL 2 (P.pb (u.take (Sh.c5 + 1 + (j - iPb) / 2)))).getD ((j - iPb) % 2) 0
  else P.pbv (u.take Sh.N)

/-- The drawn words: the coins of `bind` in consecutive cells from word `0`, then one call of 17 words
per later challenge (and `λ₂` five words after `λ`), as the program reads them from a fresh duplex. -/
def drawWord (Sh : One.Shape) (u : List BinExt320) (off : Nat) : BitVec 64 :=
  let b1 := (5 * Sh.c1 + 16) / 17
  let kl : Nat × Nat :=
    if off < 17 * b1 then (off / 5, off % 5)
    else if off / 17 - b1 < Sh.c3 - Sh.c1 then (Sh.c1 + (off / 17 - b1), off % 17)
    else if off / 17 - b1 = Sh.c3 - Sh.c1 then
      (if off % 17 < 5 then (Sh.c3, off % 17) else (Sh.c3 + 1, off % 17 - 5))
    else (Sh.c1 + (off / 17 - b1) + 1, off % 17)
  BitVec.ofNat 64 (limbOf (u.getD kl.1 0) kl.2)

/-- The lifted points of the three claims at the challenges `u`. -/
def claimPts (L : Link) (u : List BinExt320) : List (List BinExt320) :=
  let Sh := shapeOf L
  let p := L.parts.headD default
  let h := L.hosts.headD default
  [One.V.ptT Sh u ++ One.bitsPt p.seg.sel (L.bitVars - p.seg.vars),
   One.V.ptH Sh u ++ One.bitsPt h.seg.sel (L.bitVars - h.seg.vars),
   One.V.ptP Sh u ++ One.bitsPt h.ptrSeg.sel (L.bitVars - h.ptrSeg.vars)]

/-- The three claims as they are true of the slab `W`: each point with the slab's extension there. -/
def trueClaims (L : Link) (u : List BinExt320) (W : Nat → Nat) : List (List BinExt320) :=
  (claimPts L u).map fun pt => pt ++ [mle (One.bits W) pt]

/-- **The streams of a model prover.** Stream 0: `P`'s messages at `u`'s prefixes, fitted to their
lengths; stream 1: the challenges `u`; stream 2: the claims true of the slab `W`, six words a value. -/
def streamsOf (L : Link) (P : One.Prover BinExt320) (u : List BinExt320) (W : Nat → Nat) : Streams :=
  fun s => if s = 0 then cells 5 (absVal (shapeOf L) P u)
    else if s = 1 then drawWord (shapeOf L) u
    else cells 6 fun i => ((trueClaims L u W).flatten).getD i 0

theorem extAt_limbs (S : Streams) (s off : Nat) (x : BinExt320)
    (h : ∀ l, l < 5 → S s (off + l) = BitVec.ofNat 64 (limbOf x l)) : extAt (F := bin320) S s off = x := by
  rw [extAt_bin320]
  rw [show off = off + 0 from rfl, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (TransparentSheetpan.limbOf_lt _ _)]
  exact TransparentSheetpan.ofWords_limbOf _

section AbsVal

variable (Sh : One.Shape) (P : One.Prover BinExt320) (u : List BinExt320)

theorem av_rv : absVal Sh P u 0 = P.rv (u.take Sh.c1) := by simp [absVal]

theorem av_idx (i k : Nat) (hi : i < Sh.w) (hk : k < 2) :
    absVal Sh P u (1 + 2 * i + k) = (fitL 2 (P.idx (u.take (Sh.c1 + i)))).getD k 0 := by
  simp only [absVal, show ¬ 1 + 2 * i + k = 0 by omega, show 1 + 2 * i + k < 1 + 2 * Sh.w by omega, ↓reduceIte,
    show (1 + 2 * i + k - 1) / 2 = i by omega, show (1 + 2 * i + k - 1) % 2 = k by omega]

theorem av_tv (k : Nat) (hk : k < Sh.C) :
    absVal Sh P u (1 + 2 * Sh.w + k) = (fitL Sh.C (P.tvals (u.take Sh.c2))).getD k 0 := by
  simp only [absVal, show ¬ 1 + 2 * Sh.w + k = 0 by omega, show ¬ 1 + 2 * Sh.w + k < 1 + 2 * Sh.w by omega,
    show 1 + 2 * Sh.w + k < 1 + 2 * Sh.w + Sh.C by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem av_acc : absVal Sh P u (1 + 2 * Sh.w + Sh.C) = P.access (u.take Sh.c2) := by
  simp only [absVal, show ¬ 1 + 2 * Sh.w + Sh.C = 0 by omega, show ¬ 1 + 2 * Sh.w + Sh.C < 1 + 2 * Sh.w by omega,
    Nat.lt_irrefl, ↓reduceIte]

theorem av_tb (i k : Nat) (hi : i < Sh.ft) (hk : k < 2) :
    absVal Sh P u (1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k) = (fitL 2 (P.tb (u.take (Sh.c2 + 1 + i)))).getD k 0 := by
  simp only [absVal, show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k = 0 by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k < 1 + 2 * Sh.w by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k < 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k = 1 + 2 * Sh.w + Sh.C by omega,
    show 1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k < 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega, ↓reduceIte,
    show (1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k - (1 + 2 * Sh.w + Sh.C + 1)) / 2 = i by omega,
    show (1 + 2 * Sh.w + Sh.C + 1 + 2 * i + k - (1 + 2 * Sh.w + Sh.C + 1)) % 2 = k by omega]

/-- The cell of the target batch's value. -/
def iTbv (Sh : One.Shape) : Nat := 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft

theorem av_tbv : absVal Sh P u (iTbv Sh) = P.tbv (u.take Sh.c3) := by
  unfold iTbv
  simp only [absVal, show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft = 0 by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft < 1 + 2 * Sh.w by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft < 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft = 1 + 2 * Sh.w + Sh.C by omega, Nat.lt_irrefl, ↓reduceIte]

theorem av_s0 : absVal Sh P u (iTbv Sh + 1) = (P.shares (u.take Sh.c3)).1 := by
  unfold iTbv
  simp only [absVal, show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 = 0 by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 < 1 + 2 * Sh.w by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 < 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 = 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 < 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 = 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega, ↓reduceIte]

theorem av_s1 : absVal Sh P u (iTbv Sh + 2) = (P.shares (u.take Sh.c3)).2 := by
  unfold iTbv
  simp only [absVal, show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 = 0 by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 < 1 + 2 * Sh.w by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 < 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 = 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 < 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 = 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega,
    show ¬ 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 2 = 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 by omega, ↓reduceIte]

/-- The generic tail of `absVal` past the shares, for an index `j ≥ iTbv + 3`. -/
theorem av_tail (j : Nat) (hj : iTbv Sh + 3 ≤ j) :
    absVal Sh P u j =
      if j < iTbv Sh + 3 + Sh.D * Sh.n then
        (fitL Sh.D (P.row (u.take (Sh.c3 + 2 + (j - (iTbv Sh + 3)) / Sh.D)))).getD ((j - (iTbv Sh + 3)) % Sh.D) 0
      else if j < iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d) then
        (fitL (1 + Sh.K + 2 * Sh.d) (P.vals (u.take Sh.c4))).getD (j - (iTbv Sh + 3 + Sh.D * Sh.n)) 0
      else if j < iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d) + 2 * Sh.st then
        (fitL 2 (P.hb (u.take (Sh.c4 + 1 + (j - (iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d))) / 2)))).getD
          ((j - (iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d))) % 2) 0
      else if j = iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d) + 2 * Sh.st then P.hbv (u.take Sh.c5)
      else if j < iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d) + 2 * Sh.st + 1 + 12 then
        (fitL 2 (P.pb (u.take (Sh.c5 + 1 + (j - (iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d) + 2 * Sh.st + 1)) / 2)))).getD
          ((j - (iTbv Sh + 3 + Sh.D * Sh.n + (1 + Sh.K + 2 * Sh.d) + 2 * Sh.st + 1)) % 2) 0
      else P.pbv (u.take Sh.N) := by
  unfold iTbv at *
  simp only [absVal, show ¬ j = 0 by omega, show ¬ j < 1 + 2 * Sh.w by omega, show ¬ j < 1 + 2 * Sh.w + Sh.C by omega,
    show ¬ j = 1 + 2 * Sh.w + Sh.C by omega, show ¬ j < 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega,
    show ¬ j = 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft by omega, show ¬ j = 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 by omega,
    show ¬ j = 1 + 2 * Sh.w + Sh.C + 1 + 2 * Sh.ft + 1 + 1 by omega, ↓reduceIte]

end AbsVal

section Read

variable {L : Link} {p : Part} {h : Host} (H : OneShape L p h) (P : One.Prover BinExt320) (u : List BinExt320)
  (W : Nat → Nat)
include H

theorem pos_b1 : (pos L p h 0 0).b1 = (5 * (shapeOf L).c1 + 16) / 17 := by
  show 0 + _ = _; rw [Nat.zero_add, (c_eqs H).1]

theorem pos_b3 : (pos L p h 0 0).b3 = (pos L p h 0 0).b1 + ((shapeOf L).c3 - (shapeOf L).c1) := by
  have := (c_eqs H).2.2.1
  show (pos L p h 0 0).b1 + L.entryVars + 1 + (p.seg.vars - p.entryVars) = _
  omega

/-- **The challenges read back.** -/
theorem coin_streams (k : Nat) : coin (streamsOf L P u W) L {} k = u.getD k 0 := by
  have hc := c_eqs H
  have hb1 := pos_b1 H
  have hb3 := pos_b3 H
  have hS1 : (streamsOf L P u W) 1 = drawWord (shapeOf L) u := rfl
  have h17 : 5 * (shapeOf L).c1 ≤ 17 * ((5 * (shapeOf L).c1 + 16) / 17) := by omega
  by_cases k1 : k < (shapeOf L).c1
  · rw [coin_lo H _ _ k k1]
    refine extAt_limbs _ _ _ _ fun l hl => ?_
    rw [hS1]; unfold drawWord
    have e0 : 17 * ({} : Cursor).sblocks + 5 * k + l < 17 * ((5 * (shapeOf L).c1 + 16) / 17) := by
      show 17 * 0 + 5 * k + l < _; omega
    have e1 : (17 * ({} : Cursor).sblocks + 5 * k + l) / 5 = k := by show (17 * 0 + 5 * k + l) / 5 = k; omega
    have e2 : (17 * ({} : Cursor).sblocks + 5 * k + l) % 5 = l := by show (17 * 0 + 5 * k + l) % 5 = l; omega
    simp only [e0, e1, e2, ↓reduceIte]
  have hcur : ({} : Cursor).apos = 0 ∧ ({} : Cursor).sblocks = 0 := ⟨rfl, rfl⟩
  by_cases k3 : k ≤ (shapeOf L).c3
  · rw [coin_mid H _ _ k (by omega) k3, hcur.1, hcur.2, hb1]
    refine extAt_limbs _ _ _ _ fun l hl => ?_
    rw [hS1]; unfold drawWord
    have e0 : ¬ 17 * ((5 * (shapeOf L).c1 + 16) / 17 + (k - (shapeOf L).c1)) + l <
        17 * ((5 * (shapeOf L).c1 + 16) / 17) := by omega
    have e1 : (17 * ((5 * (shapeOf L).c1 + 16) / 17 + (k - (shapeOf L).c1)) + l) / 17 -
        (5 * (shapeOf L).c1 + 16) / 17 = k - (shapeOf L).c1 := by omega
    have e2 : (17 * ((5 * (shapeOf L).c1 + 16) / 17 + (k - (shapeOf L).c1)) + l) % 17 = l := by omega
    simp only [e0, e1, e2, ↓reduceIte]
    by_cases kk : k - (shapeOf L).c1 < (shapeOf L).c3 - (shapeOf L).c1
    · simp only [kk, ↓reduceIte, show (shapeOf L).c1 + (k - (shapeOf L).c1) = k by omega]
    · simp only [↓reduceIte, hl, Nat.lt_irrefl, show k = (shapeOf L).c3 by omega]
  by_cases k31 : k = (shapeOf L).c3 + 1
  · subst k31
    rw [coin_31 H, hcur.1, hcur.2, hb3, hb1]
    refine extAt_limbs _ _ _ _ fun l hl => ?_
    rw [hS1]; unfold drawWord
    have e0 : ¬ 17 * ((5 * (shapeOf L).c1 + 16) / 17 + ((shapeOf L).c3 - (shapeOf L).c1)) + 5 + l <
        17 * ((5 * (shapeOf L).c1 + 16) / 17) := by omega
    have e1 : (17 * ((5 * (shapeOf L).c1 + 16) / 17 + ((shapeOf L).c3 - (shapeOf L).c1)) + 5 + l) / 17 -
        (5 * (shapeOf L).c1 + 16) / 17 = (shapeOf L).c3 - (shapeOf L).c1 := by omega
    have e2 : (17 * ((5 * (shapeOf L).c1 + 16) / 17 + ((shapeOf L).c3 - (shapeOf L).c1)) + 5 + l) % 17 = 5 + l := by
      omega
    simp only [e0, e1, e2, ↓reduceIte, Nat.lt_irrefl, show ¬ 5 + l < 5 by omega, Nat.add_sub_cancel_left]
  · rw [coin_hi H _ _ k (by omega), hcur.1, hcur.2, hb3, hb1]
    refine extAt_limbs _ _ _ _ fun l hl => ?_
    rw [hS1]; unfold drawWord
    have e0 : ¬ 17 * ((5 * (shapeOf L).c1 + 16) / 17 + ((shapeOf L).c3 - (shapeOf L).c1) +
        (k - (shapeOf L).c3 - 1)) + l < 17 * ((5 * (shapeOf L).c1 + 16) / 17) := by omega
    have e1 : (17 * ((5 * (shapeOf L).c1 + 16) / 17 + ((shapeOf L).c3 - (shapeOf L).c1) + (k - (shapeOf L).c3 - 1)) +
        l) / 17 - (5 * (shapeOf L).c1 + 16) / 17 = k - (shapeOf L).c1 - 1 := by omega
    have e2 : (17 * ((5 * (shapeOf L).c1 + 16) / 17 + ((shapeOf L).c3 - (shapeOf L).c1) + (k - (shapeOf L).c3 - 1)) +
        l) % 17 = l := by omega
    simp only [e0, e1, e2, ↓reduceIte, show ¬ k - (shapeOf L).c1 - 1 < (shapeOf L).c3 - (shapeOf L).c1 by omega,
      show ¬ k - (shapeOf L).c1 - 1 = (shapeOf L).c3 - (shapeOf L).c1 by omega,
      show (shapeOf L).c1 + (k - (shapeOf L).c1 - 1) + 1 = k by omega]

omit H in
theorem range_getD_eq (l : List BinExt320) (d : Nat) (h : l.length = d) : (List.range d).map (fun k => l.getD k 0) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [List.getD_eq_getElem?_getD, h2]

omit H in
theorem extAt_abs (k : Nat) : extAt (streamsOf L P u W) 0 (5 * k) = absVal (shapeOf L) P u k :=
  extAt_cells 5 (by decide) _ _ 0 k rfl

omit H in
theorem rndMsg_abs (a d i : Nat) :
    rndMsg (F := bin320) (streamsOf L P u W) (5 * a) d i = (List.range d).map fun k => absVal (shapeOf L) P u (a + d * i + k) := by
  rw [PanZk.Zkvm.TransparentVmFive.rndMsg_five]
  refine List.map_congr_left fun k _ => ?_
  rw [show 5 * a + 5 * d * i + 5 * k = 5 * (a + d * i + k) by rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc], extAt_abs]

/-- The positions from a fresh duplex, as cells of the absorbed stream. -/
theorem pos_cells : (pos L p h 0 0).a0 = 5 * 0 ∧ (pos L p h 0 0).a0 + 5 = 5 * 1 ∧
    (pos L p h 0 0).a1 = 5 * (1 + 2 * (shapeOf L).w) ∧
    (pos L p h 0 0).a2 = 5 * (1 + 2 * (shapeOf L).w + (shapeOf L).C + 1) ∧
    (pos L p h 0 0).a3 = 5 * (iTbv (shapeOf L) + 3) ∧
    (pos L p h 0 0).a4 = 5 * (iTbv (shapeOf L) + 3 + (shapeOf L).D * (shapeOf L).n + (1 + (shapeOf L).K + 2 * (shapeOf L).d)) ∧
    (pos L p h 0 0).a5 = 5 * (iTbv (shapeOf L) + 3 + (shapeOf L).D * (shapeOf L).n + (1 + (shapeOf L).K + 2 * (shapeOf L).d) +
      2 * (shapeOf L).st + 1) := by
  have hw := sh_w H
  have hC := sh_C H
  have hK := sh_K H
  have hn := sh_n H
  have hft := sh_ft H
  have hst := sh_st H
  have hD : (shapeOf L).D = L.rowDegree := rfl
  have hd : (shapeOf L).d = L.widths.length := rfl
  unfold iTbv
  rw [hw, hC, hK, hn, hft, hst, hD, hd]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pos, Nat.mul_assoc] <;> omega

theorem prover_streams :
    proverOf (streamsOf L P u W) L {} =
      { rv := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).rv,
        idx := fun q => rndMsg (F := bin320) (streamsOf L P u W) ((pos L p h 0 0).a0 + 5) 2 (q.length - (shapeOf L).c1),
        tvals := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).tv,
        access := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).acc,
        tb := fun q => rndMsg (F := bin320) (streamsOf L P u W) (pos L p h 0 0).a2 2 (q.length - ((shapeOf L).c2 + 1)),
        tbv := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).tbv,
        shares := fun _ => ((run (streamsOf L P u W) L p h (pos L p h 0 0)).s0,
          (run (streamsOf L P u W) L p h (pos L p h 0 0)).s1),
        row := fun q => rndMsg (F := bin320) (streamsOf L P u W) (pos L p h 0 0).a3 (shapeOf L).D (q.length - ((shapeOf L).c3 + 2)),
        vals := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).vals,
        hb := fun q => rndMsg (F := bin320) (streamsOf L P u W) (pos L p h 0 0).a4 2 (q.length - ((shapeOf L).c4 + 1)),
        hbv := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).hbv,
        pb := fun q => rndMsg (F := bin320) (streamsOf L P u W) (pos L p h 0 0).a5 2 (q.length - ((shapeOf L).c5 + 1)),
        pbv := fun _ => (run (streamsOf L P u W) L p h (pos L p h 0 0)).pbv } :=
  prover_eq H _ {}

omit H in
theorem len_take_u (hu : u.length = (shapeOf L).N) (k : Nat) (hk : k ≤ (shapeOf L).N) : (u.take k).length = k := by
  rw [List.length_take, hu, Nat.min_eq_left hk]

/-- **The streams' prover agrees with `P` fitted**, at every prefix of `u` the verifier reads. -/
theorem streams_agree (hu : u.length = (shapeOf L).N) :
    (proverOf (streamsOf L P u W) L {}).rv (u.take (shapeOf L).c1) = (fitP (shapeOf L) P).rv (u.take (shapeOf L).c1) ∧
    (∀ i, i < (shapeOf L).w → (proverOf (streamsOf L P u W) L {}).idx (u.take ((shapeOf L).c1 + i)) = (fitP (shapeOf L) P).idx (u.take ((shapeOf L).c1 + i))) ∧
    (proverOf (streamsOf L P u W) L {}).tvals (u.take (shapeOf L).c2) = (fitP (shapeOf L) P).tvals (u.take (shapeOf L).c2) ∧ (proverOf (streamsOf L P u W) L {}).access (u.take (shapeOf L).c2) = (fitP (shapeOf L) P).access (u.take (shapeOf L).c2) ∧
    (∀ i, i < (shapeOf L).ft → (proverOf (streamsOf L P u W) L {}).tb (u.take ((shapeOf L).c2 + 1 + i)) = (fitP (shapeOf L) P).tb (u.take ((shapeOf L).c2 + 1 + i))) ∧
    (proverOf (streamsOf L P u W) L {}).tbv (u.take (shapeOf L).c3) = (fitP (shapeOf L) P).tbv (u.take (shapeOf L).c3) ∧ (proverOf (streamsOf L P u W) L {}).shares (u.take (shapeOf L).c3) = (fitP (shapeOf L) P).shares (u.take (shapeOf L).c3) ∧
    (∀ i, i < (shapeOf L).n → (proverOf (streamsOf L P u W) L {}).row (u.take ((shapeOf L).c3 + 2 + i)) = (fitP (shapeOf L) P).row (u.take ((shapeOf L).c3 + 2 + i))) ∧
    (proverOf (streamsOf L P u W) L {}).vals (u.take (shapeOf L).c4) = (fitP (shapeOf L) P).vals (u.take (shapeOf L).c4) ∧
    (∀ i, i < (shapeOf L).st → (proverOf (streamsOf L P u W) L {}).hb (u.take ((shapeOf L).c4 + 1 + i)) = (fitP (shapeOf L) P).hb (u.take ((shapeOf L).c4 + 1 + i))) ∧
    (proverOf (streamsOf L P u W) L {}).hbv (u.take (shapeOf L).c5) = (fitP (shapeOf L) P).hbv (u.take (shapeOf L).c5) ∧
    (∀ i, i < 6 → (proverOf (streamsOf L P u W) L {}).pb (u.take ((shapeOf L).c5 + 1 + i)) = (fitP (shapeOf L) P).pb (u.take ((shapeOf L).c5 + 1 + i))) ∧
    (proverOf (streamsOf L P u W) L {}).pbv (u.take (shapeOf L).N) = (fitP (shapeOf L) P).pbv (u.take (shapeOf L).N) := by
  have hc := c_eqs H
  have pc := pos_cells H
  have hP' := prover_streams H P u W
  have hcs : (shapeOf L).c1 = 6 + (shapeOf L).K + (shapeOf L).n + 1 + (shapeOf L).d ∧
      (shapeOf L).c2 = (shapeOf L).c1 + (shapeOf L).w ∧ (shapeOf L).c3 = (shapeOf L).c2 + 1 + (shapeOf L).ft ∧
      (shapeOf L).c4 = (shapeOf L).c3 + 2 + (shapeOf L).n ∧ (shapeOf L).c5 = (shapeOf L).c4 + 1 + (shapeOf L).st ∧
      (shapeOf L).N = (shapeOf L).c5 + 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ltk : ∀ k, k ≤ (shapeOf L).N → (u.take k).length = k := len_take_u u hu
  rw [hP']
  refine ⟨?rv, ?idx, ?tv, ?acc, ?tb, ?tbv, ?sh, ?row, ?vals, ?hb, ?hbv, ?pb, ?pbv⟩
  case rv =>
    show extAt _ 0 (pos L p h 0 0).a0 = P.rv _
    rw [pc.1, extAt_abs, av_rv]
  case idx =>
    intro i hi
    show rndMsg _ _ 2 _ = fitL 2 _
    rw [ltk _ (by have := sh_w H; omega), pc.2.1, rndMsg_abs, Nat.add_sub_cancel_left]
    rw [← range_getD_eq (fitL 2 (P.idx (u.take ((shapeOf L).c1 + i)))) 2 (fitL_length _ _)]
    exact List.map_congr_left fun k hk => av_idx _ P u i k hi (List.mem_range.mp hk)
  case tv =>
    show (List.range L.ncols).map (fun k => extAt _ 0 ((pos L p h 0 0).a1 + 5 * k)) = fitL (shapeOf L).C _
    rw [← sh_C H, ← range_getD_eq (fitL (shapeOf L).C (P.tvals (u.take (shapeOf L).c2))) (shapeOf L).C (fitL_length _ _)]
    refine List.map_congr_left fun k hk => ?_
    rw [pc.2.2.1, ← Nat.mul_add, extAt_abs, av_tv _ P u k (List.mem_range.mp hk)]
  case acc =>
    show extAt _ 0 ((pos L p h 0 0).a1 + 5 * L.ncols) = P.access _
    rw [pc.2.2.1, ← sh_C H, ← Nat.mul_add, extAt_abs, av_acc]
  case tb =>
    intro i hi
    show rndMsg _ _ 2 _ = fitL 2 _
    rw [ltk _ (by have := sh_ft H; omega), pc.2.2.2.1, rndMsg_abs, show (shapeOf L).c2 + 1 + i - ((shapeOf L).c2 + 1) = i by omega]
    rw [← range_getD_eq (fitL 2 (P.tb (u.take ((shapeOf L).c2 + 1 + i)))) 2 (fitL_length _ _)]
    exact List.map_congr_left fun k hk => av_tb _ P u i k hi (List.mem_range.mp hk)
  case tbv =>
    show extAt _ 0 ((pos L p h 0 0).a2 + 10 * (p.seg.vars - p.entryVars)) = P.tbv _
    rw [pc.2.2.2.1, ← sh_ft H, show 5 * (1 + 2 * (shapeOf L).w + (shapeOf L).C + 1) + 10 * (shapeOf L).ft = 5 * iTbv (shapeOf L) by unfold iTbv; omega,
      extAt_abs, av_tbv]
  case sh =>
    show (extAt _ 0 ((pos L p h 0 0).a2 + 10 * (p.seg.vars - p.entryVars) + 5),
      extAt _ 0 ((pos L p h 0 0).a2 + 10 * (p.seg.vars - p.entryVars) + 10)) = P.shares _
    rw [pc.2.2.2.1, ← sh_ft H,
      show 5 * (1 + 2 * (shapeOf L).w + (shapeOf L).C + 1) + 10 * (shapeOf L).ft + 5 = 5 * (iTbv (shapeOf L) + 1) by unfold iTbv; omega,
      show 5 * (1 + 2 * (shapeOf L).w + (shapeOf L).C + 1) + 10 * (shapeOf L).ft + 10 = 5 * (iTbv (shapeOf L) + 2) by unfold iTbv; omega,
      extAt_abs, extAt_abs, av_s0, av_s1]
  case row =>
    intro i hi
    show rndMsg _ _ (shapeOf L).D _ = fitL (shapeOf L).D _
    rw [ltk _ (by have := sh_n H; omega), pc.2.2.2.2.1, rndMsg_abs, show (shapeOf L).c3 + 2 + i - ((shapeOf L).c3 + 2) = i by omega]
    rw [← range_getD_eq (fitL (shapeOf L).D (P.row (u.take ((shapeOf L).c3 + 2 + i)))) (shapeOf L).D (fitL_length _ _)]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have hlt : (shapeOf L).D * i + k < (shapeOf L).D * (shapeOf L).n := by
      have := Nat.mul_le_mul_left (shapeOf L).D (show i + 1 ≤ (shapeOf L).n by omega)
      rw [Nat.mul_succ] at this; omega
    rw [av_tail _ P u _ (by omega), ite_eq_left (by omega),
      show iTbv (shapeOf L) + 3 + (shapeOf L).D * i + k - (iTbv (shapeOf L) + 3) = (shapeOf L).D * i + k by omega,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk', Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
    rfl
  case vals =>
    show (List.range (1 + L.coords + 2 * L.widths.length)).map
        (fun k => extAt _ 0 ((pos L p h 0 0).a3 + 5 * L.rowDegree * h.rowVars + 5 * k)) = fitL _ _
    rw [← sh_K H, ← sh_n H, show L.rowDegree = (shapeOf L).D from rfl, show L.widths.length = (shapeOf L).d from rfl,
      ← range_getD_eq (fitL (1 + (shapeOf L).K + 2 * (shapeOf L).d) (P.vals (u.take (shapeOf L).c4))) _ (fitL_length _ _)]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    rw [pc.2.2.2.2.1, show 5 * (iTbv (shapeOf L) + 3) + 5 * (shapeOf L).D * (shapeOf L).n + 5 * k = 5 * (iTbv (shapeOf L) + 3 + (shapeOf L).D * (shapeOf L).n + k) by
      rw [Nat.mul_assoc]; omega, extAt_abs, av_tail _ P u _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show iTbv (shapeOf L) + 3 + (shapeOf L).D * (shapeOf L).n + k - (iTbv (shapeOf L) + 3 + (shapeOf L).D * (shapeOf L).n) = k by omega]
  case hb =>
    intro i hi
    show rndMsg _ _ 2 _ = fitL 2 _
    rw [ltk _ (by have := sh_st H; omega), pc.2.2.2.2.2.1, rndMsg_abs, show (shapeOf L).c4 + 1 + i - ((shapeOf L).c4 + 1) = i by omega]
    rw [← range_getD_eq (fitL 2 (P.hb (u.take ((shapeOf L).c4 + 1 + i)))) 2 (fitL_length _ _)]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    rw [av_tail _ P u _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 4 <;> omega
  case hbv =>
    show extAt _ 0 ((pos L p h 0 0).a4 + 10 * h.strideVars) = P.hbv _
    rw [pc.2.2.2.2.2.1, ← sh_st H, show ∀ x, 5 * x + 10 * (shapeOf L).st = 5 * (x + 2 * (shapeOf L).st) from fun x => by omega,
      extAt_abs, av_tail _ P u _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  case pb =>
    intro i hi
    show rndMsg _ _ 2 _ = fitL 2 _
    rw [ltk _ (by omega), pc.2.2.2.2.2.2, rndMsg_abs, show (shapeOf L).c5 + 1 + i - ((shapeOf L).c5 + 1) = i by omega]
    rw [← range_getD_eq (fitL 2 (P.pb (u.take ((shapeOf L).c5 + 1 + i)))) 2 (fitL_length _ _)]
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    rw [av_tail _ P u _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 4 <;> omega
  case pbv =>
    show extAt _ 0 ((pos L p h 0 0).a5 + 10 * 6) = P.pbv _
    rw [pc.2.2.2.2.2.2, show ∀ x, 5 * x + 10 * 6 = 5 * (x + 12) from fun x => by omega,
      extAt_abs, av_tail _ P u _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- **The challenges read back**: the model's challenges of `streamsOf` are `u`. -/
theorem chal_streams (hu : u.length = (shapeOf L).N) : chalOf (streamsOf L P u W) L {} = u := by
  apply List.ext_getElem
  · simp [chalOf, hu]
  · intro i h1 h2
    simp only [chalOf, List.getElem_map, List.getElem_range]
    rw [coin_streams H, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

/-- The segment tables of the slab `W`: the part's, the host's and the pointer segment's words. -/
def tablesOf (L : Link) (W : Nat → Nat) : One.Tables :=
  ⟨segWords W (L.parts.headD default).seg, segWords W (L.hosts.headD default).seg,
    segWords W (L.hosts.headD default).ptrSeg⟩

omit H in
theorem getD_append_len (a : List BinExt320) (x : BinExt320) (rest : List BinExt320) :
    (a ++ [x] ++ rest).getD a.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

omit H in
/-- **The exported values are true**: when the exports stream carries the claims true of `W`, the
claims `verify L` exports say the values sent are the slab's extensions at the lifted points. -/
theorem values_true (Q : One.Prover BinExt320)
    (hE : ExportsClaims (streamsOf L P u W) 0 (claimsOf L Q u)) :
    One.V.tbv (shapeOf L) Q u = mle (One.bits W) ((claimPts L u).getD 0 []) ∧
      One.V.hbv (shapeOf L) Q u = mle (One.bits W) ((claimPts L u).getD 1 []) ∧
      One.V.pbv (shapeOf L) Q u = mle (One.bits W) ((claimPts L u).getD 2 []) := by
  have hS2 : (streamsOf L P u W) 2 = cells 6 fun i => ((trueClaims L u W).flatten).getD i 0 := rfl
  have hx : ∀ i, extAt (streamsOf L P u W) 2 (6 * i) = ((trueClaims L u W).flatten).getD i 0 :=
    fun i => extAt_cells 6 (by decide) _ _ 2 i hS2
  unfold claimsOf ExportsClaims at hE
  unfold trueClaims claimPts at hx
  unfold claimPts
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  obtain ⟨e1, e2, e3, -⟩ := hE
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hx
  generalize One.V.ptT (shapeOf L) u ++ One.bitsPt (L.parts.headD default).seg.sel
    (L.bitVars - (L.parts.headD default).seg.vars) = a1 at e1 e2 e3 hx ⊢
  generalize One.V.ptH (shapeOf L) u ++ One.bitsPt (L.hosts.headD default).seg.sel
    (L.bitVars - (L.hosts.headD default).seg.vars) = a2 at e1 e2 e3 hx ⊢
  generalize One.V.ptP (shapeOf L) u ++ One.bitsPt (L.hosts.headD default).ptrSeg.sel
    (L.bitVars - (L.hosts.headD default).ptrSeg.vars) = a3 at e1 e2 e3 hx ⊢
  have f1 := e1 a1.length (by simp)
  have f2 := e2 a2.length (by simp)
  have f3 := e3 a3.length (by simp)
  rw [Nat.zero_add, hx, getD_append_len] at f1
  rw [show 0 + 6 * (a1 ++ [One.V.tbv (shapeOf L) Q u]).length + 6 * a2.length =
    6 * ((a1 ++ [mle (One.bits W) a1]).length + a2.length) by simp; omega, hx] at f2
  rw [show 0 + 6 * (a1 ++ [One.V.tbv (shapeOf L) Q u]).length + 6 * (a2 ++ [One.V.hbv (shapeOf L) Q u]).length +
      6 * a3.length =
    6 * ((a1 ++ [mle (One.bits W) a1]).length + (a2 ++ [mle (One.bits W) a2]).length + a3.length) by simp; omega,
    hx] at f3
  simp only [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton] at f1 f2 f3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at f1 f2 f3
  refine ⟨?_, ?_, ?_⟩
  · simpa using f1.symm
  · simp [List.getElem?_append_right, Nat.add_assoc] at f2
    rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at f2
    simpa using f2.symm
  · simp [List.getElem?_append_right, Nat.add_assoc] at f3
    rw [show 1 + (a2.length + (1 + a3.length)) = (a2.length + (1 + a3.length)) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), show a2.length + (1 + a3.length) - a2.length = a3.length + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at f3
    simpa using f3.symm

/-- The lifted points of the three claims are the segment points followed by the segments' block
bits, and the slab's extension there is each segment's extension at its point. -/
theorem claims_lift (hu : u.length = (shapeOf L).N) :
    mle (One.bits W) ((claimPts L u).getD 0 []) = mle (One.bits (tablesOf L W).tW) (One.V.ptT (shapeOf L) u) ∧
      mle (One.bits W) ((claimPts L u).getD 1 []) = mle (One.bits (tablesOf L W).hW) (One.V.ptH (shapeOf L) u) ∧
      mle (One.bits W) ((claimPts L u).getD 2 []) = mle (One.bits (tablesOf L W).pW) (One.V.ptP (shapeOf L) u) := by
  have F := H.facts
  have hc := c_eqs H
  have hpd : L.parts.headD default = p := by rw [H.parts]; rfl
  have hhd : L.hosts.headD default = h := by rw [H.hosts]; rfl
  have hseg : ∀ m k, m + k ≤ (shapeOf L).N → (Twist.seg u m k).length = k := fun m k hmk => by
    unfold Twist.seg; simp; omega
  unfold claimPts tablesOf
  simp only [hpd, hhd, List.getD_cons_zero, List.getD_cons_succ]
  have hev := H.entryVars
  have hcs : (shapeOf L).c1 = 6 + (shapeOf L).K + (shapeOf L).n + 1 + (shapeOf L).d ∧
      (shapeOf L).c2 = (shapeOf L).c1 + (shapeOf L).w ∧ (shapeOf L).c3 = (shapeOf L).c2 + 1 + (shapeOf L).ft ∧
      (shapeOf L).c4 = (shapeOf L).c3 + 2 + (shapeOf L).n ∧ (shapeOf L).c5 = (shapeOf L).c4 + 1 + (shapeOf L).st ∧
      (shapeOf L).N = (shapeOf L).c5 + 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 := sh_w H
  have e2 := sh_ft H
  have e3 := sh_n H
  have e4 := sh_st H
  refine ⟨mle_lift W p.seg L.bitVars _ ?_ (by have := F.sv6; have := F.fits; omega) F.tseg.2,
    mle_lift W h.seg L.bitVars _ ?_ (by rw [F.hvars]; have := F.st6; omega) F.hseg.2,
    mle_lift W h.ptrSeg L.bitVars _ ?_ (by rw [F.pvars]; omega) F.pseg.2⟩
  · unfold One.V.ptT One.V.xt One.V.rI
    rw [List.length_append, List.length_append, List.length_take, List.length_take, List.length_drop,
      hseg _ _ (by omega), hseg _ _ (by omega), sh_sv H, sh_wk H, sh_ft H, sh_w H]
    have := F.sv6; have := F.fits; omega
  · unfold One.V.ptH One.V.xh One.V.rpt
    rw [List.length_append, List.length_drop, hseg _ _ (by omega), hseg _ _ (by omega), sh_st H, sh_n H, sh_pv H,
      F.hvars, Host.rowVars]
    omega
  · unfold One.V.ptP One.V.xp One.V.rpt
    rw [List.length_append, hseg _ _ (by omega), hseg _ _ (by omega), sh_n H, F.pvars, Host.rowVars]
    omega

end Read

/-! ## The lowered rows -/

/-- The verifier program run from a fresh duplex, its exports from word `0`. -/
def progOf (L : Link) : List (VOp bin320) := ((verify (F := bin320) L).run { cur := {}, epos := 0 }).2.prog

/-- It is the program `TransparentSheetpanEmit.emit` lowers. -/
theorem progOf_eq_build (L : Link) : progOf L = (build {} (verify L)).2.prog := rfl

/-- **The lowered rows are sound for the model.** If the rows of `lower (verify L)` hold on a segment
`w` and the streams `streamsOf L P u W` (the prover `P`'s messages at `u`'s prefixes, the challenges
`u`, the claims true of the slab `W`), then the model verifier accepts `P`'s fit at `u` and the
claims it returns hold on the segment tables of `W`. -/
theorem lowered_sound {L : Link} {p : Part} {h : Host} (H : OneShape L p h) (P : One.Prover BinExt320)
    (u : List BinExt320) (hu : u.length = (shapeOf L).N) (W : Nat → Nat) (w : Dsig.Sheetpan.Seg)
    (hg : TransparentSheetpan.Good (TransparentSheetpan.lower (progOf L)) w (streamsOf L P u W)) :
    One.V.Accepts (shapeOf L) (fitP (shapeOf L) P) (TransparentVm.node (F := bin320)) u ∧
      One.V.ClaimsHold (shapeOf L) (tablesOf L W) (fitP (shapeOf L) P) u := by
  have hacc := TransparentSheetpan.lower_sound _ _ _ hg
  obtain ⟨hA, hE⟩ := verify_refines H (streamsOf L P u W) {} rfl 0 hacc
  rw [chal_streams H P u W hu] at hA hE
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := streams_agree H P u W hu
  obtain ⟨hiff, htbv, hhbv, hpbv⟩ := accepts_congr (shapeOf L) _ _ (TransparentVm.node (F := bin320)) u hu a1 a2 a3 a4 a5 a6 a7 a8 a9
    a10 a11 a12 a13
  obtain ⟨v1, v2, v3⟩ := values_true P u W _ hE
  obtain ⟨l1, l2, l3⟩ := claims_lift H u W hu
  refine ⟨hiff.mp hA, ?_, ?_, ?_⟩
  · rw [← htbv, v1, l1]
  · rw [← hhbv, v2, l2]
  · rw [← hpbv, v3, l3]

theorem length_filter_mono {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
    (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := length_filter_mono p q l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp only [hp, h x (List.mem_cons_self ..) hp, ↓reduceIte, List.length_cons]; omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]; split <;> simp <;> omega

open Classical in
/-- **The counted corollary.** For a slab `W` whose segments do not satisfy the pointer relation, the
challenge tuples `u` over `GF(2^320)` for which the lowered rows hold on some segment with the
streams of `P` at `u` are at most an `errorNumerator / 2^320` fraction (`pointer_link_sound_binExt`
for `P`'s fit). -/
theorem lowered_count {L : Link} {p : Part} {h : Host} (H : OneShape L p h)
    (hdesc : L.widths.Pairwise fun a b => b ≤ a) (P : One.Prover BinExt320) (W : Nat → Nat)
    (hW : ∀ q, W q < 2 ^ 64) (hbad : ¬ One.Good (shapeOf L) (tablesOf L W)) :
    ((tuples BinExt320.elems (shapeOf L).N).filter fun u =>
        decide (∃ w, TransparentSheetpan.Good (TransparentSheetpan.lower (progOf L)) w (streamsOf L P u W))).length
        * 2 ^ 320 ≤ One.errorNumerator (shapeOf L) * (2 ^ 320) ^ (shapeOf L).N := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _
    (fun u => decide (One.V.Accepts (shapeOf L) (fitP (shapeOf L) P) binNode u ∧
      One.V.ClaimsHold (shapeOf L) (tablesOf L W) (fitP (shapeOf L) P) u)) _ fun u hu hp => ?_))
    (One.pointer_link_sound_binExt (shapeOf L) (shapeOf_valid H hdesc) (tablesOf L W)
      (fun q => ⟨hW _, hW _⟩) (fitP (shapeOf L) P) hbad)
  obtain ⟨w, hw⟩ := of_decide_eq_true hp
  exact decide_eq_true (lowered_sound H P u (tuples_length _ _ _ hu) W w hw)

#assert_std_axioms mle_lift accepts_congr coin_streams streams_agree chal_streams values_true claims_lift
  lowered_sound lowered_count

end PanZk.Zkvm.TransparentLinksLowered

import Dsig.Verifier.BinPcsCFinalCheck

/-! # The compiled final codeword's check, whole-codeword branch

At the model instance (`instModel`, any `Permutation`), the branch `BinPcsC.finalCheck` takes when
`fcWhole` holds (many positions): it builds `BinPcsVerify.finalCodeword` whole and reads it at the
last stage's positions.

* `bitRevW_toNat`: the compiled bit reversal is `BinPcsCFinalAt.rev`;
* `pushRep_model`, `fcFill_model`: the first layer pushed, block `b` holding the final polynomial's
  coefficient `rev (finalVars + 1) b`;
* `xorGo_model`, `twAll_model`: a step's twiddles `twiddle(step, j)`, `j < 2^hb`, pushed on the word
  list by doubling (`BinPcsCFinalAt.twiddle_add_pow`);
* `fcLayer_model`: the kernel `fcLayer` (model `fcLayerM`) pushes `BinPcsCFinalAt.layerF` of the
  layer before;
* `fcLayers_model`: the compiled layers push `BinPcsCFinalAt.fcT` of the first layer, the form
  `finalCodeword_fcT` gives `finalCodeword`;
* `finalAtGo_model`: the reads at the positions conjoin the comparisons with `ok`;
* `fcWhole_dF`: the code's own test bounds `finalVars + logInvRate` by `36` (from at most `2^24`
  positions and `finalVars ≤ 16`), which keeps every index of the branch far below `2^64`;
* **`wholeSpec_holds`** and **`finalCheck_model`**: the compiled final check decides as
  `queryPhase`'s last test on both branches, with no hypothesis beyond the row and the final
  polynomial's length. -/

namespace Dsig.Verifier.BinPcsCFinalWhole

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCTwiddle (rowWords rowWords_getD rowWords_length gw gw_toNat gw_add array_getD_toList)
open Dsig.Verifier.BinPcsCFrob (ofNat_val)
open Dsig.Verifier.BinPcsCFinalAt (rev rev_lt rev_even rev_odd fcT layerF layerF_at layerF_congr fcT_congr
  mulG_point twiddle_add_pow twiddle_zero)
open Dsig.Verifier.BinPcsCFinalCheck (finOf)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-! ## Bit reversal -/

/-- `rev` with the lowest bit taken first. -/
theorem rev_succ_low (n c : Nat) : rev (n + 1) c = c % 2 * 2 ^ n + rev n (c / 2) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    rw [rev_even, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, Nat.zero_mul, Nat.zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    rw [rev_odd, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, Nat.one_mul]

/-- **The compiled bit reversal** (`bitRevW`): bits `i, …, i + n - 1` of `x` appended below `acc`,
the first highest, is `rev n (x / 2^i)` below `acc`. -/
theorem bitRevW_toNat (x : UInt64) : ∀ (n : Nat) (i acc : UInt64) (m : Nat), acc.toNat < 2 ^ m → m + n ≤ 63 →
    i.toNat + n ≤ 64 → (bitRevW x i (UInt64.ofNat n) acc).toNat = acc.toNat * 2 ^ n + rev n (x.toNat / 2 ^ i.toNat)
  | 0, i, acc, m, _, _, _ => by
    rw [bitRevW]; simp only [not_lt_zero', ↓reduceDIte]; simp [rev]
  | n + 1, i, acc, m, hacc, hm, hi => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [bitRevW]; simp only [hp, ↓reduceDIte]; rw [hs]
    have hm2 : 2 ^ m ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
    have hb2 : x.toNat / 2 ^ i.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb : ((x >>> i) &&& 1).toNat = x.toNat / 2 ^ i.toNat % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (show i.toNat < 64 by omega), UInt64.toNat_one,
        Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hacc' : ((acc <<< 1) ||| ((x >>> i) &&& 1)).toNat = 2 * acc.toNat + x.toNat / 2 ^ i.toNat % 2 := by
      rw [UInt64.toNat_or, hb, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl,
        Nat.mod_eq_of_lt (show acc.toNat <<< 1 < 2 ^ 64 by rw [Nat.shiftLeft_eq, Nat.pow_one]; omega),
        ← Nat.shiftLeft_add_eq_or_of_lt (show x.toNat / 2 ^ i.toNat % 2 < 2 ^ 1 from hb2), Nat.shiftLeft_eq, Nat.pow_one]
      omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := BinPcsCCoins.toNat_succ (by omega)
    rw [bitRevW_toNat x n (i + 1) _ (m + 1) (by rw [hacc', Nat.pow_succ]; omega) (by omega) (by omega),
      hacc', hi1, rev_succ_low, show x.toNat / 2 ^ i.toNat / 2 = x.toNat / 2 ^ (i.toNat + 1) by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ], Nat.pow_succ 2 n]
    generalize 2 ^ n = P
    have e : (2 * acc.toNat + x.toNat / 2 ^ i.toNat % 2) * P = acc.toNat * (P * 2) + x.toNat / 2 ^ i.toNat % 2 * P := by
      rw [Nat.add_mul, Nat.mul_comm 2 acc.toNat, Nat.mul_assoc, Nat.mul_comm 2 P]
    omega

/-! ## Pairs pushed by a kernel -/

theorem foldl_push2 {β : Type} (g h : β → E) : ∀ (L : List β) (tk : Tok),
    L.foldl (fun tk j => { tk with s := tk.s ++ [g j, h j] }) tk = { tk with s := tk.s ++ L.flatMap fun j => [g j, h j] }
  | [], tk => by simp
  | j :: L, tk => by
    rw [List.foldl_cons, foldl_push2 g h L]
    simp

theorem pairs_length (g h : Nat → E) : ∀ m, ((List.range m).flatMap fun j => [g j, h j]).length = 2 * m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pairs_length g h m]
    simp; omega

theorem pairs_getD (g h : Nat → E) : ∀ (m i : Nat), i < 2 * m →
    ((List.range m).flatMap fun j => [g j, h j]).getD i zero = if i % 2 = 0 then g (i / 2) else h (i / 2)
  | 0, i, hi => by omega
  | m + 1, i, hi => by
    have hl := pairs_length g h m
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD]
    by_cases him : i < 2 * m
    · rw [List.getElem?_append_left (by rw [hl]; exact him), ← List.getD_eq_getElem?_getD, pairs_getD g h m i him]
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases (show i = 2 * m ∨ i = 2 * m + 1 by omega) with rfl | rfl
      · rw [show 2 * m - 2 * m = 0 by omega, show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]; rfl
      · rw [show 2 * m + 1 - 2 * m = 1 by omega, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
        rfl

/-- `n + 1` layers are `n` layers on the first one applied (the last of `fcT`'s, at step
`tf + n`): the order in which the compiled code applies them. -/
theorem fcT_inner (tws : Subspaces) : ∀ (n tf D : Nat) (f : Nat → E),
    fcT tws tf (n + 1) D f = fcT tws tf n D (layerF tws (tf + n) (2 ^ (D - n - 1)) f)
  | 0, tf, D, f => by simp [fcT]
  | n + 1, tf, D, f => by
    show layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) (n + 1) (D - 1) f) =
      layerF tws tf (2 ^ (D - 1)) (fcT tws (tf + 1) n (D - 1) (layerF tws (tf + (n + 1)) (2 ^ (D - (n + 1) - 1)) f))
    rw [fcT_inner tws n (tf + 1) (D - 1) f, show tf + 1 + n = tf + (n + 1) by omega,
      show D - 1 - n - 1 = D - (n + 1) - 1 by omega]

section words

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V words pf claims

/-! ## The first layer -/

theorem pushRep_model (x : W) : ∀ (n : Nat) (t : Tok), n < 2 ^ 64 →
    pushRep x (UInt64.ofNat n) t = { t with s := t.s ++ @List.replicate E n x }
  | 0, t, _ => by rw [pushRep]; simp only [not_lt_zero', ↓reduceDIte]; simp
  | n + 1, t, h => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) h
    rw [pushRep]; simp only [hp, ↓reduceDIte]
    rw [hs, m_push, pushRep_model x n _ (by omega)]
    simp
    rfl

/-- **The compiled first layer** (`fcFill`): blocks `b, …, b + n - 1` of `rep` entries, block `b`
the final polynomial's coefficient `rev vars b` (zero past the polynomial). -/
theorem fcFill_model (vars rep : Nat) (hv : vars ≤ 17) (hrep : rep < 2 ^ 64) :
    ∀ (n b : Nat) (t : Tok), b + n < 2 ^ 64 →
      ∃ mid : List E, fcFill (H := W) (UInt64.ofNat vars) (UInt64.ofNat rep) (UInt64.ofNat b) (UInt64.ofNat n) t =
        { t with s := t.s ++ mid } ∧ mid.length = n * rep ∧
        ∀ i < n * rep, mid.getD i zero = pf.final.getD (rev vars (b + i / rep)) zero
  | 0, b, t, _ => ⟨[], by rw [fcFill]; simp only [not_lt_zero', ↓reduceDIte]; simp, by simp, fun i hi => by omega⟩
  | n + 1, b, t, h => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hx : Ops.pext (H := W) 3 (bitRevW (UInt64.ofNat b) 0 (UInt64.ofNat vars) 0) = pf.final.getD (rev vars b) zero := by
      have hr := bitRevW_toNat (UInt64.ofNat b) vars 0 0 0 (by decide) (by omega) (by simp; omega)
      simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.div_one,
        toNat_small (show b < 2 ^ 64 by omega)] at hr
      show pextM pf 3 _ = _
      simp [pextM, hr]
    have hnr : (n + 1) * rep = n * rep + rep := Nat.succ_mul n rep
    rw [fcFill]; simp only [hp, ↓reduceDIte]
    rw [hs, pushRep_model words pf claims _ rep t hrep, hx, BinPcsCClimb.ofNat_p1]
    obtain ⟨mid, he, hl, hg⟩ := fcFill_model vars rep hv hrep n (b + 1)
      { t with s := t.s ++ List.replicate rep (pf.final.getD (rev vars b) zero) } (by omega)
    refine ⟨List.replicate rep (pf.final.getD (rev vars b) zero) ++ mid, ?_, ?_, ?_⟩
    · rw [he]; simp [List.append_assoc]
    · simp [hl]; omega
    · intro i hi
      by_cases hir : i < rep
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hir), List.getElem?_replicate]
        simp [hir, Nat.div_eq_of_lt hir]
      · have hrep0 : 0 < rep := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hi
        have hi' : i < n * rep + rep := hnr ▸ hi
        generalize n * rep = M at hi' hg
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.length_replicate, ← List.getD_eq_getElem?_getD, hg (i - rep) (by omega),
          Nat.div_eq_sub_div (show 0 < rep by omega) (show rep ≤ i by omega)]
        congr 2; omega

/-! ## A step's twiddles -/

/-- `xorGo` pushes the words `U j ^^^ e` it reads at `wb + j, …` (`n` of them). -/
theorem xorGo_model (wb : Nat) (e : UInt64) (U : Nat → UInt64) : ∀ (n j : Nat) (t : Tok),
    (∀ k, j ≤ k → k < j + n → t.ws.getD (wb + k) 0 = U k) → wb + j + n ≤ t.ws.length → t.ws.length + n < 2 ^ 63 →
    xorGo (H := W) (UInt64.ofNat wb) e (UInt64.ofNat j) (UInt64.ofNat n) t =
      { t with ws := t.ws ++ (List.range' j n).map fun k => U k ^^^ e }
  | 0, j, t, _, _, _ => by rw [xorGo]; simp only [not_lt_zero', ↓reduceDIte]; simp
  | n + 1, j, t, hU, hl, hb => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [xorGo]; simp only [hp, ↓reduceDIte]
    rw [hs, m_getW, ofNat_add, toNat_small (by omega), hU j (Nat.le_refl _) (by omega), m_pushW, BinPcsCClimb.ofNat_p1,
      xorGo_model wb e U n (j + 1) _ (fun k h1 h2 => by
        show (t.ws ++ [_]).getD _ 0 = _
        rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]; exact hU k (by omega) (by omega))
      (by simp; omega) (by simp; omega)]
    simp [List.range'_succ, List.append_assoc]

/-- **The compiled twiddles of a step** (`twAll`): with `twiddle(step, k)` for `k < 2^i` after `A`
(`wb` words), and the step's basis at `rb + 1` of `A`, the twiddles for `k < 2^(i + n)`. -/
theorem twAll_model (tws : Subspaces) (st rb wb : Nat) (A : List UInt64) (hA : A.length = wb) :
    ∀ (n i : Nat) (t : Tok), t.ws = A ++ (List.range (2 ^ i)).map (fun k => gw (twiddle tws st k)) →
      (∀ k, i ≤ k → k < i + n → A.getD (rb + 1 + k) 0 = gw ((tws.getD st (zero, [])).2.getD k zero)) →
      rb + 1 + i + n ≤ wb → wb + 2 ^ (i + n) < 2 ^ 62 → i + n < 62 →
      twAll (H := W) (UInt64.ofNat rb) (UInt64.ofNat wb) (UInt64.ofNat i) (UInt64.ofNat n) t =
        { t with ws := A ++ (List.range (2 ^ (i + n))).map fun k => gw (twiddle tws st k) }
  | 0, i, t, hws, _, _, _, _ => by
    rw [twAll]; simp only [not_lt_zero', ↓reduceDIte]; rw [Nat.add_zero, ← hws]
  | n + 1, i, t, hws, hrow, hrb, hroom, hin => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [twAll]; simp only [hp, ↓reduceDIte]
    have hp2 : 2 ^ i ≤ 2 ^ (i + (n + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    obtain ⟨E, hE⟩ : ∃ E, 2 ^ (i + (n + 1)) = E := ⟨_, rfl⟩
    rw [hE] at hroom hp2
    have he : Ops.getW (H := W) t (UInt64.ofNat rb + 1 + UInt64.ofNat i) = gw ((tws.getD st (zero, [])).2.getD i zero) := by
      rw [m_getW, BinPcsCClimb.ofNat_p1, ofNat_add, toNat_small (show rb + 1 + i < 2 ^ 64 by omega), hws,
        BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]
      exact hrow i (Nat.le_refl _) (by omega)
    have hx := xorGo_model words pf claims wb (gw ((tws.getD st (zero, [])).2.getD i zero)) (fun k => gw (twiddle tws st k))
      (2 ^ i) 0 t (fun k _ hk => by
        rw [hws, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show wb + k - A.length = k by omega,
          List.getElem?_map, List.getElem?_range (by omega)]; rfl)
      (by rw [hws]; simp; omega) (by rw [hws]; simp; omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hx
    rw [hs, he, BinPcsCClimb.shl_ofNat (by omega), hx, BinPcsCClimb.ofNat_p1]
    rw [twAll_model tws st rb wb A hA n (i + 1) _ ?_ (fun k h1 h2 => hrow k (by omega) (by omega)) (by omega)
      (by rw [show i + 1 + n = i + (n + 1) by omega, hE]; omega) (by omega)]
    · rw [show i + 1 + n = i + (n + 1) by omega]
    · clear hE
      show t.ws ++ _ = _
      rw [hws, hp1, List.range_add, List.map_append, List.append_assoc, ← List.range_eq_range', List.map_map]
      congr 2
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      show gw (twiddle tws st k) ^^^ gw _ = gw (twiddle tws st (2 ^ i + k))
      rw [gw_add, twiddle_add_pow tws st i k hk]

/-! ## A layer -/

/-- **The kernel `fcLayer`** (model `fcLayerM`): from the `2^dF` entries at `src` and the step's
twiddles `twiddle(st, j)` at word `twb + j`, the `2^(dF - 1)` pairs at half `2^hb` push `layerF` of
the entries. -/
theorem fcLayer_model (tws : Subspaces) (st : Nat) (t : Tok) (src twb hb dF : Nat) (hhb : hb + 1 ≤ dF) (hdF : dF < 62)
    (hsrc : src + 2 ^ dF ≤ t.s.length) (hlen : t.s.length < 2 ^ 62) (htwb : twb + 2 ^ hb < 2 ^ 62)
    (htw : ∀ j < 2 ^ hb, t.ws.getD (twb + j) 0 = gw (twiddle tws st j)) :
    ∃ out : List E, Ops.fcLayer (H := W) t (UInt64.ofNat src) (UInt64.ofNat twb) (UInt64.ofNat hb)
        (UInt64.ofNat (2 ^ (dF - 1))) = { t with s := t.s ++ out } ∧ out.length = 2 ^ dF ∧
      ∀ i < 2 ^ dF, out.getD i zero = layerF tws st (2 ^ hb) (fun k => t.s.getD (src + k) zero) i := by
  have hD : 2 ^ dF = 2 * 2 ^ (dF - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hKh : 2 ^ (dF - 1 - hb) * 2 ^ hb = 2 ^ (dF - 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hP64 : 2 ^ (dF - 1) < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh0 : 0 < 2 ^ hb := Nat.two_pow_pos hb
  have hhb64 : hb < 64 := by omega
  have hk : Ops.fcLayer (H := W) t (UInt64.ofNat src) (UInt64.ofNat twb) (UInt64.ofNat hb) (UInt64.ofNat (2 ^ (dF - 1))) =
      fcLayerM t (UInt64.ofNat src) (UInt64.ofNat twb) (UInt64.ofNat hb) 0 (UInt64.ofNat (2 ^ (dF - 1))) t := rfl
  rw [hk, acc_loop (fun u n a => fcLayerM t (UInt64.ofNat src) (UInt64.ofNat twb) (UInt64.ofNat hb) u n a) _
    (fun u n a => by rw [fcLayerM]; rfl) (2 ^ (dF - 1)) 0 t (by rw [UInt64.toNat_zero]; omega)]
  rw [UInt64.toNat_zero, ← List.range_eq_range', foldl_push2]
  refine ⟨_, rfl, by rw [pairs_length]; omega, fun i hi => ?_⟩
  rw [pairs_getD _ _ _ i (by omega)]
  obtain ⟨u, hu⟩ : ∃ u, i / 2 = u := ⟨_, rfl⟩
  obtain ⟨b, hbm⟩ : ∃ b, i % 2 = b := ⟨_, rfl⟩
  have hb2 : b < 2 := by rw [← hbm]; exact Nat.mod_lt _ (by decide)
  have hu2 : u < 2 ^ (dF - 1) := by omega
  generalize hh : 2 ^ hb = h at *
  have hq : u / h < 2 ^ (dF - 1 - hb) := (Nat.div_lt_iff_lt_mul hh0).2 (by rw [hKh]; exact hu2)
  have hj : u % h < h := Nat.mod_lt _ hh0
  have hqb : u / h * (2 * h) + 2 * h ≤ 2 ^ dF := by
    have := Nat.mul_le_mul_right (2 * h) (show u / h + 1 ≤ 2 ^ (dF - 1 - hb) by omega)
    rw [Nat.add_mul, Nat.one_mul, show 2 ^ (dF - 1 - hb) * (2 * h) = 2 ^ dF by rw [Nat.mul_left_comm, hKh, ← hD]] at this
    exact this
  have hiu : i = u / h * (2 * h) + (2 * (u % h) + b) := by
    have h1 := Nat.div_add_mod u h
    have h2 : u / h * (2 * h) = 2 * (h * (u / h)) := by rw [Nat.mul_comm h, Nat.mul_left_comm]
    omega
  have e1 : (UInt64.ofNat u >>> UInt64.ofNat hb) <<< (UInt64.ofNat hb + 1) = UInt64.ofNat (u / h * (2 * h)) := by
    rw [BinPcsCStages.shr_ofNat_k (by omega) hhb64, BinPcsCClimb.ofNat_p1,
      BinPcsCMerkle.shl_ofNat' (by omega) (by rw [Nat.pow_succ', hh]; omega), Nat.pow_succ', hh]
  have e2 : (1 : UInt64) <<< UInt64.ofNat hb = UInt64.ofNat h := by rw [BinPcsCClimb.shl_ofNat hhb64, hh]
  have e3 : UInt64.ofNat u &&& (UInt64.ofNat h - 1) = UInt64.ofNat (u % h) := by
    rw [BinPcsCFold.sub1_ofNat (by omega) (by omega), ← hh, BinPcsCStages.and_mask_ofNat (by omega) hhb64]
  rw [hu, hbm, e1, e2, e3, ofNat_add, ofNat_add, ofNat_add, ofNat_add, ofNat_add,
    toNat_small (show src + u / h * (2 * h) + u % h < 2 ^ 64 by omega),
    toNat_small (show src + u / h * (2 * h) + h + u % h < 2 ^ 64 by omega),
    toNat_small (show twb + u % h < 2 ^ 64 by omega), htw _ hj, gw_toNat, ofNat_val]
  have hdv : 2 * h ∣ u / h * (2 * h) := Nat.dvd_mul_left _ _
  conv => rhs; rw [hiu]
  rw [layerF_at tws st h _ _ _ hdv (by omega), mulG_point, show (2 * (u % h) + b) / 2 = u % h by omega,
    show (2 * (u % h) + b) % 2 = b by omega]
  simp only [Nat.add_assoc]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rfl
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact LawfulCommRing.add_assoc _ _ _

/-! ## The reads at the positions -/

/-- **The compiled reads** (`finalAtGo`) of the codeword's `N` entries `G` at `c`, at the last
stage's positions `i, …, i + n - 1` (words from `pq`, all below `N`), against their folds
(scratch indices from `pfi`): only `ok` changes, conjoined with the comparisons. -/
theorem finalAtGo_model (c N : Nat) (G : Nat → E) (pq pfi : Nat) (lq : List Nat) (lf : List E) :
    ∀ (n i : Nat) (t : Tok), i + n = lq.length → (∀ p < N, t.s.getD (c + p) zero = G p) → c + N < 2 ^ 63 →
      (∀ j < lq.length, t.ws.getD (pq + j) 0 = UInt64.ofNat (lq.getD j 0)) → (∀ x ∈ lq, x < N) →
      pq + lq.length ≤ t.ws.length →
      (∀ j < lq.length, t.s.getD (t.ws.getD (pfi + j) 0).toNat zero = lf.getD j zero) → pfi + lq.length ≤ t.ws.length →
      t.ws.length < 2 ^ 63 →
      finalAtGo (H := W) (UInt64.ofNat c) (UInt64.ofNat N) (UInt64.ofNat pq) (UInt64.ofNat pfi) (UInt64.ofNat i)
          (UInt64.ofNat n) t =
        { t with ok := t.ok && (List.range' i n).all fun j => decide (G (lq.getD j 0) = lf.getD j zero) }
  | 0, i, t, _, _, _, _, _, _, _, _, _ => by
    rw [finalAtGo]; simp only [not_lt_zero', ↓reduceDIte]; simp
  | n + 1, i, t, hin, hG, hcN, hpq, hlt, hpql, hfo, hpfil, hwl => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hi : i < lq.length := by omega
    have hmem : lq.getD i 0 ∈ lq := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hposN := hlt _ hmem
    have hpos : Ops.getW (H := W) t (UInt64.ofNat pq + UInt64.ofNat i) = UInt64.ofNat (lq.getD i 0) := by
      rw [ofNat_add, m_getW, toNat_small (by omega)]; exact hpq i hi
    rw [finalAtGo]; simp only [hp, ↓reduceDIte]
    have hlt' : UInt64.ofNat (lq.getD i 0) < UInt64.ofNat N := (BinPcsCClimb.lt_ofNat (by omega) (by omega)).2 hposN
    rw [hs, hpos]
    simp only [hlt', ↓reduceIte]
    have hc : Ops.get (H := W) t (UInt64.ofNat c + UInt64.ofNat (lq.getD i 0)) = G (lq.getD i 0) := by
      rw [m_get, ofNat_add, toNat_small (show c + lq.getD i 0 < 2 ^ 64 by omega), hG _ hposN]
    have hf : Ops.get (H := W) t (Ops.getW (H := W) t (UInt64.ofNat pfi + UInt64.ofNat i)) = lf.getD i zero := by
      rw [m_get, m_getW, ofNat_add, toNat_small (show pfi + i < 2 ^ 64 by omega), hfo i hi]
    have hA : Ops.assertZero (H := W) t (Ops.add (H := W) (G (lq.getD i 0)) (lf.getD i zero)) =
        { t with ok := t.ok && decide (G (lq.getD i 0) = lf.getD i zero) } := by
      show { t with ok := t.ok && decide ((add (G (lq.getD i 0)) (lf.getD i zero) : E) = zero) } = _
      rw [decide_add_eq_zero]
    rw [hc, hf, hA, BinPcsCClimb.ofNat_p1,
      finalAtGo_model c N G pq pfi lq lf n (i + 1) { t with ok := t.ok && decide (G (lq.getD i 0) = lf.getD i zero) }
        (by omega) hG hcN hpq hlt hpql hfo hpfil hwl]
    simp only [List.range'_succ, List.all_cons, Bool.and_assoc]

end words

section row

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

/-! ## The room the branch needs -/

/-- **The code's own test bounds the codeword**: when `fcWhole` takes the whole codeword for at
most `2^24` positions, `(finalVars + 1) 2^(logInvRate - 1)` is below the count (the shift does not
wrap: `logInvRate < 32`, `finalVars ≤ 16`), so `finalVars + logInvRate ≤ 36`. -/
theorem fcWhole_dF (hr : RowOk r) (np : Nat) (hnp : np < 2 ^ 24) (h : fcWhole W (UInt64.ofNat np) = true) :
    r.finalVars + r.logInvRate ≤ 36 := by
  obtain ⟨efv, -, -, -, elir⟩ := BinPcsCFinalCheck.consts_eq (Xw := Xw) ms r pf claims hr
  have hfv := hr.fv16; have hlir := hr.lir; have hlir1 := hr.lir1
  unfold fcWhole at h
  rw [efv, elir] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h32⟩, hlt⟩ := h
  have h32' : r.logInvRate < 32 := by
    have := UInt64.lt_iff_toNat_lt.1 h32; rwa [toNat_small (by omega)] at this
  have hP : 2 ^ (r.logInvRate - 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod : (r.finalVars + 1) * 2 ^ (r.logInvRate - 1) < 2 ^ 64 := by
    have := Nat.mul_le_mul (show r.finalVars + 1 ≤ 17 by omega) hP
    have h2 : (17 : Nat) * 2 ^ 30 < 2 ^ 64 := by decide
    omega
  rw [BinPcsCClimb.ofNat_p1, BinPcsCFold.sub1_ofNat hlir1 (by omega), BinPcsCMerkle.shl_ofNat' (by omega) hprod,
    BinPcsCClimb.lt_ofNat hprod (by omega)] at hlt
  by_cases hl20 : r.logInvRate ≤ 20
  · omega
  · obtain ⟨k, hk⟩ : ∃ k, r.logInvRate = 21 + k := ⟨r.logInvRate - 21, by omega⟩
    have e2 : 2 ^ (r.logInvRate - 1) = 2 ^ k * 2 ^ 20 := by rw [hk, show 21 + k - 1 = k + 20 by omega, Nat.pow_add]
    rw [e2, ← Nat.mul_assoc] at hlt
    have h16 : (r.finalVars + 1) * 2 ^ k < 16 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ 20) (by
      have : (16 : Nat) * 2 ^ 20 = 2 ^ 24 := by decide
      omega)
    have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
    have := Nat.mul_le_mul_left (r.finalVars + 1) (show k + 1 ≤ 2 ^ k by omega)
    have e3 : (r.finalVars + 1) * (k + 1) = r.finalVars * k + r.finalVars + k + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    omega

/-! ## The layers -/

omit [Permutation] in
theorem getD_map_range {α : Type} (g : Nat → α) (d : α) (n k : Nat) (hk : k < n) :
    ((List.range n).map g).getD k d = g k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

/-- **The compiled layers** (`fcLayers`): `n` layers from the `2^dF` entries `f` at `src` push,
per layer, the step's twiddles on the word list and the layer on the scratch list; the last
`2^dF` entries (at `c`) are `fcT` of `f`, the form `finalCodeword_fcT` gives `finalCodeword`. -/
theorem fcLayers_model (hr : RowOk r) (L : List (GF2_64 × List GF2_64)) (hLl : L.length = wordVars r + 1)
    (pre : List UInt64) (hpre : pre.length < 2 ^ 40) (dF : Nat) (hdF : dF ≤ 36) (hdF1 : r.finalVars + 1 ≤ dF)
    (hdFd : dF ≤ d0 r) :
    ∀ (n src : Nat) (X : List UInt64) (t : Tok) (f : Nat → E), n ≤ r.finalVars + 1 → t.ws = pre ++ rowWords (d0 r) L ++ X →
      (∀ k < 2 ^ dF, t.s.getD (src + k) zero = f k) → src + 2 ^ dF ≤ t.s.length →
      t.s.length + n * 2 ^ dF < 2 ^ 61 → t.ws.length + n * 2 ^ dF < 2 ^ 61 →
      ∃ (s' : List E) (ws' : List UInt64) (c : Nat),
        fcLayers (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat (d0 r)) (UInt64.ofNat dF) (UInt64.ofNat (totalFolds r))
          (UInt64.ofNat src) (UInt64.ofNat n) t = { t with s := t.s ++ s', ws := t.ws ++ ws' } ∧
        s'.length = n * 2 ^ dF ∧ ws'.length ≤ n * 2 ^ dF ∧ (n = 0 → c = src) ∧
        (0 < n → c + 2 ^ dF = t.s.length + s'.length) ∧
        ∀ k < 2 ^ dF, (t.s ++ s').getD (c + k) zero = fcT L.toArray (totalFolds r) n dF f k
  | 0, src, _, t, f, _, _, hf, _, _, _ => ⟨[], [], src, by rw [fcLayers]; simp only [not_lt_zero', ↓reduceDIte]; simp,
      by simp, by simp, fun _ => rfl, fun h => absurd h (by omega), fun k hk => by rw [List.append_nil]; exact hf k hk⟩
  | n + 1, src, X, t, f, hn, hws, hf, hsrc, hsl, hwl => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hfvw := hr.fv; have hbv := hr.bv70; have hlir := hr.lir
    have hnD : (n + 1) * 2 ^ dF = n * 2 ^ dF + 2 ^ dF := Nat.succ_mul _ _
    have hD36 : 2 ^ dF ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) hdF
    have hwv : wordVars r = r.bitVars - 6 := rfl
    have htf : totalFolds r = wordVars r - r.finalVars := rfl
    have hd0 : d0 r = r.bitVars - 6 + r.logInvRate := rfl
    have hd064 : d0 r < 64 := hr.d0
    generalize hst : totalFolds r + n = st
    have hstL : st + 1 ≤ L.length := by omega
    generalize hhb : dF - n - 1 = hb
    have hhbD : 2 ^ hb ≤ 2 ^ dF := Nat.pow_le_pow_right (by decide) (by omega)
    have hrl := rowWords_length (d0 r) L
    have hrows : (st + 1) * (d0 r + 1) ≤ L.length * (d0 r + 1) := Nat.mul_le_mul_right _ hstL
    rw [Nat.succ_mul] at hrows
    have hwsl : pre.length + L.length * (d0 r + 1) ≤ t.ws.length := by
      rw [hws]; simp only [List.length_append, hrl]; omega
    have hLd : L.length * (d0 r + 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega)
    generalize hrb : pre.length + st * (d0 r + 1) = rbN
    -- the table's row of step `st`, read at offset `k ≤ d0`
    have hrow : ∀ k ≤ d0 r, t.ws.getD (rbN + k) 0 =
        (gw (L.getD st (zero, [])).1 :: (List.range (d0 r)).map fun i => gw ((L.getD st (zero, [])).2.getD i zero)).getD k 0 := by
      intro k hk
      rw [hws, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show rbN + k - pre.length = st * (d0 r + 1) + k by omega, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, rowWords_getD (d0 r) L st k (by omega) hk]
    rw [fcLayers]; simp only [hp, ↓reduceDIte]
    rw [hs, BinPcsCClimb.sub_ofNat (show n ≤ dF by omega) (by omega), BinPcsCFold.sub1_ofNat (show 1 ≤ dF - n by omega) (by omega),
      hhb, ofNat_add (totalFolds r) n, hst, BinPcsCClimb.ofNat_p1 (d0 r), ofNat_mul, ofNat_add, hrb, m_lenW,
      BinPcsCFold.sub1_ofNat (show 1 ≤ dF by omega) (by omega), BinPcsCClimb.shl_ofNat (show dF - 1 < 64 by omega)]
    have ho : Ops.getW (H := W) t (UInt64.ofNat rbN) = gw (twiddle L.toArray st 0) := by
      rw [m_getW, toNat_small (by omega), show rbN = rbN + 0 from rfl, hrow 0 (Nat.zero_le _), twiddle_zero, array_getD_toList]
      rfl
    rw [ho, m_pushW]
    have htwA := twAll_model (descriptorWords ms r ++ Xw) pf claims L.toArray st rbN t.ws.length t.ws rfl hb 0
      { t with ws := t.ws ++ [gw (twiddle L.toArray st 0)] } (by simp)
      (fun k _ hk => by
        rw [show rbN + 1 + k = rbN + (k + 1) by omega, hrow (k + 1) (by omega), List.getD_cons_succ, getD_map_range _ _ _ _ (by omega), array_getD_toList])
      (by omega) (by rw [Nat.zero_add]; omega) (by omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, Nat.zero_add] at htwA
    rw [htwA]
    dsimp only
    rw [m_len]
    dsimp only
    obtain ⟨out, hout, hol, hov⟩ := fcLayer_model (descriptorWords ms r ++ Xw) pf claims L.toArray st
      ({ t with ws := t.ws ++ (List.range (2 ^ hb)).map fun k => gw (twiddle L.toArray st k) } : Tok) src t.ws.length hb dF
      (by omega) (by omega) hsrc (by show t.s.length < _; omega) (by omega)
      (fun j hj => by
        show (t.ws ++ _).getD _ 0 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD, getD_map_range _ _ _ _ hj])
    rw [hout]
    dsimp only
    obtain ⟨s'', ws'', c, he, hl, hwl', hc0, hcl, hv⟩ := fcLayers_model hr L hLl pre hpre dF hdF hdF1 hdFd n t.s.length
      (X ++ (List.range (2 ^ hb)).map fun k => gw (twiddle L.toArray st k))
      ({ t with s := t.s ++ out, ws := t.ws ++ (List.range (2 ^ hb)).map fun k => gw (twiddle L.toArray st k) } : Tok)
      (layerF L.toArray st (2 ^ hb) f) (by omega)
      (by show t.ws ++ _ = _; rw [hws]; simp only [List.append_assoc])
      (fun k hk => by
        show (t.s ++ out).getD _ zero = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD, hov k hk]
        exact layerF_congr L.toArray st (2 ^ hb) (2 ^ dF) _ f
          (by rw [← Nat.pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)) hf k hk)
      (by simp [hol])
      (by simp only [List.length_append, hol]; omega)
      (by simp only [List.length_append, List.length_map, List.length_range]; omega)
    rw [he]
    refine ⟨out ++ s'', (List.range (2 ^ hb)).map (fun k => gw (twiddle L.toArray st k)) ++ ws'', c, ?_, ?_, ?_,
      fun h => absurd h (by omega), fun _ => ?_, fun k hk => ?_⟩
    · simp only [List.append_assoc]
    · simp only [List.length_append, hol, hl]; omega
    · simp only [List.length_append, List.length_map, List.length_range]; omega
    · by_cases hn0 : n = 0
      · rw [hc0 hn0]; subst hn0; simp only [List.length_append, hol, hl]; omega
      · have := hcl (by omega); simp only [List.length_append] at this ⊢; omega
    · rw [← List.append_assoc, hv k hk, fcT_inner, hst, hhb]

/-! ## The whole branch -/

variable (Xw) in
/-- The final check's statement on its whole-codeword branch (`fcWhole`: many positions). -/
def WholeSpec (pre : List UInt64) : Prop :=
  ∀ (t : Tok) (X : List UInt64) (pq pfi : Nat) (lq : List Nat) (lf : List E),
    t.ws = pre ++ rowWords (d0 r) (twBases (d0 r) (wordVars r + 1)).toList ++ X →
    (∀ i < lq.length, t.ws.getD (pq + i) 0 = UInt64.ofNat (lq.getD i 0)) → (∀ x ∈ lq, x < 2 ^ 64) →
    (∀ x ∈ lq, x < 2 ^ (r.finalVars + r.logInvRate)) → pq + lq.length ≤ t.ws.length →
    (∀ i < lq.length, (t.ws.getD (pfi + i) 0).toNat < t.s.length) →
    (∀ i < lq.length, t.s.getD (t.ws.getD (pfi + i) 0).toNat zero = lf.getD i zero) →
    pfi + lq.length ≤ t.ws.length → lf.length = lq.length → lq.length < 2 ^ 24 →
    t.s.length < 2 ^ 40 → t.ws.length < 2 ^ 55 → fcWhole W (UInt64.ofNat lq.length) = true →
    (finalCheck (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat (twBases (d0 r) (wordVars r + 1)).toList.length)
      (UInt64.ofNat pq) (UInt64.ofNat lq.length) (UInt64.ofNat pfi) t).ok =
      (t.ok && finOf (finalCodeword r (twBases (d0 r) (wordVars r + 1)) pf.final) lq lf)

/-- **The whole-codeword branch decides as `queryPhase`'s last test**: for every row with
`RowOk`, every final polynomial of the row's length and every word list before the twiddle table
below `2^40`, the compiled branch (`fcFill`, `fcLayers`, `finalAtGo`) keeps the verdict exactly
when every fold equals `finalCodeword`'s entry at its position. -/
theorem wholeSpec_holds (hr : RowOk r) (hfin : pf.final.length = 2 ^ r.finalVars + 1) (pre : List UInt64)
    (hpre : pre.length < 2 ^ 40) : WholeSpec ms r pf claims Xw pre := by
  intro t X pq pfi lq lf hws hpv hp64 hpd hpq hfi hfo hpfi hfl hq24 hs hw hwh
  have hdF := fcWhole_dF (Xw := Xw) ms r pf claims hr lq.length hq24 hwh
  have hfv16 := hr.fv16; have hlir1 := hr.lir1; have hfvw := hr.fv; have hbv := hr.bv70
  obtain ⟨efv, etf, ed0, -, elir⟩ := BinPcsCFinalCheck.consts_eq (Xw := Xw) ms r pf claims hr
  obtain ⟨hLl, -⟩ := BinPcsCFinalAt.twBases_facts r
  generalize hLd : (twBases (d0 r) (wordVars r + 1)).toList = L at *
  have hLa : twBases (d0 r) (wordVars r + 1) = L.toArray := by rw [← hLd, Array.toArray_toList]
  rw [hLa]
  have hdFd : r.finalVars + r.logInvRate ≤ d0 r := by show _ ≤ r.bitVars - 6 + r.logInvRate; omega
  have hrep : 2 ^ (r.finalVars + 1) * 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1)) =
      2 ^ (r.finalVars + r.logInvRate) := by rw [← Nat.pow_add]; congr 1; omega
  unfold finalCheck
  simp only [hwh, ↓reduceIte, m_pushW, m_len]
  rw [efv, elir, ed0, etf, ofNat_add r.finalVars r.logInvRate, BinPcsCClimb.ofNat_p1 r.finalVars,
    BinPcsCClimb.sub_ofNat (show r.finalVars + 1 ≤ r.finalVars + r.logInvRate by omega) (by omega),
    BinPcsCClimb.shl_ofNat (r := r.finalVars + r.logInvRate - (r.finalVars + 1)) (by omega),
    BinPcsCClimb.shl_ofNat (r := r.finalVars + 1) (by omega),
    BinPcsCClimb.shl_ofNat (r := r.finalVars + r.logInvRate) (by omega)]
  generalize hf : (fun k => pf.final.getD (rev (r.finalVars + 1) (k / 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1)))) zero) = f
  obtain ⟨dF, hdFe⟩ : ∃ dF, r.finalVars + r.logInvRate = dF := ⟨_, rfl⟩
  rw [hdFe] at hdF hdFd hrep hpd hf ⊢
  have hD36 : 2 ^ dF ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) hdF
  have hfD : (r.finalVars + 1) * 2 ^ dF ≤ 17 * 2 ^ 36 := Nat.mul_le_mul (by omega) hD36
  have hlit : (17 : Nat) * 2 ^ 36 + 2 ^ 36 + 2 ^ 55 < 2 ^ 61 := by decide
  obtain ⟨mid, hmid, hml, hmv⟩ := fcFill_model (descriptorWords ms r ++ Xw) pf claims (r.finalVars + 1)
    (2 ^ (dF - (r.finalVars + 1))) (by omega) (Nat.pow_lt_pow_right (by decide) (by omega)) (2 ^ (r.finalVars + 1)) 0 t
    (by have : 2 ^ (r.finalVars + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega); omega)
  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hmid
  rw [hmid, hrep] at *
  obtain ⟨s', ws', c, hlay, hsl, hwl', -, hcl, hcv⟩ := fcLayers_model (Xw := Xw) ms r pf claims hr L hLl pre hpre dF hdF (by omega) hdFd
    (r.finalVars + 1) t.s.length X ({ t with s := t.s ++ mid } : Tok) f (Nat.le_refl _) hws
    (fun k hk => by
      show (t.s ++ mid).getD _ zero = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD, hmv k (by omega), Nat.zero_add, ← hf])
    (by show _ ≤ (t.s ++ mid).length; simp only [List.length_append]; omega)
    (by show (t.s ++ mid).length + _ < _; simp only [List.length_append]; omega)
    (by show t.ws.length + _ < _; omega)
  rw [hlay]
  dsimp only
  have hlen : t.s.length + mid.length + s'.length = c + 2 ^ dF := by
    have := hcl (by omega); simp only [List.length_append] at this; omega
  rw [List.length_append, List.length_append, hlen, BinPcsCClimb.sub_ofNat (Nat.le_add_left _ _) (by omega),
    Nat.add_sub_cancel]
  have hfa := finalAtGo_model (descriptorWords ms r ++ Xw) pf claims c (2 ^ dF) (fcT L.toArray (totalFolds r) (r.finalVars + 1) dF f)
    pq pfi lq lf lq.length 0 ({ t with s := t.s ++ mid ++ s', ws := t.ws ++ ws' } : Tok) (by omega) hcv (by omega)
    (fun j hj => by
      show (t.ws ++ ws').getD _ 0 = _
      rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]; exact hpv j hj)
    hpd (by show _ ≤ (t.ws ++ ws').length; simp only [List.length_append]; omega)
    (fun j hj => by
      show (t.s ++ mid ++ s').getD ((t.ws ++ ws').getD _ 0).toNat zero = _
      rw [BinPcsCClimb.getD_append_left t.ws ws' 0 (pfi + j) (by omega), List.append_assoc,
        BinPcsCClimb.getD_append_left _ _ _ _ (hfi j hj)]
      exact hfo j hj)
    (by show _ ≤ (t.ws ++ ws').length; simp only [List.length_append]; omega)
    (by show (t.ws ++ ws').length < _; simp only [List.length_append]; omega)
  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hfa
  rw [hfa]
  show (t.ok && _) = _
  congr 1
  unfold finOf
  rw [BinPcsCFinalCheck.zip_all_range _ 0 zero lq lf hfl]
  apply BinPcsCCols.all_congr_mem
  intro j hj
  rw [List.mem_range'_1] at hj
  have hpj : lq.getD j 0 < 2 ^ dF := by
    apply hpd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  rw [← hdFe] at hpj ⊢
  rw [BinPcsCFinalAt.finalCodeword_fcT r hlir1 L.toArray pf.final _ hpj, ← hf]
  have hfun : (fun k => pf.final.toArray.getD (bitRev (k / 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1)))
      (r.finalVars + 1)) zero) =
      fun k => pf.final.getD (rev (r.finalVars + 1) (k / 2 ^ (r.finalVars + r.logInvRate - (r.finalVars + 1)))) zero := by
    funext k; rw [BinPcsCFinalAt.bitRev_eq_rev, array_getD_toList]
  rw [hfun, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, hdFe]

/-- **The compiled final codeword's check decides as `queryPhase`'s last test**, on both
branches (`wholeSpec_holds`, `BinPcsCFinalCheck.finalGo_model`): `FinalCheckSpec` at the model's
check against `finalCodeword`, for every row with `RowOk`, every final polynomial of the row's
length (`shapeBad` false) and every word list before the twiddle table below `2^40`. -/
theorem finalCheck_model (hr : RowOk r) (hfin : pf.final.length = 2 ^ r.finalVars + 1) (pre : List UInt64)
    (hpre : pre.length < 2 ^ 40) :
    BinPcsCQuery.FinalCheckSpec ms r pf claims Xw pre (d0 r) (twBases (d0 r) (wordVars r + 1)).toList
      (finOf (finalCodeword r (twBases (d0 r) (wordVars r + 1)) pf.final)) := by
  intro t X pq pfi lq lf hws hpv hp64 hpd hpq hfi hfo hpfi hfl hq24 hs hw
  by_cases hwh : fcWhole W (UInt64.ofNat lq.length) = true
  · exact wholeSpec_holds (Xw := Xw) ms r pf claims hr hfin pre hpre t X pq pfi lq lf hws hpv hp64 hpd hpq hfi hfo hpfi hfl hq24 hs hw hwh
  · obtain ⟨hLl, hL⟩ := BinPcsCFinalAt.twBases_facts r
    generalize hLd : (twBases (d0 r) (wordVars r + 1)).toList = L at *
    have hLa : twBases (d0 r) (wordVars r + 1) = L.toArray := by rw [← hLd, Array.toArray_toList]
    rw [hLa]
    have hfv16 := hr.fv16; have hbv := hr.bv70; have hfvw := hr.fv
    have hwve : wordVars r = r.bitVars - 6 := rfl
    obtain ⟨efv, -, -, -, -⟩ := BinPcsCFinalCheck.consts_eq (Xw := Xw) ms r pf claims hr
    unfold finalCheck
    simp only [Bool.not_eq_true] at hwh
    simp only [hwh, Bool.false_eq_true, ↓reduceIte, m_pushW, m_len]
    rw [efv, BinPcsCClimb.shl_ofNat (by omega), BinPcsCFinalCheck.pushExts_model (descriptorWords ms r ++ Xw) pf claims 3 (2 ^ r.finalVars) t
      (Nat.pow_lt_pow_right (by decide) (by omega))]
    have hp16 : 2 ^ r.finalVars ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hfv16
    obtain ⟨s', he⟩ := BinPcsCFinalCheck.finalGo_model (Xw := Xw) ms r pf claims hr L hL (by omega) pre X hpre t.s.length pq pfi lq lf lq.length 0
      { t with s := t.s ++ (List.range (2 ^ r.finalVars)).map fun j => pextM pf 3 (UInt64.ofNat j) } (by omega) hq24 hws
      (fun k hk => by
        show (t.s ++ _).getD _ zero = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_range hk]
        simp [pextM, Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega)])
      (by simp) hpv hp64 hpq
      (fun j hj => by have := hfi j hj; show _ < (t.s ++ _).length; simp only [List.length_append]; omega)
      (fun j hj => by
        show (t.s ++ _).getD _ zero = _
        rw [BinPcsCClimb.getD_append_left _ _ _ _ (hfi j hj), hfo j hj]) hpfi hw
      (by
        simp only [List.length_append, List.length_map, List.length_range]
        have : lq.length * 2 ^ 18 < 2 ^ 42 := by have := Nat.mul_lt_mul_of_pos_right hq24 (show 0 < 2 ^ 18 by decide); omega
        omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at he
    rw [he]
    show (t.ok && _) = _
    congr 1
    unfold finOf
    rw [BinPcsCFinalCheck.zip_all_range _ 0 zero lq lf hfl]
    apply BinPcsCCols.all_congr_mem
    intro j hj
    rw [List.mem_range'_1] at hj
    have hpj : lq.getD j 0 < 2 ^ (r.finalVars + r.logInvRate) := by
      apply hpd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    rw [BinPcsCFinalAt.fcAt_eq r hr.lir1 L.toArray pf.final (by omega) _ hpj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]

end row

#assert_std_axioms rev_succ_low bitRevW_toNat foldl_push2 pairs_length pairs_getD fcT_inner pushRep_model fcFill_model
  xorGo_model twAll_model fcLayer_model finalAtGo_model fcWhole_dF getD_map_range fcLayers_model wholeSpec_holds
  finalCheck_model

end Dsig.Verifier.BinPcsCFinalWhole

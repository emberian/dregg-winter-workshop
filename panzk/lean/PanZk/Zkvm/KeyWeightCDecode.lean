import PanZk.Zkvm.KeyWeightCSound

/-! # The encoded key, decoded, and the small kernels of `KeyWeightC`

`decKey w` is the `KeyWeight.Key` whose encoding (the layout of
`Dsig.Sheetpan.KeyWeightC`'s docstring, written by `key_weight::encode`) is
the word function `w`. Record offsets are computed in `UInt64` exactly as
the compiled code computes them, so a record of the decoded key is the
record the compiled code reads, whatever the offsets are; only values the
evaluator does arithmetic on need bounds, and each lemma names those it
needs.

The kernels here: the segment selector (`segSel_eq`), the Frobenius basis
products (`tildeRun_eq`, `tildeGf_eq`, `tildeBeta2_eq`, `tildeBeta_eq`), the
word-shift pairing (`srcBit_eq`, `shiftBilinear_eq`), the constant bits
(`constBits_eq`) and the ladder monomials (`mono_eq`).
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open Dsig.Sheetpan (LaneRef WTerm WLin Cross WRow WRegion Term Lin Limbs Row Region Link)
open PanZk.Zkvm.KeyWeight (WordRegion Triple Fft PadRun WitnessSpan ConstEntry ConstTable Transcript
  CallRun DstSpan Squeeze Key Layout Seg sumMap prodMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-! ## The decoder -/

section decode

variable (w : UInt64 → UInt64)

/-- The records of the list whose count is word `c` and whose first record
    starts at word `w o` (`o = c + 1`, written as the compiled code writes it),
    each `size` words long. -/
def recs {α : Type} (c o size : UInt64) (f : UInt64 → α) : List α :=
  (List.range (w c).toNat).map fun i => f (w o + size * UInt64.ofNat i)

def decWTerm (e : UInt64) : WTerm :=
  { word := (w e).toNat, op := (w (e + 1)).toNat, lane := decLane w (e + 2) }

def decWLin (s : UInt64) : WLin :=
  { terms := recs w s (s + 1) 5 (decWTerm w), const := (w (s + 2)).toNat }

def decCross (r : UInt64) : Cross :=
  { seg := (w (r + 12)).toNat, word := (w (r + 13)).toNat, wordVars := (w (r + 14)).toNat,
    laneVars := (w (r + 15)).toNat, laneBase := (w (r + 16)).toNat, op := (w (r + 17)).toNat }

def decWRow (r : UInt64) : WRow :=
  { start := (w r).toNat, count := (w (r + 1)).toNat, a := decWLin w (r + 2), b := decWLin w (r + 5),
    c := decWLin w (r + 8), cross := if w (r + 11) == 0 then none else some (decCross w r) }

def decWRegion (g : UInt64) : WordRegion :=
  { region :=
      { seg := (w g).toNat, laneVars := (w (g + 1)).toNat, wordVars := (w (g + 2)).toNat,
        rows := recs w (g + 4) (g + 5) 18 (decWRow w) },
    minRowVars := (w (g + 3)).toNat }

def limbsAt (o : UInt64) : Limbs := ⟨w o, w (o + 1), w (o + 2), w (o + 3), w (o + 4)⟩

def decTerm (e : UInt64) : Term :=
  { slot := (w e).toNat, frob := (w (e + 1)).toNat, lane := decLane w (e + 2),
    gf := if w (e + 5) == 0 then none else some (w (e + 6)).toNat }

def decLin (s : UInt64) : Lin := { terms := recs w s (s + 1) 7 (decTerm w), const := limbsAt w (s + 2) }

def decRow (r : UInt64) : Row :=
  { start := (w r).toNat, count := (w (r + 1)).toNat, a := decLin w (r + 2), b := decLin w (r + 9),
    c := decLin w (r + 16) }

def decRegion (g : UInt64) : Region :=
  { seg := (w g).toNat, laneVars := (w (g + 1)).toNat, slotVars := (w (g + 2)).toNat, packed := w (g + 3),
    minRowVars := (w (g + 4)).toNat, tailStart := (w (g + 5)).toNat,
    tailEnd := if w (g + 6) == 0 then none else some (w (g + 7)).toNat,
    rows := recs w (g + 8) (g + 9) 23 (decRow w) }

def decLink (r : UInt64) : Link :=
  { srcSeg := (w r).toNat, srcBase := (w (r + 1)).toNat, srcStride := (w (r + 2)).toNat,
    dstSeg := (w (r + 3)).toNat, dstBase := (w (r + 4)).toNat, dstStride := (w (r + 5)).toNat,
    count := (w (r + 6)).toNat, pairs := recs w (r + 7) (r + 8) 2 fun p => ((w p).toNat, (w (p + 1)).toNat) }

def decTriple (t : UInt64) : Triple :=
  { aSeg := (w t).toNat, aBase := (w (t + 1)).toNat, aStride := (w (t + 2)).toNat,
    bSeg := (w (t + 3)).toNat, bBase := (w (t + 4)).toNat, bStride := (w (t + 5)).toNat,
    cSeg := (w (t + 6)).toNat, cBase := (w (t + 7)).toNat, cStride := (w (t + 8)).toNat,
    count := (w (t + 9)).toNat,
    triples := recs w (t + 10) (t + 11) 3 fun p => ((w p).toNat, (w (p + 1)).toNat, (w (p + 2)).toNat) }

def decFft : Fft :=
  { tuple := w 16 != 0, finalVars := (w 17).toNat, logInvRate := (w 18).toNat, batchVars := (w 19).toNat,
    cwSeg := (w 20).toNat, coeffsSeg := (w 21).toNat, coeffsSub := (w 22).toNat }

def decPadRun (r : UInt64) : PadRun :=
  { pStart := (w r).toNat, pStride := (w (r + 1)).toNat, count := (w (r + 2)).toNat, kWords := (w (r + 3)).toNat }

def decEntry (e : UInt64) : ConstEntry :=
  { wordOffset := (w e).toNat, wordLen := (w (e + 1)).toNat,
    occurrences := recs w (e + 2) (e + 3) 3 fun o => ((w o).toNat, (w (o + 1)).toNat, (w (o + 2)).toNat) }

def decSpan (s : UInt64) : WitnessSpan :=
  { offset := (w s).toNat, seg := (w (s + 1)).toNat, base := (w (s + 2)).toNat, stride := (w (s + 3)).toNat,
    count := (w (s + 4)).toNat, streamStride := (w (s + 5)).toNat, slots := w (s + 6) != 0,
    elems := (w (s + 7)).toNat }

def decTranscript : Transcript :=
  { keccakSeg := (w 23).toNat, tCalls := (w 24).toNat, padRuns := recs w 25 26 4 (decPadRun w),
    constRuns := recs w 27 28 3 fun c => ((w c).toNat, recs w (c + 1) (c + 2) 1 w),
    table := if w 29 == 0 then none else
      some { seg := (w 30).toNat, base := (w 31).toNat, entries := recs w 32 33 4 (decEntry w) },
    spans := recs w 34 35 8 (decSpan w), restarts := recs w 36 37 1 fun p => (w p).toNat }

def decCallRun (r : UInt64) : CallRun :=
  { pStart := (w r).toNat, pStride := (w (r + 1)).toNat, count := (w (r + 2)).toNat, used := (w (r + 3)).toNat,
    offset := (w (r + 4)).toNat }

def decDstSpan (d : UInt64) : DstSpan :=
  { offset := (w d).toNat, stride := (w (d + 1)).toNat, seg := (w (d + 2)).toNat, base := (w (d + 3)).toNat,
    strideWords := (w (d + 4)).toNat, count := (w (d + 5)).toNat, elemWords := (w (d + 6)).toNat }

def decSqueeze : Squeeze :=
  { keccakSeg := (w 38).toNat, runs := recs w 39 40 5 (decCallRun w), spans := recs w 41 42 7 (decDstSpan w) }

def decLayout : Layout :=
  { bitVars := (w 0).toNat, segs := recs w 1 2 2 fun s => ⟨(w s).toNat, (w (s + 1)).toNat⟩ }

/-- The key whose encoding is `w`. -/
def decKey : Key :=
  { layout := decLayout w, words := recs w 3 4 6 (decWRegion w), exts := recs w 5 6 10 (decRegion w),
    ranges := recs w 7 8 9 (decLink w), triples := recs w 9 10 12 (decTriple w),
    dynamic := recs w 11 12 1 fun p => (w p).toNat, minLinkDims := ((w 13).toNat, (w 14).toNat, (w 15).toNat),
    fft := decFft w, transcript := decTranscript w, squeeze := decSqueeze w, priors := (w 43).toNat }

end decode

/-! ## Lists of records -/

theorem sumMap_map {α β : Type} (xs : List α) (f : α → β) (g : β → E) :
    sumMap (xs.map f) g = sumMap xs (fun a => g (f a)) := by
  simp [sumMap, List.foldr_map]

theorem zipIdx_map_range {α : Type} (n : Nat) (f : Nat → α) :
    ((List.range n).map f).zipIdx = (List.range n).map fun k => (f k, k) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

/-- A sum over the records of a list and their indices. -/
theorem sumMap_recs {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) (g : α × Nat → E) :
    sumMap (recs w c o size f).zipIdx g =
      sumMap (List.range (w c).toNat) fun k => g (f (w o + size * UInt64.ofNat k), k) := by
  unfold recs
  rw [zipIdx_map_range, sumMap_map]

theorem sumMap_recs' {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) (g : α → E) :
    sumMap (recs w c o size f) g =
      sumMap (List.range (w c).toNat) fun k => g (f (w o + size * UInt64.ofNat k)) := by
  unfold recs
  rw [sumMap_map]

theorem recs_length {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) :
    (recs w c o size f).length = (w c).toNat := by
  simp [recs]

theorem recs_getD {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) (d : α) (i : Nat) :
    (recs w c o size f).getD i d = if i < (w c).toNat then f (w o + size * UInt64.ofNat i) else d := by
  unfold recs
  split
  · rename_i h; simp [h]
  · rename_i h; simp [List.getD_eq_getElem?_getD, h]

theorem mem_recs {α : Type} {w : UInt64 → UInt64} {c o size : UInt64} {f : UInt64 → α} {a : α} :
    a ∈ recs w c o size f ↔ ∃ k < (w c).toNat, a = f (w o + size * UInt64.ofNat k) := by
  simp [recs, eq_comm]

theorem ofNat_toNat {k : Nat} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

theorem ofNat_toNat_lt {k n : Nat} (h : k < n) (hn : n < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h hn)

theorem ofNat_toNat_lt' {k : Nat} {n : UInt64} (h : k < n.toNat) : (UInt64.ofNat k).toNat = k :=
  ofNat_toNat_lt h n.toNat_lt

/-! ## Vectors of coordinates -/

section vectors

variable {env : Env}

theorem pv_take_min (b n k : UInt64) :
    (pv env.x b n n).take k.toNat = pv env.x b (min k n) (min k n) := by
  apply List.ext_getElem
  · simp only [List.length_take, pv_length, min_toNat] <;> omega
  · intro u h1 h2
    simp only [List.length_take, pv_length] at h1
    simp only [List.getElem_take, pv, List.getElem_map, List.getElem_range, min_toNat]
    simp [show u < n.toNat by omega, show u < min k.toNat n.toNat by omega]

theorem pv_take_nat (b n : UInt64) (k : Nat) (hk : k < 2 ^ 64) :
    (pv env.x b n n).take k = pv env.x b (min (UInt64.ofNat k) n) (min (UInt64.ofNat k) n) := by
  rw [← pv_take_min, UInt64.toNat_ofNat_of_lt' hk]

theorem pv_drop_nat (b n : UInt64) (k : Nat) (hn : n.toNat < 2 ^ 63) (hk : k < 2 ^ 63) :
    (pv env.x b n n).drop k = pv env.x (b + UInt64.ofNat k) (sub0 n (UInt64.ofNat k)) (sub0 n (UInt64.ofNat k)) := by
  have := pv_drop_k (env := env) b n (UInt64.ofNat k) hn (by rw [ofNat_toNat (by omega)]; omega)
  rwa [ofNat_toNat (by omega)] at this

theorem pv_padTo (b l m : UInt64) (h : l.toNat ≤ m.toNat) :
    KeyWeight.padTo m.toNat (pv env.x b l l) = pv env.x b l m := by
  apply List.ext_getElem
  · simp [KeyWeight.padTo]; omega
  · intro u h1 h2
    simp only [pv_length] at h2
    simp only [KeyWeight.padTo, pv]
    by_cases hu : u < l.toNat
    · rw [List.getElem_append_left (by simpa using hu)]; simp [hu]
    · rw [List.getElem_append_right (by simpa using hu)]; simp [hu]

theorem pv_getD_ite (b l n : UInt64) (k : Nat) :
    (pv env.x b l n).getD k 0 = if k < n.toNat ∧ k < l.toNat then env.x.getD (b + UInt64.ofNat k).toNat 0 else 0 := by
  by_cases hk : k < n.toNat
  · simp [pv, hk, List.getD_eq_getElem?_getD]
  · simp [pv, hk, List.getD_eq_getElem?_getD]

end vectors

/-! ## Small kernels -/

section kernels

variable {env : Env}

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

theorem rd_def (i : UInt64) : rd (Model env) i = env.w i := rfl

/-- `rd_def` as a rewrite that is not a definitional unfolding, so `simp`
    rewrites the conditions of `if`s through their congruence lemmas and
    their `Decidable` instances follow. -/
theorem rd_eq (i : UInt64) : rd (Model env) i = env.w i := by
  obtain ⟨x, w, c, h0, h1⟩ := env; rfl

theorem gf_def (x : UInt64) : (Ops.gf x : Model env) = env.c.gf x := rfl

theorem xFrob_def (t : UInt64) : (Ops.xFrob t : Model env) = env.c.xFrob t.toNat := rfl

theorem yPow_def (f k : UInt64) : (Ops.yPow f k : Model env) = env.c.yPow f.toNat k.toNat := rfl

theorem ext_def (o : UInt64) : (Ops.ext o : Model env) = env.c.ext (limbsAt env.w o) := rfl

theorem mono_def (b n i : UInt64) :
    (Ops.mono b n i : Model env) = KeyWeight.mono (pv env.x b n n) n.toNat i.toNat := by
  show KeyWeight.mono (vec env.x b n) n.toNat i.toNat = _
  rw [vec_pv]

/-- `KeyWeight.tildeRun` as a product over positions. -/
theorem tildeRun_prod (c : KeyWeight.Consts E) (f : Nat) (xs : List E) (u : Nat) :
    KeyWeight.tildeRun c f u xs =
      prodMap (List.range xs.length) fun k => 1 + xs.getD k 0 + xs.getD k 0 * c.xFrob ((f + (u + k)) % 64) := by
  induction xs generalizing u with
  | nil => rfl
  | cons r rs ih =>
    rw [KeyWeight.tildeRun, ih, List.length_cons, List.range_succ_eq_map]
    simp only [prodMap, List.foldr_cons, List.foldr_map, List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_zero]
    congr 2
    funext k acc
    rw [show u + 1 + k = u + (k + 1) by omega]

theorem tildeRun_eq (f b n : UInt64) (hf : f.toNat < 2 ^ 32) (hn : n.toNat < 2 ^ 32) :
    (@Kept.tildeRun (Model env) (instModel env) _ f b n : E) = KeyWeight.tildeRun env.c f.toNat 0 (pv env.x b n n) := by
  rw [Kept.tildeRun_eq]
  unfold tildeRun
  rw [prod_eq, tildeRun_prod, pv_length]
  apply prodMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  rw [pv_getD_ite]
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
  simp only [hk, and_self, ite_true, add_def, mul_def, one_def, coord_def, xFrob_def]
  congr 3
  rw [UInt64.toNat_mod, add_toNat (by rw [hk']; omega), hk']
  simp

theorem tildeGf_eq (frob b n : UInt64) (hn : n.toNat < 2 ^ 32) :
    (tildeGf (H := Model env) frob b n : E) = KeyWeight.tildeGf env.c frob.toNat (pv env.x b n n) := by
  unfold tildeGf KeyWeight.tildeGf
  have h64 : (frob % 64).toNat = frob.toNat % 64 := UInt64.toNat_mod _ _
  rw [tildeRun_eq _ _ _ (by rw [h64]; omega) (by rw [min_toNat]; omega), h64,
    show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_take_min]

theorem eqIdx_nil (i : Nat) : KeyWeight.eqIdx ([] : List E) i = 1 := rfl

/-- `KeyWeight.tildeBeta` from its two inputs: the low six coordinates `A`
    and the three basis coordinates `K`. -/
def tbeta (c : KeyWeight.Consts E) (f : Nat) (A K : List E) : E :=
  (KeyWeight.eqIdx K 0 + sumMap [1, 2, 3, 4] fun i => KeyWeight.eqIdx K i * c.yPow f i) *
    KeyWeight.tildeRun c f 0 A

theorem tildeBeta_tbeta (c : KeyWeight.Consts E) (frob : Nat) (rho : List E) :
    KeyWeight.tildeBeta c frob rho = tbeta c (frob % 320) (rho.take 6) ((rho.drop 6).take 3) := rfl

theorem tildeBeta2_eq (frob lb ln kb kn : UInt64) (hl : ln.toNat < 2 ^ 32) :
    (tildeBeta2 (H := Model env) frob lb ln kb kn : E) =
      tbeta env.c (frob.toNat % 320) (pv env.x lb ln ln) (pv env.x kb kn kn) := by
  unfold tildeBeta2 tbeta
  have h320 : (frob % 320).toNat = frob.toNat % 320 := UInt64.toNat_mod _ _
  rw [mul_def, add_def, tildeRun_eq _ _ _ (by rw [h320]; omega) hl, h320, sum_eq, eqIdx_def]
  congr 2
  simp only [sumMap, List.range, List.range.loop, List.foldr_cons, List.foldr_nil, mul_def, eqIdx_def,
    yPow_def]
  rfl

theorem tildeBeta_eq (frob b n : UInt64) (hn : n.toNat < 2 ^ 32) :
    (tildeBeta (H := Model env) frob b n : E) = KeyWeight.tildeBeta env.c frob.toNat (pv env.x b n n) := by
  unfold tildeBeta
  rw [tildeBeta2_eq _ _ _ _ _ (by rw [min_toNat]; omega), tildeBeta_tbeta,
    show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_take_min, pv_drop_k _ _ _ (by omega) (by decide),
    show (3 : Nat) = (3 : UInt64).toNat from rfl, pv_take_min]

/-- The segment selector at the layout `L` whose segments the key's words give. -/
theorem segSel_eq (s b n : UInt64) (hn : n.toNat < 2 ^ 32)
    (hv : ∀ s, s < env.w 1 → (env.w (env.w 2 + 2 * s)).toNat < 64) :
    (segSel (H := Model env) s b n : E) =
      KeyWeight.segSel (decLayout env.w) s.toNat (pv env.x b n n) := by
  unfold segSel KeyWeight.segSel segVars segOffset Layout.seg decLayout
  simp only [rd_def]
  rw [recs_getD]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.ofNat_toNat]
  by_cases h : s.toNat < (env.w 1).toNat
  · have hv' := hv s (UInt64.lt_iff_toNat_lt.2 h)
    simp only [h, ite_true]
    rw [eqIdx_def, pv_drop_k _ _ _ (by omega) (by omega), UInt64.toNat_div, pow2_toNat _ hv']
  · simp only [h, ite_false]
    rw [eqIdx_def]
    show KeyWeight.eqIdx (pv env.x (b + 0) (sub0 n 0) (sub0 n 0)) (0 / pow2 0).toNat = KeyWeight.eqIdx _ _
    rw [← pv_drop_k _ _ _ (by omega) (by decide)]
    rfl

theorem rsm_sub_toNat (dst op : UInt64) (hd : dst.toNat < 64) :
    (dst + 64 - op / 1048576 % 64).toNat = dst.toNat + 64 - op.toNat / 1048576 % 64 := by
  have hx : (op / 1048576 % 64).toNat = op.toNat / 1048576 % 64 := by
    rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have h64 : op.toNat / 1048576 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hadd : (dst + 64).toNat = dst.toNat + 64 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx, hadd]; omega), hadd, hx]

/-- The compiled `rsmSrc` reads as the spec's, for a destination bit below 64. -/
theorem rsmSrc_val (op dst p : UInt64) (hd : dst.toNat < 64) :
    (rsmSrc op dst p).toNat = (Dsig.Sheetpan.rsmSrc op.toNat dst.toNat p.toNat).getD 64 := by
  have hl : (op / 67108864 % 64).toNat = op.toNat / 67108864 % 64 := by
    rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have hc : ((dst + 64 - op / 1048576 % 64) % p ≤ op / 67108864 % 64) ↔
      ((dst.toNat + 64 - op.toNat / 1048576 % 64) % p.toNat ≤ op.toNat / 67108864 % 64) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, rsm_sub_toNat dst op hd, hl]
  unfold rsmSrc Dsig.Sheetpan.rsmSrc
  by_cases h : (dst.toNat + 64 - op.toNat / 1048576 % 64) % p.toNat ≤ op.toNat / 67108864 % 64
  · rw [if_pos (hc.2 h), if_pos h, Option.getD_some]
    have ha : (op / 16384 % 64).toNat = op.toNat / 16384 % 64 := by
      rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
    have hr : (op / 256 % 64).toNat = op.toNat / 256 % 64 := by
      rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
    have hm : (min (dst + op / 16384 % 64) 63).toNat = min (dst.toNat + op.toNat / 16384 % 64) 63 := by
      have : (dst + op / 16384 % 64).toNat = dst.toNat + op.toNat / 16384 % 64 := by
        rw [UInt64.toNat_add, ha]; have := Nat.mod_lt (op.toNat / 16384) (show 0 < 64 by decide); omega
      rw [min_toNat, this]; rfl
    rw [UInt64.toNat_mod, UInt64.toNat_add, hm, hr]
    simp
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]; rfl

/-- The block length of an `Rsm` tag `128 + k`, `k ≤ 6`, is `2 ^ k`. -/
theorem shl_period (op : UInt64) (T : Nat) (hr : 128 ≤ T ∧ T ≤ 134) (ht : (op % 256).toNat = T) :
    ((1 : UInt64) <<< (op % 256 - 128)).toNat = 2 ^ (T - 128) := by
  have hk : (op % 256 - 128).toNat = T - 128 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ht]; simp; omega), ht]; simp
  rw [UInt64.toNat_shiftLeft, hk, Nat.mod_eq_of_lt (show T - 128 < 64 by omega)]
  have h6 : 2 ^ (T - 128) ≤ 64 := by
    calc 2 ^ (T - 128) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 64 := by decide
  simp [Nat.shiftLeft_eq]
  omega

theorem srcBit_val (op dst : UInt64) (hd : dst.toNat < 64) :
    (srcBit op dst).toNat = (Dsig.Sheetpan.srcBit op.toNat dst.toNat).getD 64 := by
  unfold srcBit Dsig.Sheetpan.srcBit
  have ht : (op % 256).toNat = op.toNat % 256 := UInt64.toNat_mod _ _
  have hh : (op / 65536).toNat = op.toNat / 65536 := UInt64.toNat_div _ _
  generalize hsU : op / 256 % 256 = s
  have hs : s.toNat = op.toNat / 256 % 256 := by rw [← hsU, UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have hs256 : s.toNat < 256 := by rw [hs]; exact Nat.mod_lt _ (by decide)
  rw [← hs]
  simp only [beq_toNat, ht, hh, bit_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ge_iff_le,
    UInt64.toNat_zero, UInt64.reduceToNat]
  generalize hT : op.toNat % 256 = T
  generalize op.toNat / 65536 = Hh
  have hd32 : (dst % 32).toNat = dst.toNat % 32 := UInt64.toNat_mod _ _
  by_cases hgen : 9 ≤ T ∧ (T < 128 ∨ 134 < T)
  · have hne : ∀ k, k < 9 → (T == k) = false := fun k hk => by simp; omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
      hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide), Bool.false_eq_true, ite_false]
    (repeat' split) <;> (try simp_all) <;> omega
  by_cases hr : 128 ≤ T ∧ T ≤ 134
  · obtain ⟨u, rfl⟩ : ∃ u, T = u + 9 := ⟨T - 9, by omega⟩
    have hT' : (op % 256).toNat = u + 9 := ht.trans hT
    have hne : ∀ k, k < 9 → (u + 9 == k) = false := fun k hk => by simp; omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
      Bool.false_eq_true, ite_false]
    try dsimp only
    by_cases hop : op.toNat < 4294967296
    · simp only [decide_eq_true hr.1, decide_eq_true hr.2, decide_eq_true hop, Bool.and_self,
        ite_true, hr.1, hr.2, hop, and_self]
      simp only [decide_true, ite_true]
      rw [rsmSrc_val op dst _ hd, shl_period op (u + 9) hr hT']
    · simp only [decide_eq_false hop, Bool.and_false, Bool.false_eq_true, ite_false, hop, and_false,
        Option.getD_none, decide_false]
      rfl
  have e : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 ∨ T = 7 ∨ T = 8 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp only [Nat.reduceBEq, ite_true, ite_false, Bool.false_eq_true]
  all_goals (repeat' split) <;>
    (try simp_all [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
      min_toNat, UInt64.size, Decidable.imp_iff_not_or]) <;> omega

theorem srcBit_lt (op d : Nat) (hd : d < 64) (v : Nat) (h : Dsig.Sheetpan.srcBit op d = some v) : v < 64 := by
  unfold Dsig.Sheetpan.srcBit at h
  generalize op % 256 = T at h
  generalize op / 256 % 256 = S at h
  generalize op / 65536 = Hh at h
  have e : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 ∨ T = 7 ∨ T = 8 ∨ 9 ≤ T := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h9
  rotate_left 9
  · obtain ⟨m, rfl⟩ : ∃ m, T = m + 9 := ⟨T - 9, by omega⟩
    simp at h
    exact Dsig.Sheetpan.rsmSrc_lt h.2
  all_goals simp only at h
  all_goals (repeat' split at h) <;> (try simp only [reduceCtorEq] at h) <;>
    (try obtain rfl := Option.some.inj h) <;> (repeat' split) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at *) <;> omega

/-- `srcBit` with the absent source as `64`. -/
theorem srcBit_eq (op dst : UInt64) (hd : dst.toNat < 64) :
    (Dsig.Sheetpan.srcBit op.toNat dst.toNat).getD 64 = (srcBit op dst).toNat ∧
      ((srcBit op dst).toNat < 64 ↔ (Dsig.Sheetpan.srcBit op.toNat dst.toNat).isSome) := by
  rw [srcBit_val op dst hd]
  refine ⟨rfl, ?_⟩
  cases h : Dsig.Sheetpan.srcBit op.toNat dst.toNat with
  | none => simp
  | some v => simpa using srcBit_lt _ _ hd v h

theorem shiftBilinear_eq (op jb jn hb hn : UInt64) :
    (@Kept.shiftBilinear (Model env) (instModel env) _ op jb jn hb hn : E) =
      KeyWeight.shiftBilinear op.toNat (pv env.x jb jn jn) (pv env.x hb hn hn) := by
  rw [Kept.shiftBilinear_eq]
  unfold shiftBilinear KeyWeight.shiftBilinear
  rw [sumIf_eq, show (64 : UInt64).toNat = 64 from rfl]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  obtain ⟨h1, h2⟩ := srcBit_eq op (UInt64.ofNat k) (by rw [hk']; exact hk)
  rw [hk'] at h1 h2
  cases hs : Dsig.Sheetpan.srcBit op.toNat k with
  | none =>
    rw [hs] at h2
    have : ¬ srcBit op (UInt64.ofNat k) < 64 := by rw [UInt64.lt_iff_toNat_lt]; simpa using h2
    simp only [this, decide_false, ite_false, Bool.false_eq_true]
  | some v =>
    rw [hs] at h1 h2
    have : srcBit op (UInt64.ofNat k) < 64 := by rw [UInt64.lt_iff_toNat_lt]; simp at h2; exact h2
    simp only [this, decide_true, ite_true, mul_def, eqIdx_def, hk']
    simp only [Option.getD_some] at h1
    rw [h1]

theorem constBits_eq (x jb jn : UInt64) :
    (constBits (H := Model env) x jb jn : E) = KeyWeight.constBits x.toNat (pv env.x jb jn jn) := by
  unfold constBits KeyWeight.constBits
  rw [sumIf_eq, show (64 : UInt64).toNat = 64 from rfl]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  rw [bit_eq, hk', eqIdx_def, hk']

/-- The compiled ladder monomial is `KeyWeight.mono` of the `n` ladder coordinates. -/
theorem mono_eq (b n wd i : UInt64) :
    (mono (H := Model env) b n wd i : E) = KeyWeight.mono (pv env.x b n n) wd.toNat i.toNat := by
  unfold mono KeyWeight.mono
  split
  · rename_i h
    have h' : wd.toNat ≤ n.toNat := UInt64.le_iff_toNat_le.1 h
    rw [mono_def]
    unfold KeyWeight.mono
    apply prodMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    rw [pv_getD_ite, pv_getD_ite]
    have : k < n.toNat := by omega
    simp [hk, this]
  · rw [prod_eq]
    apply prodMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
    rw [bit_eq, hk', pv_getD_ite]
    split
    · rw [vat_eq, hk']
      by_cases hn : k < n.toNat
      · simp [hn]
      · simp [hn]
    · exact env.gf1

end kernels

end PanZk.Zkvm.KeyWeightCSound

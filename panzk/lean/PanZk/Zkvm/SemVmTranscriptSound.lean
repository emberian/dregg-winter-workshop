import PanZk.Zkvm.TransparentReplaySound
import PanZk.Zkvm.SemVmTranscript
import Dsig.Tactics.StdAxioms

/-! # What the opening's transcript chain establishes

`SemVmTranscript.txSrc L bits powBits tbl` is the region whose lane `u` is
duplex call `u` of a `BinPcs` opening's transcript: it reads its 91-word
template row `u` of the public table `tbl`, reads up to 16 message words from
the arena, checks the template's constant words, permutes the padded block,
and on a drawn-from call checks the 17 rate words against the arena's copy, the
grinding word and the sampled query words. This file states what a chain of its
lanes means in terms of the template rows alone, and proves it for every table,
heap and start state.

* `TxLane sponge heap bitsMask powMask T st out`: lane facts of one row `T`
  (the template words, raw): some message words, equal to the arena words at
  the row's cell and parity when the row reads any, satisfy the row's constant
  checks; `out` is a permutation step (`PermStep`) of the padded block the row's
  masks and pads form from `st`; and on a drawn-from row the arena's 17 words at
  the row's output cell are `out`'s rate words, the grinding word is clear under
  `powMask`, and every selected query word is the rate word under `bitsMask`.
* `TxRows`: those facts row after row, each row's `out` the next row's state.
* `tx_chain_sound`: a record of the region that derives in the book's
  semantics with status `0`, at lane `u < L` with state `st`, gives `TxRows` on
  the rows `u .. L - 1` and returns `L - 1`.

The proof follows `TransparentReplay.replay_sound`: `txSrc_ops` names the
region's operations by position (checked by the kernel), `run_sat` gives their
equations, `lane_values` reads one lane's meaning off them, and the chain
follows the adjacent calls. What the template words of a `TxPlan` are, and that
its call lanes are the duplex calls of `BinPcsVerify`'s bound transcript, is
the next layer's statement. -/

namespace PanZk.Zkvm.SemVmTranscript

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentReplay

set_option autoImplicit false

/-! ## The region's operations, by position

Values `0` and `1` are the lane index and its second argument, `2 .. 26` the
state, `27 .. 31` the constants `1`, the region id, `0`, the query mask and the
grinding mask, `32 .. 122` the template row (`32 + i` is template word `i`). -/

/-- The value id of word `m` of the nine cells a read at value base `nw` reads. -/
def cwId (nw m : Nat) : Nat := nw + 4 * (m / 2) + m % 2

/-- Nine cells from the cell value `a` under `en`, at value base `nw`. -/
def cellsOps (en a nw : Nat) : List SOp :=
  [.consRead en a] ++ (List.range 8).flatMap fun i =>
    [.const (BitVec.ofNat 64 (i + 1)), .add a (nw + 2 + 4 * i), .consRead en (nw + 3 + 4 * i)]

/-- The constants and the template read. -/
def txHeadOps (rid bits powBits : Nat) (tbl : List (List (BitVec 64))) : List SOp :=
  [.const 1#64, .const (BitVec.ofNat 64 rid), .const 0#64,
    .const (BitVec.ofNat 64 (if bits = 0 then 0 else 2 ^ bits - 1)),
    .const (BitVec.ofNat 64 (if powBits = 0 then 0 else 2 ^ powBits - 1)),
    .tread 27 0 tbl (.shift 0) templateWidth]

/-- The message words (`157 + w`), selected by the row's parity. -/
def msgOps : List SOp :=
  cellsOps 34 32 123 ++ (List.range 16).map fun w => .mux 33 (cwId 123 (w + 1)) (cwId 123 w)

/-- The constant checks: `(c_w & cm_w) ^ cv_w` (`174 + 2 w`), their or (`220`)
and its mask (`221`). -/
def constOps : List SOp :=
  ((List.range 16).flatMap fun w => [.and (157 + w) (74 + w), .xor (173 + 2 * w) (90 + w)]) ++
    [.or 29 174] ++ ((List.range 15).map fun w => .or (205 + w) (176 + 2 * w)) ++ [.neZero 220]

/-- The padded block: word `w < 16` at `224 + 3 w`, word 16 at `270`. -/
def inpOps : List SOp :=
  ((List.range 16).flatMap fun w => [.and (157 + w) (42 + w), .xor (222 + 3 * w) (58 + w), .xor (2 + w) (223 + 3 * w)]) ++
    [.xor 18 41]

/-- The permutation's 25 input values. -/
def inpIds : List Nat := (List.range 16).map (fun w => 224 + 3 * w) ++ [270] ++ (List.range 8).map (fun i => 19 + i)

/-- The rate words' check: the arena's 17 words (`cwId 296`), their differences
with the output (`330 + w`), the or (`363`) and the mask under the drawn-from
bit (`365`). -/
def blockOps : List SOp :=
  cellsOps 35 36 296 ++ ((List.range 17).map fun w => .xor (cwId 296 w) (271 + w)) ++
    [.or 29 330] ++ ((List.range 16).map fun w => .or (347 + w) (331 + w)) ++ [.neZero 363, .and 364 35]

/-- The challenge checks: the query words (`cwId 366`), per rate word `w` the
selected difference `((o_w & bitsMask) ^ q_w) & sel_w` (`403 + 4 w`), the
grinding check (`469`), their or (`487`) and its mask under the drawn-from bit
(`489`). -/
def chalOps : List SOp :=
  cellsOps 38 39 366 ++
    ((List.range 17).flatMap fun w =>
      [.mux 40 (cwId 366 (w + 1)) (cwId 366 w), .and (271 + w) 30, .xor (401 + 4 * w) (400 + 4 * w),
        .and (402 + 4 * w) (106 + w)]) ++
    [.and 271 31, .and 468 37, .or 29 469] ++ ((List.range 17).map fun w => .or (470 + w) (403 + 4 * w)) ++
    [.neZero 487, .and 488 35]

/-- The trap and the next lane's index (`493`) and whether it runs (`495`). -/
def tailTxOps (L : Nat) : List SOp :=
  [.or 489 221, .or 490 365, .trap 491, .const 1#64, .add 0 492, .const (BitVec.ofNat 64 L), .ltu 493 494]

/-- The operations before the adjacent call. -/
def txPreOps (rid L bits powBits : Nat) (tbl : List (List (BitVec 64))) : List SOp :=
  txHeadOps rid bits powBits tbl ++ msgOps ++ constOps ++ inpOps ++ [.hashAl inpIds 25] ++ blockOps ++ chalOps ++
    tailTxOps L

/-- The carried inputs of the adjacent call: the new state. -/
def outIds : List Nat := (List.range 25).map (271 + ·)

/-- An operation list with the five positions that mention the region's
parameters blanked. -/
def txBlank (ops : List SOp) : List SOp :=
  ((((ops.set 1 (.const 0#64)).set 3 (.const 0#64)).set 4 (.const 0#64)).set 5 (.const 0#64)).set 327 (.const 0#64)

theorem eq_of_txBlank (a b : List SOp) (h : txBlank a = txBlank b) (h1 : a[1]? = b[1]?) (h3 : a[3]? = b[3]?)
    (h4 : a[4]? = b[4]?) (h5 : a[5]? = b[5]?) (h327 : a[327]? = b[327]?) : a = b := by
  apply List.ext_getElem?
  intro i
  have := congrArg (·[i]?) h
  simp only [txBlank, List.getElem?_set] at this
  by_cases e1 : i = 1
  · subst e1; exact h1
  by_cases e3 : i = 3
  · subst e3; exact h3
  by_cases e4 : i = 4
  · subst e4; exact h4
  by_cases e5 : i = 5
  · subst e5; exact h5
  by_cases e327 : i = 327
  · subst e327; exact h327
  simpa [Ne.symm e1, Ne.symm e3, Ne.symm e4, Ne.symm e5, Ne.symm e327] using this

/-- **The region's operations.** `txSrc`'s operation list, as its builder
produces it, is `txPreOps`, the adjacent call and the return mux. -/
theorem txSrc_ops (L bits powBits : Nat) (tbl : List (List (BitVec 64))) :
    (txSrc L bits powBits tbl).ops =
      txPreOps 1 L bits powBits tbl ++ [.call 495 28 493 1 outIds true, .mux 495 496 0] := by
  unfold txSrc
  rw [regionC_ops]
  apply eq_of_txBlank
  · apply of_decide_eq_true
    kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

theorem txSrc_ret (L bits powBits : Nat) (tbl : List (List (BitVec 64))) : (txSrc L bits powBits tbl).ret = 497 := by
  unfold txSrc
  rw [regionC_ret]
  kernel_rfl

theorem txSrc_ncarry (L bits powBits : Nat) (tbl : List (List (BitVec 64))) : (txSrc L bits powBits tbl).ncarry = 25 :=
  regionC_ncarry ..

theorem txSrc_regionId (L bits powBits : Nat) (tbl : List (List (BitVec 64))) :
    (txSrc L bits powBits tbl).regionId = 1 := regionC_regionId ..

theorem txPreOps_simple (rid L bits powBits : Nat) (tbl : List (List (BitVec 64))) :
    (txPreOps rid L bits powBits tbl).all simple = true := by
  kernel_rfl

theorem outsSum_txPreOps (rid L bits powBits : Nat) (tbl : List (List (BitVec 64))) :
    outsSum (txPreOps rid L bits powBits tbl) = 469 := by
  kernel_rfl

/-! ## Reading the equations of a lane -/

section Sat

variable (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (lg : List (Query × Reply))
  (w : Nat → BitVec 64)

theorem outsSum_cell (en a nw i : Nat) :
    outsSum [SOp.const (BitVec.ofNat 64 (i + 1)), .add a (nw + 2 + 4 * i), .consRead en (nw + 3 + 4 * i)] = 4 := rfl

/-- **Nine cells.** Under an enabled reader, word `m` of the cells read is word
`m` of the cells from the address. -/
theorem cells_sat (en a nw : Nat) (hen : en < nw) (ha : a < nw) (hbit : (w en).getLsbD 0 = true)
    (h : OpsSat heap sponge lg w nw (cellsOps en a nw)) :
    ∀ m < 18, w (cwId nw m) = cellWord heap (w a) m := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  unfold cellsOps at h
  rw [opsSat_append, opsSat_flatMap heap sponge lg w _ 4 (outsSum_cell en a nw)] at h
  obtain ⟨h0, hcells⟩ := h
  simp only [OpsSat, OpSat] at h0
  have hc0 := h0.1 hen ha hbit
  have hs : nw + outsSum [SOp.consRead en a] = nw + 2 := rfl
  intro m hm
  by_cases hm0 : m / 2 = 0
  · unfold cellWord cwId
    rw [hm0, BitVec.add_zero]
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left hp, hp]; exact hc0.1
    · rw [ite_eq_right (by omega), hp]; exact hc0.2
  · obtain ⟨i, hi⟩ : ∃ i, m / 2 = i + 1 := ⟨m / 2 - 1, by omega⟩
    have hi8 : i < 8 := by omega
    have hc := hcells i hi8
    rw [hs] at hc
    simp only [OpsSat, OpSat, TransparentReplay.outs_const, TransparentReplay.outs_add] at hc
    obtain ⟨hk, hadd, hrd, -⟩ := hc
    have hptr : w (nw + 3 + 4 * i) = w a + BitVec.ofNat 64 (i + 1) := by
      rw [wc (show nw + 3 + 4 * i = nw + 2 + 4 * i + 1 by omega), hadd (by omega) (by omega), hk]
    have hrd' := hrd (by omega) (by omega) hbit
    rw [wc (show nw + 2 + 4 * i + 1 + 1 = nw + 3 + 4 * i + 1 by omega), hptr] at hrd'
    unfold cellWord cwId
    rw [hi]
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left hp, hp, wc (show nw + 4 * (i + 1) + 0 = nw + 3 + 4 * i + 1 by omega)]; exact hrd'.1
    · rw [ite_eq_right (by omega), hp, wc (show nw + 4 * (i + 1) + 1 = nw + 2 + 4 * i + 1 + 1 + 1 by omega)]
      exact hrd'.2

/-- **An or-chain that ends at zero.** If `acc 0 = 0 | x 0`, `acc (k + 1) =
acc k | x (k + 1)` and the last accumulator is zero, every `x k` is zero. -/
theorem or_chain_zero (acc x : Nat → BitVec 64) (n : Nat) (h0 : acc 0 = 0#64 ||| x 0)
    (hs : ∀ k < n, acc (k + 1) = acc k ||| x (k + 1)) (hz : acc n = 0#64) : ∀ k ≤ n, x k = 0#64 := by
  have all : ∀ m ≤ n, acc m = 0#64 → ∀ k ≤ m, x k = 0#64 := by
    intro m
    induction m with
    | zero =>
      intro _ hm k hk
      rw [show k = 0 by omega]
      rw [h0, BitVec.zero_or] at hm
      exact hm
    | succ m ih =>
      intro hmn hm k hk
      rw [hs m (by omega)] at hm
      obtain ⟨ha, hb⟩ := BitVec.or_eq_zero_iff.mp hm
      rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
      · exact ih (by omega) ha k (by omega)
      · rw [show k = m + 1 by omega]; exact hb
  exact all n (Nat.le_refl n) hz


theorem maskOf_ne_bit (x : BitVec 64) (h : (maskOf (decide (x ≠ 0#64))).getLsbD 0 = false) : x = 0#64 := by
  rw [maskOf_bit, decide_eq_false_iff_not, Decidable.not_not] at h
  exact h

theorem map_eq_flatMap {α β : Type} (f : α → β) (l : List α) : l.map f = l.flatMap (fun a => [f a]) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl

theorem outsSum_mux (m t f : Nat) : outsSum [SOp.mux m t f] = 1 := rfl
theorem outsSum_or (a b : Nat) : outsSum [SOp.or a b] = 1 := rfl
theorem outsSum_xor (a b : Nat) : outsSum [SOp.xor a b] = 1 := rfl

/-- **The message words.** Each is the cell word the row's parity selects; under
an enabled read, the arena's word from the row's cell and parity on. -/
theorem msg_sat (h : OpsSat heap sponge lg w 123 msgOps) :
    (∀ k < 16, w (157 + k) = if (w 33).getLsbD 0 then w (cwId 123 (k + 1)) else w (cwId 123 k)) ∧
    ((w 34).getLsbD 0 = true →
      ∀ k < 16, w (157 + k) = cellWord heap (w 32) ((if (w 33).getLsbD 0 then 1 else 0) + k)) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hm : ∀ k, outsSum [SOp.mux 33 (cwId 123 (k + 1)) (cwId 123 k)] = 1 := fun _ => rfl
  have hc : outsSum (cellsOps 34 32 123) = 34 := by kernel_rfl
  unfold msgOps at h
  rw [opsSat_append, hc] at h
  have hmux : ∀ k < 16, OpsSat heap sponge lg w (123 + 34 + k) [SOp.mux 33 (cwId 123 (k + 1)) (cwId 123 k)] := by
    have h2 := h.2
    rw [show ((List.range 16).map fun k => SOp.mux 33 (cwId 123 (k + 1)) (cwId 123 k)) =
      (List.range 16).flatMap (fun k => [SOp.mux 33 (cwId 123 (k + 1)) (cwId 123 k)]) by
        exact map_eq_flatMap _ _] at h2
    intro k hk
    have := (opsSat_flatMap heap sponge lg w _ 1 hm 16 _).mp h2 k hk
    rwa [Nat.one_mul] at this
  have e : ∀ k < 16, w (157 + k) = if (w 33).getLsbD 0 then w (cwId 123 (k + 1)) else w (cwId 123 k) := by
    intro k hk
    have := hmux k hk
    simp only [OpsSat, OpSat] at this
    rw [wc (show 157 + k = 123 + 34 + k by omega)]
    exact this.1 (by omega) (by unfold cwId; omega) (by unfold cwId; omega)
  refine ⟨e, fun hen k hk => ?_⟩
  have hcell := cells_sat heap sponge lg w 34 32 123 (by omega) (by omega) hen h.1
  rw [e k hk]
  cases (w 33).getLsbD 0
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact hcell k (by omega)
  · simp only [ite_true]
    rw [Nat.add_comm 1 k]
    exact hcell (k + 1) (by omega)

/-- **The constant checks.** Each check word, and their or. -/
theorem const_sat (h29 : w 29 = 0#64) (h : OpsSat heap sponge lg w 173 constOps) :
    w 221 = maskOf (decide (w 220 ≠ 0#64)) ∧
    (w 220 = 0#64 → ∀ k < 16, w (157 + k) &&& w (74 + k) = w (90 + k)) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have h2 : ∀ k, outsSum [SOp.and (157 + k) (74 + k), SOp.xor (173 + 2 * k) (90 + k)] = 2 := fun _ => rfl
  have ho : ∀ k, outsSum [SOp.or (205 + k) (176 + 2 * k)] = 1 := fun _ => rfl
  unfold constOps at h
  rw [show ((List.range 15).map fun k => SOp.or (205 + k) (176 + 2 * k)) =
      (List.range 15).flatMap (fun k => [SOp.or (205 + k) (176 + 2 * k)]) by
        exact map_eq_flatMap _ _] at h
  simp only [opsSat_append, outsSum_append, opsSat_flatMap heap sponge lg w _ 2 h2,
    opsSat_flatMap heap sponge lg w _ 1 ho, outsSum_flatMap _ 2 h2, outsSum_flatMap _ 1 ho] at h
  obtain ⟨⟨⟨hv, h205⟩, hors⟩, hnz⟩ := h
  simp only [outsSum, outs_or, outs_and, Nat.reduceAdd, Nat.reduceMul, OpsSat, OpSat,
    Nat.reduceLT, true_implies] at h205 hnz hors hv
  have hv' : ∀ k < 16, w (174 + 2 * k) = (w (157 + k) &&& w (74 + k)) ^^^ w (90 + k) := by
    intro k hk
    obtain ⟨ha, hx, -⟩ := hv k hk
    rw [wc (show 174 + 2 * k = 173 + 2 * k + 1 by omega), hx (by omega) (by omega), ha (by omega) (by omega)]
  refine ⟨hnz.1, fun hz k hk => ?_⟩
  have hz' := or_chain_zero (fun j => w (205 + j)) (fun j => w (174 + 2 * j)) 15
    (by show w 205 = _; rw [h205.1, h29]) (fun j hj => by
      have := (hors j hj).1 (by omega) (by omega)
      show w (205 + (j + 1)) = w (205 + j) ||| w (174 + 2 * (j + 1))
      rw [wc (show 205 + (j + 1) = 206 + 1 * j by omega), this, wc (show 174 + 2 * (j + 1) = 176 + 2 * j by omega)])
    hz k (by omega)
  rw [hv' k hk] at hz'
  exact BitVec.xor_eq_zero_iff.mp hz'

/-- **The padded block.** -/
theorem inp_sat (h : OpsSat heap sponge lg w 222 inpOps) :
    (∀ k < 16, w (224 + 3 * k) = w (2 + k) ^^^ ((w (157 + k) &&& w (42 + k)) ^^^ w (58 + k))) ∧
      w 270 = w 18 ^^^ w 41 := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have h3 : ∀ k, outsSum [SOp.and (157 + k) (42 + k), SOp.xor (222 + 3 * k) (58 + k), SOp.xor (2 + k) (223 + 3 * k)] = 3 :=
    fun _ => rfl
  unfold inpOps at h
  rw [opsSat_append, opsSat_flatMap heap sponge lg w _ 3 h3, outsSum_flatMap _ 3 h3] at h
  obtain ⟨hw, h270⟩ := h
  simp only [OpsSat, OpSat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, true_implies] at h270
  refine ⟨fun k hk => ?_, h270.1⟩
  obtain ⟨ha, hx, hy, -⟩ := hw k hk
  simp only [outs_and, outs_xor] at hx hy
  rw [wc (show 224 + 3 * k = 222 + 3 * k + 1 + 1 by omega), hy (by omega) (by omega),
    wc (show 223 + 3 * k = 222 + 3 * k + 1 by omega), hx (by omega) (by omega), ha (by omega) (by omega)]

/-- **The rate words' check.** On a drawn-from row with the check clear, the
arena's 17 words from the row's output cell are the permutation's output. -/
theorem block_sat (h29 : w 29 = 0#64) (h : OpsSat heap sponge lg w 296 blockOps)
    (hsq : (w 35).getLsbD 0 = true) (hbad : (w 365).getLsbD 0 = false) :
    ∀ k < 17, cellWord heap (w 36) k = w (271 + k) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hc : outsSum (cellsOps 35 36 296) = 34 := by kernel_rfl
  have hx : ∀ k, outsSum [SOp.xor (cwId 296 k) (271 + k)] = 1 := fun _ => rfl
  have ho : ∀ k, outsSum [SOp.or (347 + k) (331 + k)] = 1 := fun _ => rfl
  unfold blockOps at h
  rw [map_eq_flatMap (fun k => SOp.xor (cwId 296 k) (271 + k)), map_eq_flatMap (fun k => SOp.or (347 + k) (331 + k))] at h
  simp only [opsSat_append, outsSum_append, hc, opsSat_flatMap heap sponge lg w _ 1 hx,
    opsSat_flatMap heap sponge lg w _ 1 ho, outsSum_flatMap _ 1 hx, outsSum_flatMap _ 1 ho] at h
  obtain ⟨⟨⟨⟨hcells, hxs⟩, h347⟩, hors⟩, htail⟩ := h
  simp only [outsSum, outs_or, Nat.reduceAdd, OpsSat, OpSat, outs_neZero, Nat.reduceLT,
    true_implies, Nat.one_mul] at hxs h347 hors htail
  obtain ⟨h364, h365, -⟩ := htail
  have hcw := cells_sat heap sponge lg w 35 36 296 (by omega) (by omega) hsq hcells
  have h363 : w 363 = 0#64 := by
    apply maskOf_ne_bit
    rw [h365, BitVec.getLsbD_and, hsq, Bool.and_true, h364] at hbad
    exact hbad
  have hz := or_chain_zero (fun j => w (347 + j)) (fun j => w (330 + j)) 16
    (by show w 347 = _; rw [h347.1, h29]) (fun j hj => by
      have := (hors j hj).1 (by omega) (by omega)
      show w (347 + (j + 1)) = w (347 + j) ||| w (330 + (j + 1))
      rw [wc (show 347 + (j + 1) = 348 + j by omega), this, wc (show 330 + (j + 1) = 331 + j by omega)])
    h363
  intro k hk
  have := hz k (by omega)
  have hxk := (hxs k hk).1 (by unfold cwId; omega) (by omega)
  rw [wc (show 330 + k = 330 + k by rfl), hxk] at this
  rw [← hcw k (by omega)]
  exact BitVec.xor_eq_zero_iff.mp this

/-- **The challenge checks.** On a drawn-from row with the check clear, the
grinding word is clear under its mask and every selected query word is the
rate word under the query mask. -/
theorem chal_sat (h29 : w 29 = 0#64) (h : OpsSat heap sponge lg w 366 chalOps)
    (hsq : (w 35).getLsbD 0 = true) (hbad : (w 489).getLsbD 0 = false) :
    (w 271 &&& w 31) &&& w 37 = 0#64 ∧
    (∀ k < 17, ((w (271 + k) &&& w 30) ^^^
      (if (w 40).getLsbD 0 then w (cwId 366 (k + 1)) else w (cwId 366 k))) &&& w (106 + k) = 0#64) ∧
    ((w 38).getLsbD 0 = true → ∀ m < 18, w (cwId 366 m) = cellWord heap (w 39) m) := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  have hc : outsSum (cellsOps 38 39 366) = 34 := by kernel_rfl
  have h4 : ∀ k, outsSum [SOp.mux 40 (cwId 366 (k + 1)) (cwId 366 k), SOp.and (271 + k) 30,
      SOp.xor (401 + 4 * k) (400 + 4 * k), SOp.and (402 + 4 * k) (106 + k)] = 4 := fun _ => rfl
  have ho : ∀ k, outsSum [SOp.or (470 + k) (403 + 4 * k)] = 1 := fun _ => rfl
  unfold chalOps at h
  rw [map_eq_flatMap (fun k => SOp.or (470 + k) (403 + 4 * k))] at h
  simp only [opsSat_append, outsSum_append, hc, opsSat_flatMap heap sponge lg w _ 4 h4,
    opsSat_flatMap heap sponge lg w _ 1 ho, outsSum_flatMap _ 4 h4, outsSum_flatMap _ 1 ho] at h
  obtain ⟨⟨⟨⟨hcells, hds⟩, h468⟩, hors⟩, htail⟩ := h
  simp only [outsSum, outs_or, Nat.reduceAdd, Nat.reduceMul, OpsSat, OpSat, outs_neZero, outs_and, Nat.reduceLT,
    true_implies, Nat.one_mul] at hds h468 hors htail
  obtain ⟨h488, h489, -⟩ := htail
  obtain ⟨e468, e469, e470, -⟩ := h468
  have h487 : w 487 = 0#64 := by
    apply maskOf_ne_bit
    rw [h489, BitVec.getLsbD_and, hsq, Bool.and_true, h488] at hbad
    exact hbad
  have hz := or_chain_zero (fun j => w (470 + j)) (fun j => if j = 0 then w 469 else w (403 + 4 * (j - 1))) 17
    (by show w 470 = _; rw [e470, h29]; rfl) (fun j hj => by
      have := (hors j hj).1 (by omega) (by omega)
      show w (470 + (j + 1)) = w (470 + j) ||| (if j + 1 = 0 then w 469 else w (403 + 4 * (j + 1 - 1)))
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [wc (show 470 + (j + 1) = 471 + j by omega), this])
    h487
  refine ⟨?_, fun k hk => ?_, fun hq m hm => cells_sat heap sponge lg w 38 39 366 (by omega) (by omega) hq hcells m hm⟩
  · have := hz 0 (by omega)
    simp only [ite_true] at this
    rw [e469, e468] at this
    exact this
  · have := hz (k + 1) (by omega)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
    obtain ⟨hm, ha, hxx, han, -⟩ := hds k hk
    simp only [outs_mux, outs_xor] at ha hxx han
    have e0 : w (366 + 34 + 4 * k) = if (w 40).getLsbD 0 then w (cwId 366 (k + 1)) else w (cwId 366 k) :=
      hm (by omega) (by unfold cwId; omega) (by unfold cwId; omega)
    have e1 : w (366 + 34 + 4 * k + 1) = w (271 + k) &&& w 30 := ha (by omega) (by omega)
    have e2 : w (366 + 34 + 4 * k + 1 + 1) = w (401 + 4 * k) ^^^ w (400 + 4 * k) := hxx (by omega) (by omega)
    have e3 : w (366 + 34 + 4 * k + 1 + 1 + 1) = w (402 + 4 * k) &&& w (106 + k) := han (by omega) (by omega)
    rw [wc (show 403 + 4 * k = 366 + 34 + 4 * k + 1 + 1 + 1 by omega), e3,
      wc (show 402 + 4 * k = 366 + 34 + 4 * k + 1 + 1 by omega), e2,
      wc (show 401 + 4 * k = 366 + 34 + 4 * k + 1 by omega), e1,
      wc (show 400 + 4 * k = 366 + 34 + 4 * k by omega), e0] at this
    exact this

/-- **The tail of a lane**: the trap's word, the next lane's index and whether it runs. -/
theorem tailTx_sat (L : Nat) (h : OpsSat heap sponge lg w 490 (tailTxOps L)) :
    (w 489).getLsbD 0 = false ∧ (w 221).getLsbD 0 = false ∧ (w 365).getLsbD 0 = false ∧
      w 493 = w 0 + 1#64 ∧ w 495 = maskOf (decide ((w 493).toNat < (BitVec.ofNat 64 L).toNat)) := by
  simp only [tailTxOps, OpsSat, OpSat, outs_or, outs_trap, outs_const, outs_add, Nat.reduceAdd,
    Nat.reduceLT, true_implies] at h
  obtain ⟨h490, h491, htrap, h492, h493, h494, h495, -⟩ := h
  rw [h491, BitVec.getLsbD_or, h490, BitVec.getLsbD_or, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at htrap
  exact ⟨htrap.1.1, htrap.1.2, htrap.2, by rw [h493, h492], by rw [h495, h494]⟩

theorem headTx_sat (rid bits powBits : Nat) (tbl : List (List (BitVec 64))) (u : Nat) (hu : u < 2 ^ 64)
    (hn : tbl.length < 2 ^ 64) (h0 : w 0 = BitVec.ofNat 64 u) (h : OpsSat heap sponge lg w 27 (txHeadOps rid bits powBits tbl)) :
    w 27 = 1#64 ∧ w 28 = BitVec.ofNat 64 rid ∧ w 29 = 0#64 ∧
      w 30 = BitVec.ofNat 64 (if bits = 0 then 0 else 2 ^ bits - 1) ∧
      w 31 = BitVec.ofNat 64 (if powBits = 0 then 0 else 2 ^ powBits - 1) ∧ u < tbl.length ∧
      ∀ i < 91, w (32 + i) = ((normTbl 91 tbl).getD u []).getD i 0#64 := by
  simp only [txHeadOps, templateWidth, OpsSat, OpSat, outs_const, Nat.reduceAdd, Nat.reduceLT, true_implies] at h
  obtain ⟨h27, h28, h29, h30, h31, htr, -⟩ := h
  obtain ⟨j, hj, hkey, hrow⟩ := htr (by rw [h27]; decide)
  have hjl : j < tbl.length := by simpa only [normTbl, List.length_map] using hj
  have hju : j = u := by
    have := congrArg BitVec.toNat (hkey.symm.trans h0)
    rwa [toNat_small j (by omega), toNat_small u hu] at this
  subst hju
  exact ⟨h27, h28, h29, h30, h31, hjl, hrow⟩

theorem outsSum_txSegs (rid bits powBits : Nat) (tbl : List (List (BitVec 64))) :
    outsSum (txHeadOps rid bits powBits tbl) = 96 ∧ outsSum msgOps = 50 ∧ outsSum constOps = 49 ∧
      outsSum inpOps = 49 ∧ outsSum [SOp.hashAl inpIds 25] = 25 ∧ outsSum blockOps = 70 ∧ outsSum chalOps = 124 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- The equations of `txPreOps`, by segment. -/
theorem txPre_split (rid L bits powBits : Nat) (tbl : List (List (BitVec 64)))
    (h : OpsSat heap sponge lg w 27 (txPreOps rid L bits powBits tbl)) :
    OpsSat heap sponge lg w 27 (txHeadOps rid bits powBits tbl) ∧ OpsSat heap sponge lg w 123 msgOps ∧
      OpsSat heap sponge lg w 173 constOps ∧ OpsSat heap sponge lg w 222 inpOps ∧
      OpsSat heap sponge lg w 271 [.hashAl inpIds 25] ∧ OpsSat heap sponge lg w 296 blockOps ∧
      OpsSat heap sponge lg w 366 chalOps ∧ OpsSat heap sponge lg w 490 (tailTxOps L) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := outsSum_txSegs rid bits powBits tbl
  unfold txPreOps at h
  simp only [opsSat_append, outsSum_append, o1, o2, o3, o4, o5, o6, o7, Nat.reduceAdd] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

end Sat

/-! ## A lane -/

/-- The 25 words a lane permutes, from the state `st`, the message words `msg`
and the template row `T`: word `i < 16` is `st_i ^ ((msg_i & dm_i) ^ pad_i)`,
word 16 is `st_16 ^ pad16`, the rest are the state's (template words `10 + i`,
`26 + i` and `9`). -/
def txBlock (st : List (BitVec 64)) (msg : Nat → BitVec 64) (T : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i =>
    if i < 16 then st.getD i 0#64 ^^^ ((msg i &&& T.getD (10 + i) 0#64) ^^^ T.getD (26 + i) 0#64)
    else if i = 16 then st.getD 16 0#64 ^^^ T.getD 9 0#64 else st.getD i 0#64

/-- The selected word `m` of the cells from template word `c`, from the parity
template word `p` on. -/
def rowWord (heap : BitVec 64 → BitVec 64 × BitVec 64) (T : List (BitVec 64)) (c p m : Nat) : BitVec 64 :=
  cellWord heap (T.getD c 0#64) ((if (T.getD p 0#64).getLsbD 0 then 1 else 0) + m)

/-- **One lane's meaning**, in the raw words of its template row `T`
(`SemVmTranscript.template` lists them): some message words, which are the
arena's words at the row's cell and parity when the row reads (word 2), meet
the row's constant checks (`msg_w & cm_w = cv_w`); `out` is a permutation step
of `txBlock st msg T`; and on a drawn-from row (word 3) the arena's 17 words
from the row's output cell (word 4) are `out`'s first 17 words, the grinding
check `(out_0 & powMask) & isPow = 0` holds, and when the row reads query words
(word 6) every rate word under `bitsMask` agrees with the query word at the
row's query cell and parity (words 7, 8) wherever the row selects it
(words `74 ..`). -/
def TxLane (sponge : List (BitVec 64) → Prop) (heap : BitVec 64 → BitVec 64 × BitVec 64) (bitsMask powMask : BitVec 64)
    (T st out : List (BitVec 64)) : Prop :=
  ∃ msg : Nat → BitVec 64,
    ((T.getD 2 0#64).getLsbD 0 = true → ∀ k < 16, msg k = rowWord heap T 0 1 k) ∧
    (∀ k < 16, msg k &&& T.getD (42 + k) 0#64 = T.getD (58 + k) 0#64) ∧
    PermStep sponge (txBlock st msg T) out ∧
    ((T.getD 3 0#64).getLsbD 0 = true →
      (∀ k < 17, cellWord heap (T.getD 4 0#64) k = out.getD k 0#64) ∧
      (out.getD 0 0#64 &&& powMask) &&& T.getD 5 0#64 = 0#64 ∧
      ((T.getD 6 0#64).getLsbD 0 = true → ∀ k < 17,
        ((out.getD k 0#64 &&& bitsMask) ^^^ rowWord heap T 7 8 k) &&& T.getD (74 + k) 0#64 = 0#64))

/-- **The lanes from a state**: each row's `out` is the next row's state. -/
def TxRows (sponge : List (BitVec 64) → Prop) (heap : BitVec 64 → BitVec 64 × BitVec 64) (bitsMask powMask : BitVec 64) :
    List (List (BitVec 64)) → List (BitVec 64) → Prop
  | [], _ => True
  | T :: rest, st => ∃ out : List (BitVec 64), out.length = 25 ∧ TxLane sponge heap bitsMask powMask T st out ∧
      TxRows sponge heap bitsMask powMask rest out

def inpId (i : Nat) : Nat := if i < 16 then 224 + 3 * i else if i = 16 then 270 else 2 + i

theorem inpIds_eq : inpIds = (List.range 25).map inpId := by decide

section Sat

variable (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (lg : List (Query × Reply))
  (w : Nat → BitVec 64)

/-- **The values of a lane.** From the equations of `txPreOps` on a valuation
holding the lane's index `u` and state `st`: the lane's meaning on its row of
the table, and the words the adjacent call and the return read. -/
theorem lane_values (rid L bits powBits : Nat) (tbl : List (List (BitVec 64))) (u : Nat) (st : List (BitVec 64))
    (hu : u + 1 < 2 ^ 64) (hn : tbl.length < 2 ^ 64) (hL : L < 2 ^ 64)
    (h0 : w 0 = BitVec.ofNat 64 u) (hst : ∀ i < 25, w (2 + i) = st.getD i 0#64)
    (h : OpsSat heap sponge lg w 27 (txPreOps rid L bits powBits tbl)) :
    u < tbl.length ∧
      TxLane sponge heap (BitVec.ofNat 64 (if bits = 0 then 0 else 2 ^ bits - 1))
        (BitVec.ofNat 64 (if powBits = 0 then 0 else 2 ^ powBits - 1)) ((normTbl 91 tbl).getD u [])
        st ((List.range 25).map fun i => w (271 + i)) ∧
      w 28 = BitVec.ofNat 64 rid ∧ w 493 = BitVec.ofNat 64 (u + 1) ∧ w 495 = maskOf (decide (u + 1 < L)) := by
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := txPre_split heap sponge lg w rid L bits powBits tbl h
  obtain ⟨h27, h28, h29, h30, h31, hul, hT⟩ := headTx_sat heap sponge lg w rid bits powBits tbl u (by omega) hn h0 S1
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  generalize hTdef : (normTbl 91 tbl).getD u [] = T at hT
  have hT' : ∀ i < 91, T.getD i 0#64 = w (32 + i) := fun i hi => (hT i hi).symm
  obtain ⟨hmux, hmsg⟩ := msg_sat heap sponge lg w S2
  obtain ⟨h221, hconst⟩ := const_sat heap sponge lg w h29 S3
  obtain ⟨hinp, h270⟩ := inp_sat heap sponge lg w S4
  obtain ⟨b489, b221, b365, h493, h495⟩ := tailTx_sat heap sponge lg w L S8
  have h220 : w 220 = 0#64 := maskOf_ne_bit _ (by rw [← h221]; exact b221)
  obtain ⟨rr, hsp, hout⟩ : ∃ r, sponge (inpIds.map w ++ r) ∧ ∀ i < 25, w (271 + i) = r.getD i 0#64 := by
    simp only [OpsSat, OpSat] at S5
    exact S5.1 (by simp only [inpIds, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]; omega)
  have hblock : inpIds.map w = txBlock st (fun k => w (157 + k)) T := by
    rw [inpIds_eq, List.map_map]
    unfold txBlock
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_def]
    unfold inpId
    by_cases hi16 : i < 16
    · rw [ite_eq_left hi16, ite_eq_left hi16, hinp i hi16, hst i (by omega), hT' (10 + i) (by omega),
        hT' (26 + i) (by omega), wc (show 32 + (10 + i) = 42 + i by omega), wc (show 32 + (26 + i) = 58 + i by omega)]
    · by_cases he : i = 16
      · subst he
        rw [ite_eq_right hi16, ite_eq_left rfl, ite_eq_right hi16, ite_eq_left rfl, h270, hst 16 (by decide),
          hT' 9 (by decide)]
      · rw [ite_eq_right hi16, ite_eq_right he, ite_eq_right hi16, ite_eq_right he, hst i (by omega)]
  refine ⟨hul, ⟨fun k => w (157 + k), fun hen k hk => ?_, fun k hk => ?_, ?_, fun hsq => ?_⟩, h28, ?_, ?_⟩
  · rw [hT' 2 (by decide)] at hen
    show w (157 + k) = _
    rw [hmsg hen k hk]
    unfold rowWord
    rw [hT' 0 (by decide), hT' 1 (by decide)]
  · show w (157 + k) &&& _ = _
    rw [hT' (42 + k) (by omega), hT' (58 + k) (by omega)]
    rw [wc (show 32 + (42 + k) = 74 + k by omega), wc (show 32 + (58 + k) = 90 + k by omega)]
    exact hconst h220 k hk
  · exact ⟨rr, hblock ▸ hsp, List.map_congr_left fun i hi => hout i (List.mem_range.mp hi)⟩
  · rw [hT' 3 (by decide)] at hsq
    have hb := block_sat heap sponge lg w h29 S6 hsq b365
    obtain ⟨hpow, hq, hqc⟩ := chal_sat heap sponge lg w h29 S7 hsq b489
    have hget : ∀ k < 25, ((List.range 25).map fun i => w (271 + i)).getD k 0#64 = w (271 + k) :=
      fun k hk => getD_map_range _ _ _ _ hk
    refine ⟨fun k hk => ?_, ?_, fun hq6 k hk => ?_⟩
    · rw [hT' 4 (by decide), hget k (by omega)]
      exact hb k hk
    · rw [hget 0 (by decide), hT' 5 (by decide), ← h31]
      exact hpow
    · rw [hT' 6 (by decide)] at hq6
      have := hq k hk
      rw [hget k (by omega), hT' (74 + k) (by omega), wc (show 32 + (74 + k) = 106 + k by omega), ← h30]
      unfold rowWord
      rw [hT' 7 (by decide), hT' 8 (by decide)]
      have hc := hqc hq6
      cases hb40 : (w 40).getLsbD 0
      · rw [hb40] at this
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at this ⊢
        rw [← hc k (by omega)]
        exact this
      · rw [hb40] at this
        simp only [ite_true] at this ⊢
        rw [Nat.add_comm 1 k, ← hc (k + 1) (by omega)]
        exact this
  · rw [h493, h0, ← BitVec.ofNat_add]
  · rw [h495, h493, h0, ← BitVec.ofNat_add, toNat_small (u + 1) hu, toNat_small L hL]

end Sat

/-! ## A lane of the chain -/

theorem txPreOps_all_simple (L bits powBits : Nat) (tbl : List (List (BitVec 64))) :
    (txPreOps 1 L bits powBits tbl).all simple = true := txPreOps_simple 1 L bits powBits tbl

/-- A region whose operations end in the lane's adjacent call and return mux:
its outcome from the state after the other operations. -/
theorem evalSrc_txCallMux (src : SemSrc) (pre : List SOp)
    (hops : src.ops = pre ++ [.call 495 28 493 1 outIds true, .mux 495 496 0]) (hret : src.ret = 497)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply) :
    let e1 := (pre.foldl estepX (einit src a0 a1 fuelIn cs rs, [])).1
    let e2 := callOp (e1.runs (e1.v 495)) (e1.v 28) (e1.v 493) (e1.v 1) (outIds.map e1.v) e1
    (evalSrc src a0 a1 fuelIn cs rs).status = e2.status ∧ (evalSrc src a0 a1 fuelIn cs rs).log = e2.log ∧
      (evalSrc src a0 a1 fuelIn cs rs).ret =
        (if e2.status = 0#64 then (e2.pushAll [if (e2.v 495).getLsbD 0 then e2.v 496 else e2.v 0]).v 497 else 0#64) := by
  unfold evalSrc
  rw [hops, hret, List.foldl_append]
  exact ⟨rfl, rfl, rfl⟩

theorem txRet_of_push (E0 : ESt) (x : BitVec 64) (hl : E0.vals.length = 496) (hb : (E0.v 495).getLsbD 0 = true) :
    ((E0.pushAll [x]).pushAll [if ((E0.pushAll [x]).v 495).getLsbD 0 then (E0.pushAll [x]).v 496
      else (E0.pushAll [x]).v 0]).v 497 = x := by
  have hl' : (E0.pushAll [x]).vals.length = 497 := by rw [pushAll_vals, List.length_append, hl]; rfl
  rw [← hl', v_pushAll_len, v_pushAll_old E0 [x] 495 (by rw [hl]; decide), hb, ite_eq_left rfl, ← hl, v_pushAll_len]
  rfl

/-- **One lane.** A record of the transcript region with status `0`, at lane
`u` with state `st`, has a row `u` of the table and meets `TxLane` on it with
some 25-word `out`; if a lane follows (`u + 1 < L`), its adjacent call is a
record of the region at lane `u + 1` with state `out`, status `0` and the
lane's return value; otherwise the lane returns `u`. -/
theorem lane_sound (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L bits powBits : Nat) (tbl : List (List (BitVec 64)))
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = 1#64 → src = txSrc L bits powBits tbl)
    (hn : tbl.length < 2 ^ 64) (hL : L < 2 ^ 64) (u : Nat) (hu : u + 1 < 2 ^ 64) (st : List (BitVec 64))
    (r : SRec) (rcalls : List SRec) (hruns : Runs b heap sponge r rcalls)
    (hreg : r.region = 1#64) (harg0 : r.arg0 = BitVec.ofNat 64 u) (hcarry : r.carry = st)
    (hstatus : r.status = 0#64) :
    u < tbl.length ∧ ∃ out : List (BitVec 64), out.length = 25 ∧
      TxLane sponge heap (BitVec.ofNat 64 (if bits = 0 then 0 else 2 ^ bits - 1))
        (BitVec.ofNat 64 (if powBits = 0 then 0 else 2 ^ powBits - 1)) ((normTbl 91 tbl).getD u []) st out ∧
      (u + 1 < L → ∃ r' ∈ rcalls, r'.region = 1#64 ∧ r'.arg0 = BitVec.ofNat 64 (u + 1) ∧ r'.carry = out ∧
          r'.status = 0#64 ∧ r'.ret = r.ret) ∧
      (¬ u + 1 < L → r.ret = BitVec.ofNat 64 u) := by
  obtain ⟨src, hmem, hid, hcl, rs, hret, -, hst0, hcalls, hlog⟩ := hruns
  have hsrc' := hsrc src hmem (hid.trans hreg)
  have hops : src.ops = txPreOps 1 L bits powBits tbl ++ [.call 495 28 493 1 outIds true, .mux 495 496 0] := by
    rw [hsrc', txSrc_ops]
  have hret497 : src.ret = 497 := by rw [hsrc', txSrc_ret]
  rw [hsrc', txSrc_ncarry] at hcl
  obtain ⟨eS, eL, eR⟩ := evalSrc_txCallMux src _ hops hret497 r.arg0 r.arg1 r.fuelIn r.carry rs
  rw [eS] at hst0
  rw [eL] at hcalls hlog
  rw [eR] at hret
  obtain ⟨-, Rlen, Rold, -, Rcond⟩ :=
    run_sat heap sponge (txPreOps 1 L bits powBits tbl) (txPreOps_all_simple _ _ _ _)
      (einit src r.arg0 r.arg1 r.fuelIn r.carry rs) []
  have hl0 : (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).vals.length = 27 := by
    show ([r.arg0, r.arg1] ++ r.carry).length = 27
    rw [List.length_append, hcl]; rfl
  have hv0 : ∀ i, (einit src r.arg0 r.arg1 r.fuelIn r.carry rs).v i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64 :=
    fun _ => rfl
  generalize (txPreOps 1 L bits powBits tbl).foldl estepX (einit src r.arg0 r.arg1 r.fuelIn r.carry rs, []) = p1
    at Rlen Rold Rcond hret hst0 hcalls hlog
  obtain ⟨e1, xs1⟩ := p1
  dsimp only at Rlen Rold Rcond hret hst0 hcalls hlog
  have hlen1 : e1.vals.length = 496 := by rw [Rlen, hl0, outsSum_txPreOps]
  have hv : ∀ i < 27, e1.v i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64 := fun i hi => by
    rw [Rold i (by rw [hl0]; exact hi), hv0]
  have hw0 : e1.v 0 = BitVec.ofNat 64 u := by rw [hv 0 (by decide), ← harg0]; rfl
  have hwst : ∀ i < 25, e1.v (2 + i) = st.getD i 0#64 := fun i hi => by
    rw [hv (2 + i) (by omega), ← hcarry]
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, show 2 + i = i + 1 + 1 by omega,
      List.getElem?_cons_succ]
  have vals_of := fun (hs : e1.status = 0#64) (hl : ∀ q ∈ e1.log, ReplyOk heap sponge q) =>
    lane_values heap sponge e1.log e1.v 1 L bits powBits tbl u st hu hn hL hw0 hwst
      (by have h := (Rcond hs hl).2.2; rw [hl0] at h; exact h)
  have hout'len : ((List.range 25).map fun i => e1.v (271 + i)).length = 25 := by
    rw [List.length_map, List.length_range]
  have hmore : e1.status = 0#64 → e1.v 495 = maskOf (decide (u + 1 < L)) →
      e1.runs (e1.v 495) = decide (u + 1 < L) := fun hs h495 => by
    rw [ESt.runs, hs, h495, maskOf_bit]
    simp only [decide_true, Bool.true_and]
  cases hen : e1.runs (e1.v 495)
  · rw [hen, callOp_false] at hst0 hcalls hlog hret
    rw [pushAll_status] at hst0 hret
    rw [pushAll_log] at hlog hcalls
    have hs : e1.status = 0#64 := hst0.trans hstatus
    obtain ⟨hul, hlane, -, -, h495⟩ := vals_of hs hlog
    have hb : ¬ u + 1 < L := by
      intro hlt
      rw [hmore hs h495, decide_eq_true hlt] at hen
      exact Bool.noConfusion hen
    have hbit : (e1.v 495).getLsbD 0 = false := by rw [h495, maskOf_bit, decide_eq_false hb]
    refine ⟨hul, _, hout'len, hlane, fun h => absurd h hb, fun _ => ?_⟩
    have hE : (e1.pushAll [0#64]).vals.length = 497 := by
      rw [pushAll_vals, List.length_append, hlen1]; rfl
    rw [← hret, ite_eq_left hs, ← hE, v_pushAll_len, v_pushAll_old e1 [0#64] 495 (by rw [hlen1]; decide),
      v_pushAll_old e1 [0#64] 0 (by rw [hlen1]; decide), hbit]
    exact hw0
  · rw [hen, callOp_true] at hst0 hcalls hlog hret
    rw [ESt.runs, Bool.and_eq_true, decide_eq_true_eq] at hen
    obtain ⟨hs, hbit⟩ := hen
    have hlog1 : ∀ q ∈ e1.log, ReplyOk heap sponge q := fun q hq => hlog q (List.mem_append_left _ hq)
    obtain ⟨hul, hlane, h28, h493, h495⟩ := vals_of hs hlog1
    have hlt : u + 1 < L := by
      rw [h495, maskOf_bit, decide_eq_true_eq] at hbit
      exact hbit
    refine ⟨hul, _, hout'len, hlane, fun _ => ?_, fun h => absurd hlt h⟩
    have hrc : (⟨e1.v 28, e1.v 493, e1.v 1, e1.fuel, e1.reply.getD 0 0#64, e1.reply.getD 1 0#64,
        e1.reply.getD 2 0#64, outIds.map e1.v⟩ : SRec) ∈ rcalls := by
      rw [← hcalls]
      exact List.mem_filterMap.mpr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
    have hst2 : e1.reply.getD 2 0#64 = 0#64 := hst0.trans hstatus
    refine ⟨_, hrc, h28, h493, ?_, hst2, ?_⟩
    · show outIds.map e1.v = _
      unfold outIds
      rw [List.map_map]
      rfl
    · rw [← hret]
      show e1.reply.getD 0 0#64 = if e1.reply.getD 2 0#64 = 0#64 then _ else _
      rw [ite_eq_left hst2]
      exact (txRet_of_push _ _ hlen1 hbit).symm

/-! ## The chain -/

/-- **What the opening's transcript chain establishes.** In a book whose
sources with region id `1` are all `txSrc L bits powBits tbl`, a record of the
region that derives in the book's semantics with status `0`, at lane `u` with
state `st`, where `u + m + 1 = L`, meets `TxRows` on the table rows
`u .. L - 1` from `st` (`bitsMask` and `powMask` the region's masks) and
returns `L - 1`.

Who discharges each hypothesis: `hsrc` is the book's (its region ids are
distinct); `hn` and `hL` bound the table and the lane count (`L` is the table's
length in `vpBook`); `hder`, `hreg`, `harg0`, `hcarry` and `hstatus` are the
transcript entry's call record (`txEntrySrc` calls lane `0` with the start
state). -/
theorem tx_chain_sound (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L bits powBits : Nat) (tbl : List (List (BitVec 64)))
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = 1#64 → src = txSrc L bits powBits tbl)
    (hn : tbl.length < 2 ^ 64) (hL : L < 2 ^ 64) :
    ∀ (m u : Nat) (st : List (BitVec 64)) (r : SRec), u + m + 1 = L →
      PanZk.Zkvm.ExecLookup.Derives (Runs b heap sponge) r → r.region = 1#64 → r.arg0 = BitVec.ofNat 64 u →
      r.carry = st → r.status = 0#64 →
      u + m < tbl.length ∧
      TxRows sponge heap (BitVec.ofNat 64 (if bits = 0 then 0 else 2 ^ bits - 1))
        (BitVec.ofNat 64 (if powBits = 0 then 0 else 2 ^ powBits - 1))
        (((normTbl 91 tbl).drop u).take (m + 1)) st ∧ r.ret = BitVec.ofNat 64 (L - 1) := by
  intro m
  induction m with
  | zero =>
    intro u st r hum hder hreg harg0 hcarry hstatus
    cases hder with
    | mk _ rc hruns _ =>
      obtain ⟨hul, out, hout, hlane, -, hlast⟩ := lane_sound b heap sponge L bits powBits tbl hsrc hn hL u
        (by omega) st r rc hruns hreg harg0 hcarry hstatus
      have hlen : u < (normTbl 91 tbl).length := by simpa only [normTbl, List.length_map] using hul
      refine ⟨by omega, ?_, by rw [hlast (by omega)]; congr 1; omega⟩
      rw [List.drop_eq_getElem_cons hlen]
      show TxRows _ _ _ _ [_] st
      refine ⟨out, hout, ?_, trivial⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hlane
  | succ m ih =>
    intro u st r hum hder hreg harg0 hcarry hstatus
    cases hder with
    | mk _ rc hruns hall =>
      obtain ⟨hul, out, hout, hlane, hnext, -⟩ := lane_sound b heap sponge L bits powBits tbl hsrc hn hL u
        (by omega) st r rc hruns hreg harg0 hcarry hstatus
      obtain ⟨r', hr', hreg', harg0', hcarry', hstatus', hret'⟩ := hnext (by omega)
      obtain ⟨hlt, hrows, hret⟩ := ih (u + 1) out r' (by omega) (hall r' hr') hreg' harg0' hcarry' hstatus'
      have hlen : u < (normTbl 91 tbl).length := by simpa only [normTbl, List.length_map] using hul
      refine ⟨by omega, ?_, by rw [← hret', hret]⟩
      rw [List.drop_eq_getElem_cons hlen, List.take_succ_cons]
      refine ⟨out, hout, ?_, hrows⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hlane

#assert_std_axioms txSrc_ops txSrc_ret cells_sat or_chain_zero msg_sat const_sat inp_sat block_sat chal_sat
  tailTx_sat headTx_sat txPre_split lane_values lane_sound tx_chain_sound

end PanZk.Zkvm.SemVmTranscript

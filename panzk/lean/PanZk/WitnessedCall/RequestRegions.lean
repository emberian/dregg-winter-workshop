import PanZk.WitnessedCall.TextRegions
import PanZk.WitnessedCall.RequestLayout
import PanZk.WitnessedCall.Example

/-! # `PanZk.WitnessedCall.RequestRegions` — the request of a witnessed call checked against its template

For a request layout `ps` (`RequestLayout.lean`: the template's literal bytes and the lengths of
its hidden runs, all public), the book `reqBook ps` checks a request stream in the arena:

* `lit_chain` (region 4): a chain of lanes anchored at row `0`, lane `u` reading row `u` of the
  public table `litRows ps` (a cell of the stream, its expected literal bytes and a byte mask) and
  that stream cell, and requiring the masked bytes equal (`RowOk`). `rows_cover_lits`: when every
  row holds, every literal byte of the layout is in the stream.
* `req_check` (region 0, the entry, on the stream's first cell): certifies the scanner's table
  (region 3) and the literal chain (region 4), and runs the scanner (regions 1, 2) over each hidden
  run: a body hole from state `0` back to `0` (an escaped UTF-8 string), a credential from `14`
  back to `14` (a header value).

`reqBook_sound`: on any heap, a run of `req_check` with status `0` has the stream equal, over the
whole layout, to the layout filled with some UTF-8 strings and header-safe credentials, each
string's escaped form of its layout length; with `requestPieces_fill`, that is `requestBytes` of the
template with the body rendered (`reqBook_requestBytes`). The layout must place each literal byte
once, below `256`, and use each hole and credential once (`LayoutOk`, decided per template). -/

namespace PanZk.WitnessedCall.Text

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall

set_option autoImplicit false

/-! ## 1. Literal rows -/

/-- The literal byte at position `p`, if any. -/
def litAt (lits : List (Nat × Nat)) (p : Nat) : Option Nat :=
  (lits.find? fun q => q.1 == p).map (·.2)

/-- Eight bytes, little-endian. -/
def packN (bs : Nat → Nat) : Nat :=
  bs 0 + 256 * (bs 1 + 256 * (bs 2 + 256 * (bs 3 + 256 * (bs 4 + 256 * (bs 5 + 256 * (bs 6 +
    256 * bs 7))))))

def packW (bs : Nat → Nat) : BitVec 64 := BitVec.ofNat 64 (packN bs)

/-- The row of cell `c`: `[c, expected words, mask words]`. -/
def litRow (lits : List (Nat × Nat)) (c : Nat) : List (BitVec 64) :=
  let e (j : Nat) := (litAt lits (16 * c + j)).getD 0
  let m (j : Nat) := if (litAt lits (16 * c + j)).isSome then 255 else 0
  [BitVec.ofNat 64 c, packW e, packW (fun j => e (8 + j)), packW m, packW (fun j => m (8 + j))]

/-- One row per stream cell holding a literal byte. -/
def litRows (ps : List RPiece) : List (List (BitVec 64)) :=
  let lits := litBytes 0 ps
  (lits.map (·.1 / 16)).eraseDups.map (litRow lits)

/-- A row holds of the stream at cell `base`. -/
def RowOk (mem : Heap) (base : BitVec 64) (row : List (BitVec 64)) : Prop :=
  let c := mem (base + row.getD 0 0#64)
  ((c.1 ^^^ row.getD 1 0#64) &&& row.getD 3 0#64) ||| ((c.2 ^^^ row.getD 2 0#64) &&& row.getD 4 0#64)
    = 0#64

/-- What the request book needs of a layout: literal positions distinct, literal bytes below
`256`, a short request, a row to start the chain, and each hole and credential used once. -/
def LayoutOk (ps : List RPiece) : Prop :=
  ((litBytes 0 ps).map (·.1)).Nodup ∧ (∀ q ∈ litBytes 0 ps, q.2 < 256) ∧ piecesLen ps < 2 ^ 60 ∧
    litRows ps ≠ [] ∧ (bodyIdx ps).Nodup ∧ (credIdx ps).Nodup ∧ (litRows ps).length < 2 ^ 60

instance (ps : List RPiece) : Decidable (LayoutOk ps) := by unfold LayoutOk; infer_instance

theorem byte_packN (bs : Nat → Nat) (h : ∀ k < 8, bs k < 256) (j : Nat) (hj : j < 8) :
    packN bs / 2 ^ (8 * j) % 256 = bs j := by
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
  have := h 4 (by omega); have := h 5 (by omega); have := h 6 (by omega); have := h 7 (by omega)
  unfold packN
  match j, hj with
  | 0, _ => simp; omega
  | 1, _ => simp; omega
  | 2, _ => simp; omega
  | 3, _ => simp; omega
  | 4, _ => simp; omega
  | 5, _ => simp; omega
  | 6, _ => simp; omega
  | 7, _ => simp; omega

theorem byteOf_packW (bs : Nat → Nat) (h : ∀ k < 8, bs k < 256) (j : Nat) (hj : j < 8) :
    byteOf (packW bs) j = bs j := by
  have hlt : packN bs < 2 ^ 64 := by
    have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
    have := h 4 (by omega); have := h 5 (by omega); have := h 6 (by omega); have := h 7 (by omega)
    unfold packN; omega
  unfold byteOf packW
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, byte_packN bs h j hj]

theorem byteOf_eq_and (x : BitVec 64) (j : Nat) :
    byteOf x j = ((x >>> (8 * j)) &&& 0xff#64).toNat := by
  rw [BitVec.toNat_and, show (0xff#64).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem ff_bits : ∀ i < 64, (0xff#64).getLsbD i = decide (i < 8) := by decide

/-- Where a mask has a whole byte set, a word whose difference from the expected word vanishes
under the mask has the expected byte. -/
theorem byteOf_of_masked (w e m : BitVec 64) (j : Nat)
    (hz : (w ^^^ e) &&& m = 0#64) (hm : byteOf m j = 255) : byteOf w j = byteOf e j := by
  rw [byteOf_eq_and, byteOf_eq_and]
  congr 1
  have hm' : (m >>> (8 * j)) &&& 0xff#64 = 0xff#64 := by
    apply BitVec.eq_of_toNat_eq; rw [← byteOf_eq_and, hm]; rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h8 : i < 8
  · have hmb : m.getLsbD (8 * j + i) = true := by
      have := congrArg (fun v => v.getLsbD i) hm'
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at this
      have h255 : (0xff#64).getLsbD i = true := by rw [ff_bits i hi]; simpa using h8
      rw [h255] at this; simpa using this
    have hzb := congrArg (fun v => v.getLsbD (8 * j + i)) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hmb, Bool.and_true, BitVec.getLsbD_zero] at hzb
    have : w.getLsbD (8 * j + i) = e.getLsbD (8 * j + i) := by
      revert hzb; cases w.getLsbD (8 * j + i) <;> cases e.getLsbD (8 * j + i) <;> simp
    rw [this]
  · have h0 : (0xff#64).getLsbD i = false := by rw [ff_bits i hi]; simpa using h8
    simp [h0]

theorem litAt_of_mem (p x : Nat) :
    ∀ lits : List (Nat × Nat), (lits.map (·.1)).Nodup → (p, x) ∈ lits → litAt lits p = some x
  | [], _, h => by simp at h
  | q :: qs, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [litAt]
    · have hne : q.1 ≠ p := by
        rintro rfl; exact hnd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
      have := litAt_of_mem p x qs hnd.2 h
      have hb : (q.1 == p) = false := by simp [hne]
      simp only [litAt, List.find?_cons, hb] at this ⊢
      exact this

theorem litAt_lt (lits : List (Nat × Nat)) (h : ∀ q ∈ lits, q.2 < 256) (p : Nat) :
    (litAt lits p).getD 0 < 256 := by
  unfold litAt
  cases hf : lits.find? (fun q => q.1 == p) with
  | none => simp
  | some q => simp only [Option.map_some, Option.getD_some]; exact h q (List.mem_of_find?_eq_some hf)

/-- **The rows cover the literal bytes.** -/
theorem rows_cover_lits (mem : Heap) (base : BitVec 64) (ps : List RPiece) (hok : LayoutOk ps)
    (hrows : ∀ row ∈ litRows ps, RowOk mem base row) :
    ∀ q ∈ litBytes 0 ps, streamByte mem base q.1 = q.2 := by
  intro ⟨p, x⟩ hq
  obtain ⟨hnd, hlt, _⟩ := hok
  have hat := litAt_of_mem p x _ hnd hq
  have hrow := hrows (litRow (litBytes 0 ps) (p / 16)) (by
    simp only [litRows, List.mem_map]
    exact ⟨p / 16, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(p, x), hq, rfl⟩), rfl⟩)
  simp only [RowOk, litRow, List.getD_cons_zero, List.getD_cons_succ] at hrow
  rw [or_eq_zero_iff_and] at hrow
  have hp : 16 * (p / 16) + p % 16 = p := by omega
  have he : ∀ j, (litAt (litBytes 0 ps) (16 * (p / 16) + j)).getD 0 < 256 :=
    fun j => litAt_lt _ hlt _
  unfold streamByte
  simp only
  by_cases hj : p % 16 < 8
  · rw [if_pos hj]
    have hm := byteOf_packW (fun j => if (litAt (litBytes 0 ps) (16 * (p / 16) + j)).isSome then 255 else 0)
      (fun k _ => by split <;> omega) (p % 16) hj
    have hpm : p % 8 = p % 16 := by omega
    rw [hpm, byteOf_of_masked _ _ _ _ hrow.1 (by rw [hm, hp, hat]; rfl),
      byteOf_packW _ (fun k _ => he k) _ hj, hp, hat]
    rfl
  · rw [if_neg hj]
    have hj8 : p % 16 - 8 < 8 := by omega
    have hm := byteOf_packW (fun j => if (litAt (litBytes 0 ps) (16 * (p / 16) + (8 + j))).isSome then 255 else 0)
      (fun k _ => by split <;> omega) (p % 16 - 8) hj8
    have hpm : p % 8 = p % 16 - 8 := by omega
    have hp' : 16 * (p / 16) + (8 + (p % 16 - 8)) = p := by omega
    rw [hpm, byteOf_of_masked _ _ _ _ hrow.2 (by rw [hm, hp', hat]; rfl),
      byteOf_packW _ (fun k _ => he (8 + k)) _ hj8, hp', hat]
    rfl

/-! ## 2. A public-table read of several words -/

private theorem agreeAt' {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) : es.v i = V i :=
  ((Agree.of_extends hext hAg) i hi).symm

theorem getD_range_map (n m k : Nat) (hk : k < m) :
    ((List.range m).map fun i => (⟨n + i⟩ : W .u64)).getD k ⟨0⟩ = ⟨n + k⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- An `m`-word read of a public table, in an enabled lane: some row `j` is named by the key and
the values are its words. -/
theorem bwp_treadW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {key : W .u64} {tbl : List (List (BitVec 64))} {pos : StaticAt} {m : Nat} (hkey : key.id < n) :
    SemBWP mem sponge CallOk V g true n es (treadW key tbl pos m) (fun out n' _ =>
      n ≤ n' ∧ (∀ k < m, (out.getD k ⟨0⟩).id < n') ∧
      ∃ j < tbl.length, V key.id = BitVec.ofNat 64 j ∧
        ∀ k < m, V (out.getD k ⟨0⟩).id = (tbl.getD j []).getD k 0#64) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, treadW] at hAg hSt hLog ⊢
  let op : SOp := .tread g.id key.id tbl pos m
  have hnf : op.noField = true := rfl
  change Agree V (estep es op) at hAg
  change (estep es op).status = 0#64 at hSt
  change ∀ qr ∈ (estep es op).log, EnvLogOk mem sponge CallOk qr at hLog
  have hext : es.Extends (estep es op) := (estep_vals_len_and_extends es op hnf).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hvg := agreeAt' hext hAg (hlen ▸ hg)
  have hvk := agreeAt' hext hAg (hlen ▸ hkey)
  have hruns : es.runs (es.v g.id) = true := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  have hes' : estep es op = (es.ask (.table (normTbl m tbl) (V key.id))).pushAll
      ((List.range m).map fun i => es.reply.getD i 0#64) := by
    simp only [op, estep, treadOp, hruns, ↓reduceIte, hvk]
  have hmem : (Query.table (normTbl m tbl) (V key.id), es.reply) ∈ (estep es op).log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  obtain ⟨j, hj, hkj, hrep⟩ := (hLog _ hmem).1
  have hj' : j < tbl.length := by simpa [normTbl_length] using hj
  have hval : ∀ k < m, V (n + k) = es.reply.getD k 0#64 := by
    intro k hk
    rw [hAg (n + k) (by rw [hes']; simp [ESt.pushAll, ESt.ask]; omega), hes']
    simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hsub : n + k - es.vals.length = k := by omega
    rw [hsub]
    simp [hk, List.getD_eq_getElem?_getD]
  show n ≤ n + m ∧ (∀ k < m, (((List.range m).map fun i => (⟨n + i⟩ : W .u64)).getD k ⟨0⟩).id < n + m) ∧
    ∃ j < tbl.length, V key.id = BitVec.ofNat 64 j ∧
      ∀ k < m, V (((List.range m).map fun i => (⟨n + i⟩ : W .u64)).getD k ⟨0⟩).id = (tbl.getD j []).getD k 0#64
  refine ⟨by omega, fun k hk => by rw [getD_range_map n m k hk]; show n + k < n + m; omega, j, hj', hkj,
    fun k hk => ?_⟩
  rw [getD_range_map n m k hk]
  show V (n + k) = _
  rw [hval k hk, hrep]
  simp [normTbl, normRow, List.getD_eq_getElem?_getD, hj', hk]⟩

/-! ## 3. The literal chain -/

/-- `lit_chain` (4): lane `u` on `(u, base)` checks row `u` of `rows` against the stream at
`base`, continuing in the next lane while `u + 1 < rows.length`. -/
def litChainProg (rows : List (List (BitVec 64))) : SemM (W .u64) := do
  let u ← arg0W
  let base ← arg1W
  let row ← treadW u rows (.shift 0) 5
  let a ← addW base (row.getD 0 ⟨0⟩)
  let (w0, w1) ← consReadW a.toConsPtr
  let x0 ← xorW w0 (row.getD 1 ⟨0⟩)
  let y0 ← andW x0 (row.getD 3 ⟨0⟩)
  let x1 ← xorW w1 (row.getD 2 ⟨0⟩)
  let y1 ← andW x1 (row.getD 4 ⟨0⟩)
  let o ← orW y0 y1
  let z ← constW 0#64
  requireEqW o z
  let u1 ← addKW u 1#64
  let cnt ← constW (BitVec.ofNat 64 rows.length)
  let more ← ltW u1 cnt
  let sid ← constW 4#64
  let _ ← withGuard more (callNextW sid u1 base [])
  pure u

def litChainSrc (rows : List (List (BitVec 64))) : SemSrc :=
  SemM.region 4 "lit_chain" 1 (litChainProg rows)

/-- `lit_chain`'s contract: from lane `u` on, every row holds of the stream at `base`. -/
def litChain (rows : List (List (BitVec 64))) : RegionContract
  | mem, u, base, [], _ =>
    u.toNat < rows.length → ∀ v, u.toNat ≤ v → v < rows.length → RowOk mem base (rows.getD v [])
  | _, _, _, _, _ => True

theorem litChain_satisfies (book : SemBook) (entry : RegionContract) (rows : List (List (BitVec 64)))
    (hrows : rows.length < 2 ^ 60) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge (textContracts book entry (litChain rows)) (litChainSrc rows) := by
  unfold litChainSrc
  refine regionSatisfiesContract_of_bwp0 book sponge _ 4 "lit_chain" 1 (litChainProg rows) ?_
  intro mem a0 a1 V es₁ h0 h1
  unfold litChainProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro u n1 es1 _ ⟨hn1e, _, _, _, huv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro bw n2 es2 _ ⟨hn2e, _, _, _, hbv⟩
  rw [h0] at huv
  rw [h1] at hbv
  refine (bwp_treadW (m := 5) (by omega)).step ?_
  intro row n3 es3 _ ⟨hn3, hrowid, j, hj, hkj, hrowv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (hrowid 0 (by decide)))).step ?_
  intro a n4 es4 _ ⟨hn4, ha, _, hav⟩
  refine (bwp_consReadW (p := a.toConsPtr) (by exact ha)).step ?_
  intro w n5 es5 _ ⟨hn5, hw0, hw1, hwT, _⟩
  have hr := fun k (hk : k < 5) => Nat.lt_of_lt_of_le (hrowid k hk) (by omega : n3 ≤ n5)
  refine (SemBWP.of_semWP (wp_xorW hw0 (hr 1 (by decide)))).step ?_
  intro x0 n6 es6 _ ⟨hn6, hx0, _, hx0v⟩
  refine (SemBWP.of_semWP (wp_andW hx0 (by have := hr 3 (by decide); omega))).step ?_
  intro y0 n7 es7 _ ⟨hn7, hy0, _, hy0v⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by have := hr 2 (by decide); omega))).step ?_
  intro x1 n8 es8 _ ⟨hn8, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_andW hx1 (by have := hr 4 (by decide); omega))).step ?_
  intro y1 n9 es9 _ ⟨hn9, hy1, _, hy1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) hy1)).step ?_
  intro o n10 es10 _ ⟨hn10, ho, _, hov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n11 es11 _ ⟨hn11, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) hz)).step ?_
  intro _ n12 es12 _ ⟨hn12, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro u1 n13 es13 _ ⟨hn13, hu1, _, hu1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cnt n14 es14 _ ⟨hn14, hcnt, _, hcntv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro more n15 es15 _ ⟨hn15, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n16 es16 _ ⟨hn16, hsid, _, hsidv⟩
  refine bwp_guardCallNext (by omega) (by omega) (by omega) (by omega)
    (by intro w' hw'; simp at hw') ?_
  intro ret n17 es17 _ _ hcT _
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  show litChain rows mem a0 a1 [] (V u.id)
  intro hu v hle hv
  have hjN : j = a0.toNat := by
    have := congrArg BitVec.toNat hkj
    rw [huv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  by_cases hveq : v = a0.toNat
  · subst hveq
    have hwv := hwT rfl
    change V w.1.id = (mem (V a.id)).1 ∧ V w.2.id = (mem (V a.id)).2 at hwv
    have hz' := hreq rfl
    rw [hov, hy0v, hy1v, hx0v, hx1v, hwv.1, hwv.2, hav, hzv, hbv] at hz'
    rw [hrowv 0 (by decide), hrowv 1 (by decide), hrowv 2 (by decide), hrowv 3 (by decide),
      hrowv 4 (by decide), hjN] at hz'
    exact hz'
  · have hlt : a0.toNat + 1 < rows.length := by omega
    have hu1N : (V u1.id).toNat = a0.toNat + 1 := by
      rw [hu1v, huv, BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmoreT : (V more.id).getLsbD 0 = true := by
      rw [hmorev, hcntv, maskOf_getLsbD_zero, hu1N, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa using hlt
    have hc := hcT hmoreT
    simp only [hsidv, show (4#64 : BitVec 64).toNat = 4 from rfl, textContracts, litChain,
      List.map_nil] at hc
    rw [hbv] at hc
    exact hc (by rw [hu1N]; omega) v (by rw [hu1N]; omega) hv

/-! ## 4. The request entry -/

/-- Each hidden run of the layout: position, length, and the state the scanner starts and must
end in (`0` for a body hole, `14` for a credential). -/
def holeList (ps : List RPiece) : List (Nat × Nat × Nat) :=
  (offsets 0 ps).filterMap fun q => match q.2 with
    | .body _ l => some (q.1, l, 0)
    | .cred _ l => some (q.1, l, 14)
    | .lit _ => none

/-- Scan each run with `str_scan_part` and require its end state. -/
def holeChecksW (base z : W .u64) : List (Nat × Nat × Nat) → SemM Unit
  | [] => pure ()
  | (o, l, s0) :: hs => do
    let p ← addKW base (BitVec.ofNat 64 (o / 16))
    let lw ← constW (BitVec.ofNat 64 l)
    let sw ← constW (BitVec.ofNat 64 s0)
    let low ← constW (BitVec.ofNat 64 (o % 16))
    let pid ← constW 1#64
    let r ← callW pid p lw [z, sw, low]
    requireEqW r sw
    holeChecksW base z hs

theorem bwp_holeChecksW {book : SemBook} {entry extra : RegionContract} {mem : Heap}
    {sponge : SpongeRel} {V : Nat → BitVec 64} {g : W .mask} {base z : W .u64}
    (hz0 : V z.id = 0#64) (htab : TableOk mem 0#64) :
    ∀ (hs : List (Nat × Nat × Nat)) (n : Nat) (es : ESt), base.id < n → z.id < n →
      (∀ h ∈ hs, h.1 + h.2.1 < 2 ^ 60 ∧ h.2.2 < 16) →
      SemBWP mem sponge (ContractCallOk (textContracts book entry extra) mem) V g true n es
        (holeChecksW base z hs) (fun _ n' _ =>
          n ≤ n' ∧ ∀ h ∈ hs, strScanRun h.2.2 (streamBytes mem (V base.id) h.1 h.2.1) = h.2.2)
  | [], n, es, _, _, _ => SemBWP.pure (fun _ _ _ => ⟨Nat.le_refl _, fun h hh => by simp at hh⟩)
  | (o, l, s0) :: hs, n, es, hb, hzn, hbound => by
    obtain ⟨hol, hs0⟩ := hbound (o, l, s0) (by simp)
    simp only at hol hs0
    simp only [holeChecksW]
    refine (SemBWP.of_semWP (wp_addKW hb)).step ?_
    intro p n1 es1 _ ⟨hn1, hp, _, hpv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro lw n2 es2 _ ⟨hn2, hlw, _, hlwv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro sw n3 es3 _ ⟨hn3, hsw, _, hswv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro low n4 es4 _ ⟨hn4, hlow, _, hlowv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro pid n5 es5 _ ⟨hn5, hpid, _, hpidv⟩
    refine (bwp_callW (by omega) (by omega) (by omega) (by
      intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> omega)).step ?_
    intro r n6 es6 _ ⟨hn6, hr, hrT, _⟩
    refine (SemBWP.of_semWP (wp_requireEqW hr (by omega))).step ?_
    intro _ n7 es7 _ ⟨hn7, _, hreq⟩
    refine (bwp_holeChecksW hz0 htab hs n7 es7 (by omega) (by omega)
      (fun h hh => hbound h (by simp [hh]))).weaken ?_
    intro _ n' _ _ ⟨hn', hrest⟩
    refine ⟨by omega, ?_⟩
    have hc := hrT rfl rfl
    simp only [hpidv, show (1#64 : BitVec 64).toNat = 1 from rfl, textContracts, List.map_cons,
      List.map_nil, hz0] at hc
    have hsN : (V sw.id).toNat = s0 := by rw [hswv, BitVec.toNat_ofNat]; omega
    have hloN : (V low.id).toNat = o % 16 := by rw [hlowv, BitVec.toNat_ofNat]; omega
    have hlN : (V lw.id).toNat = l := by rw [hlwv, BitVec.toNat_ofNat]; omega
    have hrv := hc htab (by rw [hsN]; omega) (by rw [hloN]; omega) (by rw [hlN]; omega)
    rw [hsN, hloN, hlN, hpv, ← streamBytes_cell] at hrv
    have heq := hreq rfl
    rw [hrv, hswv] at heq
    have hrun : strScanRun s0 (streamBytes mem (V base.id) o l) = s0 := by
      have := congrArg BitVec.toNat heq
      rw [toNat_strScan s0 hs0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    intro h hh
    simp only [List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact hrun
    · exact hrest h hh

/-- `req_check` (0, entry) on the request stream's first cell. -/
def reqEntryProg (ps : List RPiece) : SemM (W .u64) := do
  let base ← arg0W
  let _a1 ← arg1W
  let z ← constW 0#64
  let _ ← callRow0W 3 z z [z]
  let _ ← callRow0W 4 z base []
  holeChecksW base z (holeList ps)
  pure z

def reqEntrySrc (ps : List RPiece) : SemSrc := SemM.region 0 "req_check" 1 (reqEntryProg ps)

/-- What `req_check` establishes: the stream is the layout filled with UTF-8 strings and
header-safe credentials. -/
def reqEntry (ps : List RPiece) : RegionContract
  | mem, base, _, [], _ =>
    ∃ σ cred : Nat → Bytes, streamBytes mem base 0 (piecesLen ps) = fillAll σ cred ps ∧
      (∀ i, Utf8 (σ i)) ∧ (∀ i, HeaderSafe (cred i)) ∧
      (∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → (esc (σ i)).length = l)
  | _, _, _, _, _ => True

theorem offsets_bound : ∀ (ps : List RPiece) (o : Nat) (q : Nat × RPiece), q ∈ offsets o ps →
    o ≤ q.1 ∧ q.1 + q.2.len ≤ o + piecesLen ps
  | [], _, _, h => by simp [offsets] at h
  | p :: ps, o, q, h => by
    simp only [offsets, List.mem_cons] at h
    simp only [piecesLen, List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · simp
    · have := offsets_bound ps (o + p.len) q h
      simp only [piecesLen] at this
      omega

theorem reqEntry_satisfies (book : SemBook) (ps : List RPiece) (hok : LayoutOk ps)
    (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge (textContracts book (reqEntry ps) (litChain (litRows ps)))
      (reqEntrySrc ps) := by
  unfold reqEntrySrc
  refine regionSatisfiesContract_of_bwp0 book sponge _ 0 "req_check" 1 (reqEntryProg ps) ?_
  intro mem a0 a1 V es₁ h0 h1
  unfold reqEntryProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro bw n1 es1 _ ⟨hn1e, _, _, _, hbv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro _ n2 es2 _ ⟨hn2e, _, _, _, _⟩
  rw [h0] at hbv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n3 es3 _ ⟨hn3, hz, _, hzv⟩
  refine (bwp_callRow0W (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).step ?_
  intro _ n4 es4 _ ⟨hn4, _, htT, _⟩
  refine (bwp_callRow0W (by omega) (by omega) (by intro w hw; simp at hw)).step ?_
  intro _ n5 es5 _ ⟨hn5, _, hlT, _⟩
  have htabC := htT rfl rfl
  simp only [show (BitVec.ofNat 64 3).toNat = 3 from rfl, textContracts, List.map_cons, List.map_nil,
    hzv] at htabC
  have htab : TableOk mem 0#64 := by
    intro v hv
    exact htabC (by decide) v (Nat.zero_le _) hv
  have hlitC := hlT rfl rfl
  simp only [show (BitVec.ofNat 64 4).toNat = 4 from rfl, textContracts, litChain, List.map_nil,
    hzv] at hlitC
  have hrows : ∀ row ∈ litRows ps, RowOk mem a0 row := by
    intro row hrow
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hrow
    have := hlitC (by have := hok.2.2.2.1; cases h : litRows ps <;> simp_all) v (Nat.zero_le _) hv
    rw [hbv] at this
    simpa [List.getD_eq_getElem?_getD, hv] using this
  have hlits := rows_cover_lits mem a0 ps hok hrows
  refine (bwp_holeChecksW hzv htab (holeList ps) n5 es5 (by omega) (by omega) ?_).step ?_
  · intro h hh
    simp only [holeList, List.mem_filterMap] at hh
    obtain ⟨q, hq, hqh⟩ := hh
    have hb := offsets_bound ps 0 q hq
    have := hok.2.2.1
    obtain ⟨o, p⟩ := q
    cases p <;> simp at hqh <;> subst hqh <;> simp [RPiece.len] at hb ⊢ <;> omega
  intro _ n6 es6 _ ⟨hn6, hholes⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  show reqEntry ps mem a0 a1 [] (V z.id)
  rw [hbv] at hholes
  obtain ⟨hfill, hutf, hcred, hlen⟩ := layout_of_checks (streamByte mem a0) ps ⟨hok.2.2.2.2.1, hok.2.2.2.2.2.1⟩
    hlits
    (fun o i l h => by
      have := hholes (o, l, 0) (by simp only [holeList, List.mem_filterMap]; exact ⟨_, h, rfl⟩)
      exact (strScan_iff _ (streamBytes_byteRange _ _ _ _)).mp this)
    (fun o i l h => by
      have := hholes (o, l, 14) (by simp only [holeList, List.mem_filterMap]; exact ⟨_, h, rfl⟩)
      exact (strScan_header_iff _).mp this)
  exact ⟨_, _, hfill, hutf, hcred, hlen⟩

/-! ## 5. The book and its soundness -/

def reqBook (ps : List RPiece) : SemBook :=
  { name := "witnessed_call_request", hashKind := .keccak256, rootMode := .retWord,
    srcs := [reqEntrySrc ps, scanPartSrc, scanFullSrc, tableSrc, litChainSrc (litRows ps)] }

set_option maxRecDepth 8000 in
/-- **Soundness of the request check.** For a layout `ps` that `LayoutOk` accepts and whose book
passes `checkBookAnchors` (both decided on the public layout), on any heap, every run of
`req_check` on `(base, _)` with status `0` has the stream at cell `base`, over the layout's length,
equal to the layout filled with UTF-8 strings `σ i` (each escaped form of its layout length) and
header-safe credentials `cred i`. -/
theorem reqBook_sound (ps : List RPiece) (hok : LayoutOk ps)
    (hanch : checkBookAnchors (reqBook ps) 0 = true)
    (mem : Heap) (sponge : SpongeRel) (rec : SRec)
    (hsem : BookSem (reqBook ps) mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hst : rec.status = 0#64) :
    ∃ σ cred : Nat → Bytes, streamBytes mem rec.arg0 0 (piecesLen ps) = fillAll σ cred ps ∧
      (∀ i, Utf8 (σ i)) ∧ (∀ i, HeaderSafe (cred i)) ∧
      (∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → (esc (σ i)).length = l) := by
  have h := prove_sembook_sound (reqBook ps) 0 hanch sponge
    (textContracts (reqBook ps) (reqEntry ps) (litChain (litRows ps)))
    (by
      intro src hsrc
      change src ∈ [reqEntrySrc ps, scanPartSrc, scanFullSrc, tableSrc, litChainSrc (litRows ps)] at hsrc
      rcases List.mem_cons.mp hsrc with h | h
      · rw [h]; exact reqEntry_satisfies _ ps hok sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact part_satisfies _ _ _ sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact full_satisfies _ _ _ sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact table_satisfies _ _ _ sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact litChain_satisfies _ _ _ hok.2.2.2.2.2.2 sponge
      · exact absurd h List.not_mem_nil)
    mem rec hsem hentry hst
  rw [hcarry] at h
  exact h

theorem mem_offsets (p : RPiece) : ∀ (ps : List RPiece) (o : Nat), p ∈ ps → ∃ o', (o', p) ∈ offsets o ps
  | [], _, h => by simp at h
  | q :: ps, o, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨o, by simp [offsets]⟩
    · obtain ⟨o', h'⟩ := mem_offsets p ps (o + q.len) h
      exact ⟨o', by simp [offsets, h']⟩

theorem body_mem_bodyPieces (lens : Nat → Nat) :
    ∀ (skel : List Piece) (i : Nat), i ∈ skelHoles skel → RPiece.body i (lens i) ∈ bodyPieces lens skel
  | [], _, h => by simp [skelHoles] at h
  | .lit _ :: ps, i, h => List.mem_cons_of_mem _ (body_mem_bodyPieces lens ps i h)
  | .hole j :: ps, i, h => by
    simp only [skelHoles, List.mem_cons] at h
    rcases h with rfl | h
    · simp [bodyPieces]
    · exact List.mem_cons_of_mem _ (body_mem_bodyPieces lens ps i h)

/-- **The request a run of `req_check` attests.** For the layout of a call template (request
line, `Host`, the template's headers with credential values of the given lengths, the body
skeleton with holes of the given lengths), a run with status `0` has the request stream equal to
`requestBytes` of the template with some UTF-8 strings in the body's holes and some header-safe
credentials. -/
theorem reqBook_requestBytes (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (bodyLens credLens : Nat → Nat)
    (hok : LayoutOk (requestPieces method target host headers skel bodyLens credLens))
    (hanch : checkBookAnchors (reqBook (requestPieces method target host headers skel bodyLens credLens)) 0 = true)
    (mem : Heap) (sponge : SpongeRel) (rec : SRec)
    (hsem : BookSem (reqBook (requestPieces method target host headers skel bodyLens credLens)) mem sponge rec)
    (hentry : rec.region = 0#64) (hcarry : rec.carry = []) (hst : rec.status = 0#64) :
    ∃ σ cred : Nat → Bytes,
      streamBytes mem rec.arg0 0 (piecesLen (requestPieces method target host headers skel bodyLens credLens)) =
        requestBytes method target host headers cred (render σ skel) ∧
      (∀ i, Utf8 (σ i)) ∧ (∀ i, HeaderSafe (cred i)) := by
  obtain ⟨σ, cred, hfill, hu, hc, hlen⟩ := reqBook_sound _ hok hanch mem sponge rec hsem hentry hcarry hst
  refine ⟨σ, cred, ?_, hu, hc⟩
  rw [hfill, requestPieces_fill]
  intro i hi
  obtain ⟨o, ho⟩ := mem_offsets (RPiece.body i (bodyLens i))
    (requestPieces method target host headers skel bodyLens credLens) 0 (by
      simp only [requestPieces, List.mem_append]
      exact Or.inr (body_mem_bodyPieces bodyLens skel i hi))
  exact hlen o i _ ho

/-! ## 6. The example request (`Example.lean`'s messages body) -/

namespace ReqExample

open PanZk.WitnessedCall.Example in
/-- A streaming messages call: the credential header, two public headers, and the example body
(hole `0` the system prompt, hole `1` the user's message). -/
def headers : List (Bytes × HeaderValue) :=
  [(ascii "x-api-key", .credential 0), (ascii "anthropic-version", .shown (ascii "2023-06-01")),
   (ascii "content-type", .shown (ascii "application/json"))]

/-- A placeholder credential of a fixed length (not a key). -/
def cred : Nat → Bytes
  | 0 => ascii "test-credential-0123456789-abcdefghijklmnopqrstuvwxyz-ABCDEFGHIJKLMNOPQRSTUVWXYZ-0123456789"
  | _ => []

def bodyLens (i : Nat) : Nat := (esc (Example.σ i)).length
def credLens (i : Nat) : Nat := (cred i).length

def pieces : List RPiece :=
  requestPieces (ascii "POST") (ascii "/v1/messages") (ascii "api.anthropic.com") headers
    Example.chatTemplate.skel bodyLens credLens

/-- The request bytes the example layout is for. -/
def request : Bytes :=
  requestBytes (ascii "POST") (ascii "/v1/messages") (ascii "api.anthropic.com") headers cred
    (render Example.σ Example.chatTemplate.skel)

theorem pieces_ok : LayoutOk pieces := by decide +kernel

set_option maxRecDepth 100000 in
theorem book_anchors : checkBookAnchors (reqBook pieces) 0 = true := by decide +kernel

#guard fillAll Example.σ cred pieces == request
#guard piecesLen pieces == request.length

end ReqExample

/-- Write the example request book and its request bytes into `outDir`. -/
def emitRequestExample (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let book := reqBook ReqExample.pieces
  let bytes := encodeSemBook book
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_request_example.sembook" bytes
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_request_example.bin"
    (ByteArray.mk (ReqExample.request.map (·.toUInt8)).toArray)
  IO.println s!"SEMBOOK {outDir}/witnessed_call_request_example.sembook (regions={book.regions.length}, bytes={bytes.size}, request={ReqExample.request.length} B, literal rows={(litRows ReqExample.pieces).length})"
  for r in book.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.Text

#assert_std_axioms PanZk.WitnessedCall.Text.reqBook_sound PanZk.WitnessedCall.Text.reqBook_requestBytes
  PanZk.WitnessedCall.Text.rows_cover_lits PanZk.WitnessedCall.Text.ReqExample.pieces_ok
  PanZk.WitnessedCall.Text.ReqExample.book_anchors

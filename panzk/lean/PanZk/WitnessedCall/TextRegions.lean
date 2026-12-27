import PanZk.Zkvm.SemBookWP
import PanZk.Zkvm.SemBookFactsCache
import PanZk.WitnessedCall.TextScan
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.TextRegions` — the string-body check of a witnessed call as `sem_vm` regions

The request and response plaintexts sit in the arena as *streams*: a byte stream of length `n`
at cell `base` is the cells `base, base + 1, ..` with cell `base + c` holding bytes `16c .. 16c + 7`
in its first word and `16c + 8 .. 16c + 15` in its second, each word little-endian
(`streamByte`, `streamBytes`). The records layer binds these cells to the decrypted records; the
text regions read them.

The string-body automaton (`TextScan.lean`) runs one byte per arena read: its `16 × 256`
transition table lies at cells `tb .. tb + 4096` (`TableOk`), and the next state is the first
word of cell `tb + 256 s + b`. The table copy is certified in the proof by `str_table`, a chain of
4096 lanes anchored at row `0`, lane `u` comparing cell `tb + u` with row `u` of the public table
`textTable` (the scanner's step in the first word, a second automaton of the book in the second).

Regions of `strCheckBook`:

* `str_check` (0, the entry): on `(pos, len)`, certifies the table at cell `0`, scans the run of
  `len` bytes at byte `pos` of the stream at cell `4096`, and requires the final state `0`.
* `str_scan_part` (1): a lane over one cell from byte `lo` for at most the run's remaining bytes;
  each byte's step is kept only when it is in the run (a mask of two comparisons).
* `str_scan_full` (2): a lane over one whole cell, sixteen steps without masks, continuing in the
  next lane of its region (an adjacent call) while sixteen or more bytes remain.
* `str_table` (3): the table certification chain.

`strCheckBook_sound`: every run of the entry that ends with status `0`, on any heap, has its
run of bytes equal to `esc v` for a UTF-8 string `v`. Conversely (`strScan_iff`) the automaton
the lanes compute reaches state `0` on every such run. Nothing about the run is in the statement
but `pos` and `len`. -/

namespace PanZk.WitnessedCall.Text

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall

set_option autoImplicit false

/-! ## 1. Streams in the arena -/

/-- Byte `k` (`k < 8`) of a little-endian word. -/
def byteOf (w : BitVec 64) (k : Nat) : Nat := (w.toNat / 2 ^ (8 * k)) % 256

/-- Byte `i` of the stream at cell `base`. -/
def streamByte (mem : Heap) (base : BitVec 64) (i : Nat) : Nat :=
  let c := mem (base + BitVec.ofNat 64 (i / 16))
  byteOf (if i % 16 < 8 then c.1 else c.2) (i % 8)

/-- Bytes `off .. off + len` of the stream at cell `base`. -/
def streamBytes (mem : Heap) (base : BitVec 64) (off len : Nat) : Bytes :=
  (List.range len).map fun t => streamByte mem base (off + t)

theorem byteOf_lt (w : BitVec 64) (k : Nat) : byteOf w k < 256 := Nat.mod_lt _ (by decide)

/-- Bytes `0 .. 32` as four little-endian words (a 32-byte commitment in a hash record). -/
def leWords4 (b : Bytes) : List (BitVec 64) :=
  (List.range 4).map fun k => BitVec.ofNat 64 (((b.drop (8 * k)).take 8).foldr (fun x acc => x + 256 * acc) 0)

theorem streamBytes_byteRange (mem : Heap) (base : BitVec 64) (off len : Nat) :
    ByteRange (streamBytes mem base off len) := by
  intro x hx
  simp only [streamBytes, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact byteOf_lt _ _

theorem streamBytes_add (mem : Heap) (base : BitVec 64) (off m k : Nat) :
    streamBytes mem base off (m + k) = streamBytes mem base off m ++ streamBytes mem base (off + m) k := by
  simp only [streamBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Nat.add_assoc]

theorem streamByte_shift (mem : Heap) (base : BitVec 64) (c i : Nat) :
    streamByte mem base (16 * c + i) = streamByte mem (base + BitVec.ofNat 64 c) i := by
  unfold streamByte
  have h1 : (16 * c + i) / 16 = c + i / 16 := by omega
  have h2 : (16 * c + i) % 16 = i % 16 := by omega
  have h3 : (16 * c + i) % 8 = i % 8 := by omega
  rw [h1, h2, h3, BitVec.ofNat_add, BitVec.add_assoc]

/-- A stream read from byte `off` is the stream of the cell holding that byte, from its offset. -/
theorem streamBytes_cell (mem : Heap) (base : BitVec 64) (off len : Nat) :
    streamBytes mem base off len =
      streamBytes mem (base + BitVec.ofNat 64 (off / 16)) (off % 16) len := by
  unfold streamBytes
  apply List.map_congr_left
  intro t _
  rw [← streamByte_shift]
  congr 1
  omega

theorem streamBytes_next (mem : Heap) (p : BitVec 64) (k : Nat) :
    streamBytes mem p 16 k = streamBytes mem (p + 1#64) 0 k := by
  unfold streamBytes
  apply List.map_congr_left
  intro t _
  have := streamByte_shift mem p 1 t
  simpa [Nat.add_comm] using this

/-- The bytes of the cell `p` at positions `js` (each below `16`). -/
theorem cellBytes (mem : Heap) (p : BitVec 64) (j : Nat) (hj : j < 16) :
    streamByte mem p j = byteOf (if j < 8 then (mem p).1 else (mem p).2) (j % 8) := by
  unfold streamByte
  have h1 : j / 16 = 0 := by omega
  have h2 : j % 16 = j := by omega
  rw [h1, h2]
  simp

/-! ## 2. The transition table in the arena -/

/-- Cells `tb .. tb + 4096` hold the transitions of a sixteen-state byte automaton `step` in their
first words: cell `tb + 256 s + b` holds `step s b`. -/
def TableFor (step : Nat → Nat → Nat) (mem : Heap) (tb : BitVec 64) : Prop :=
  ∀ v < 4096, (mem (tb + BitVec.ofNat 64 v)).1 = BitVec.ofNat 64 (step (v / 256) (v % 256))

/-- The string-body automaton's table. -/
abbrev TableOk (mem : Heap) (tb : BitVec 64) : Prop := TableFor strScanStep mem tb

/-- Executable check that cells `tb .. tb + 4096` hold the transition table of `step`. -/
def checkTableFor (step : Nat → Nat → Nat) (mem : Heap) (tb : BitVec 64) : Bool :=
  (List.range 4096).all fun v =>
    decide ((mem (tb + BitVec.ofNat 64 v)).1 = BitVec.ofNat 64 (step (v / 256) (v % 256)))

theorem checkTableFor_ok {step : Nat → Nat → Nat} {mem : Heap} {tb : BitVec 64}
    (h : checkTableFor step mem tb = true) : TableFor step mem tb := by
  intro v hv
  simp only [checkTableFor, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h v hv

theorem checkTableOk_ok {mem : Heap} {tb : BitVec 64}
    (h : checkTableFor strScanStep mem tb = true) : TableOk mem tb :=
  checkTableFor_ok h

/-- A byte automaton over a run of bytes (`strScanRun` is `scanRun strScanStep`). -/
def scanRun (step : Nat → Nat → Nat) (s : Nat) (b : Bytes) : Nat := b.foldl step s

@[simp] theorem scanRun_nil (step : Nat → Nat → Nat) (s : Nat) : scanRun step s [] = s := rfl
@[simp] theorem scanRun_cons (step : Nat → Nat → Nat) (s x : Nat) (b : Bytes) :
    scanRun step s (x :: b) = scanRun step (step s x) b := rfl
theorem scanRun_append (step : Nat → Nat → Nat) (s : Nat) (a b : Bytes) :
    scanRun step s (a ++ b) = scanRun step (scanRun step s a) b := by
  simp [scanRun, List.foldl_append]
theorem strScanRun_eq (s : Nat) (b : Bytes) : strScanRun s b = scanRun strScanStep s b := rfl

theorem scanRun_lt (step : Nat → Nat → Nat) (hstep : ∀ s b, step s b < 16) (s : Nat) (hs : s < 16)
    (b : Bytes) : scanRun step s b < 16 := by
  induction b generalizing s with
  | nil => exact hs
  | cons x b ih => exact ih _ (hstep _ _)

theorem toNat_scanRun (step : Nat → Nat → Nat) (hstep : ∀ s b, step s b < 16) (s : Nat) (hs : s < 16)
    (b : Bytes) : (BitVec.ofNat 64 (scanRun step s b)).toNat = scanRun step s b := by
  have := scanRun_lt step hstep s hs b
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## 3. One byte: extract it, read the transition -/

/-- The automaton's step on byte `k` of word `w` from state `s`: one read of cell
`tb + (s << 8 ^ b)`. -/
def stepByteW (tb s w : W .u64) (k : Nat) : SemM (W .u64) := do
  let x ← shrW w (UInt8.ofNat (8 * k))
  let m ← constW 0xff#64
  let b ← andW x m
  let hi ← shlW s 8
  let idx ← xorW hi b
  let a ← addW tb idx
  let r ← consReadW a.toConsPtr
  pure r.1

private theorem shift_toNat : ∀ k < 8, (UInt8.ofNat (8 * k)).toNat = 8 * k := by decide

private theorem xor_eq_add : ∀ s < 16, ∀ y < 256, s * 256 ^^^ y = s * 256 + y := by decide +kernel

theorem stepAddr (s w : BitVec 64) (k : Nat) (hk : k < 8) (hs : s.toNat < 16) :
    (s <<< 8) ^^^ ((w >>> (UInt8.ofNat (8 * k)).toNat) &&& 0xff#64) =
      BitVec.ofNat 64 (s.toNat * 256 + byteOf w k) := by
  apply BitVec.eq_of_toNat_eq
  have hb := byteOf_lt w k
  have hy : ((w >>> (UInt8.ofNat (8 * k)).toNat) &&& 0xff#64).toNat = byteOf w k := by
    rw [BitVec.toNat_and, show (0xff#64).toNat = 2 ^ 8 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      shift_toNat k hk]
    rfl
  have hx : (s <<< 8).toNat = s.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_xor, hy, hx, xor_eq_add _ hs _ hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem bwp_stepByteW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {tb s w : W .u64} {k : Nat} (hk : k < 8) (htb : tb.id < n) (hs : s.id < n) (hw : w.id < n)
    (hsl : (V s.id).toNat < 16) {step : Nat → Nat → Nat} (htab : TableFor step mem (V tb.id)) :
    SemBWP mem sponge CallOk V g true n es (stepByteW tb s w k) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      V out.id = BitVec.ofNat 64 (step (V s.id).toNat (byteOf (V w.id) k))) := by
  unfold stepByteW
  refine (SemBWP.of_semWP (wp_shrW hw)).step ?_
  intro x n1 _ _ ⟨hn1, hx, _, hxv⟩
  refine (SemBWP.of_semWP (wp_constW 0xff#64)).step ?_
  intro m n2 _ _ ⟨hn2, hm, _, hmv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b n3 _ _ ⟨hn3, hb, _, hbv⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro hi n4 _ _ ⟨hn4, hhi, _, hhiv⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro idx n5 _ _ ⟨hn5, hidx, _, hidxv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro a n6 _ _ ⟨hn6, ha, _, hav⟩
  refine (bwp_consReadW (p := a.toConsPtr) (by exact ha)).step ?_
  intro r n7 _ _ ⟨hn7, hr1, _, hrT, _⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, hr1, ?_⟩)
  obtain ⟨hv, _⟩ := hrT rfl
  rw [hv]
  change (mem (V a.id)).1 = _
  have hbyte := byteOf_lt (V w.id) k
  have hv' : V a.id = V tb.id + BitVec.ofNat 64 ((V s.id).toNat * 256 + byteOf (V w.id) k) := by
    rw [hav, hidxv, hhiv, hbv, hxv, hmv]
    simp only [UInt8.toNat] at *
    rw [← stepAddr (V s.id) (V w.id) k hk hsl]
    rfl
  have hlt : (V s.id).toNat * 256 + byteOf (V w.id) k < 4096 := by omega
  rw [hv', htab _ hlt]
  have e1 : ((V s.id).toNat * 256 + byteOf (V w.id) k) / 256 = (V s.id).toNat := by omega
  have e2 : ((V s.id).toNat * 256 + byteOf (V w.id) k) % 256 = byteOf (V w.id) k := by omega
  rw [e1, e2]

/-! ## 3b. A public-table read -/

private theorem agreeAt {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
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
  have hvg := agreeAt hext hAg (hlen ▸ hg)
  have hvk := agreeAt hext hAg (hlen ▸ hkey)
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
    simp [hk]
  show n ≤ n + m ∧ (∀ k < m, (((List.range m).map fun i => (⟨n + i⟩ : W .u64)).getD k ⟨0⟩).id < n + m) ∧
    ∃ j < tbl.length, V key.id = BitVec.ofNat 64 j ∧
      ∀ k < m, V (((List.range m).map fun i => (⟨n + i⟩ : W .u64)).getD k ⟨0⟩).id = (tbl.getD j []).getD k 0#64
  refine ⟨by omega, fun k hk => by rw [getD_range_map n m k hk]; show n + k < n + m; omega, j, hj', hkj,
    fun k hk => ?_⟩
  rw [getD_range_map n m k hk]
  show V (n + k) = _
  rw [hval k hk, hrep]
  simp [normTbl, normRow, List.getD_eq_getElem?_getD, hj', hk]⟩

/-! ## 4. A cell's sixteen bytes -/

/-- The word holding byte `j` of a cell. -/
def cellWord (w0 w1 : W .u64) (j : Nat) : W .u64 := if j < 8 then w0 else w1

/-- The automaton over bytes `js` of a cell, every one taken. -/
def scanBytesW (tb w0 w1 : W .u64) : W .u64 → List Nat → SemM (W .u64)
  | s, [] => pure s
  | s, j :: js => do
    let v ← stepByteW tb s (cellWord w0 w1 j) (j % 8)
    scanBytesW tb w0 w1 v js

/-- The cell bytes `js` of words `w0, w1`. -/
def laneBytes (w0 w1 : BitVec 64) (js : List Nat) : Bytes :=
  js.map fun j => byteOf (if j < 8 then w0 else w1) (j % 8)

theorem bwp_scanBytesW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {tb w0 w1 : W .u64} {step : Nat → Nat → Nat}
    (hstep : ∀ s b, step s b < 16) (htab : TableFor step mem (V tb.id)) :
    ∀ (js : List Nat) (s : W .u64) (n : Nat) (es : ESt), tb.id < n → w0.id < n → w1.id < n →
      s.id < n → (V s.id).toNat < 16 →
      SemBWP mem sponge CallOk V g true n es (scanBytesW tb w0 w1 s js) (fun out n' _ =>
        n ≤ n' ∧ out.id < n' ∧
        V out.id = BitVec.ofNat 64 (scanRun step (V s.id).toNat (laneBytes (V w0.id) (V w1.id) js)))
  | [], s, n, es, _, _, _, hs, hsl => by
    refine SemBWP.pure (fun _ _ _ => ⟨Nat.le_refl _, hs, ?_⟩)
    simp [laneBytes, scanRun]
  | j :: js, s, n, es, htb, h0, h1, hs, hsl => by
    simp only [scanBytesW]
    have hcw : (cellWord w0 w1 j).id < n := by unfold cellWord; split <;> assumption
    refine (bwp_stepByteW (Nat.mod_lt _ (by decide)) htb hs hcw hsl htab).step ?_
    intro v n1 es1 _ ⟨hn1, hv, hvv⟩
    have hvl : (V v.id).toNat < 16 := by
      rw [hvv, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hstep _ _)
    refine (bwp_scanBytesW hstep htab js v n1 es1 (by omega) (by omega) (by omega) hv hvl).weaken ?_
    intro out n' es' _ ⟨hn', hout, hov⟩
    refine ⟨by omega, hout, ?_⟩
    rw [hov, hvv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hstep _ _) (by decide))]
    have hw : V (cellWord w0 w1 j).id = if j < 8 then V w0.id else V w1.id := by
      unfold cellWord; split <;> rfl
    simp [laneBytes, scanRun_cons, hw]

/-- The automaton over bytes `js` of a cell, each step kept only for `lo ≤ j < e`. -/
def scanActW (tb lo e w0 w1 : W .u64) : W .u64 → List Nat → SemM (W .u64)
  | s, [] => pure s
  | s, j :: js => do
    let v ← stepByteW tb s (cellWord w0 w1 j) (j % 8)
    let jc ← constW (BitVec.ofNat 64 j)
    let below ← ltW jc lo
    let inEnd ← ltW jc e
    let nb ← notW below
    let act ← andW nb inEnd
    let s' ← muxW act v s
    scanActW tb lo e w0 w1 s' js

theorem bwp_scanActW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {tb lo e w0 w1 : W .u64} {step : Nat → Nat → Nat}
    (hstep : ∀ s b, step s b < 16) (htab : TableFor step mem (V tb.id)) :
    ∀ (js : List Nat) (s : W .u64) (n : Nat) (es : ESt), (∀ j ∈ js, j < 16) →
      tb.id < n → lo.id < n → e.id < n → w0.id < n → w1.id < n →
      s.id < n → (V s.id).toNat < 16 →
      SemBWP mem sponge CallOk V g true n es (scanActW tb lo e w0 w1 s js) (fun out n' _ =>
        n ≤ n' ∧ out.id < n' ∧
        V out.id = BitVec.ofNat 64 (scanRun step (V s.id).toNat (laneBytes (V w0.id) (V w1.id)
          (js.filter fun j => decide ((V lo.id).toNat ≤ j ∧ j < (V e.id).toNat)))))
  | [], s, n, es, _, _, _, _, _, _, hs, hsl => by
    refine SemBWP.pure (fun _ _ _ => ⟨Nat.le_refl _, hs, ?_⟩)
    simp [laneBytes, scanRun]
  | j :: js, s, n, es, hjs, htb, hlo, he, h0, h1, hs, hsl => by
    simp only [scanActW]
    have hj : j < 16 := hjs j (by simp)
    have hcw : (cellWord w0 w1 j).id < n := by unfold cellWord; split <;> assumption
    refine (bwp_stepByteW (Nat.mod_lt _ (by decide)) htb hs hcw hsl htab).step ?_
    intro v n1 _ _ ⟨hn1, hv, hvv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro jc n2 _ _ ⟨hn2, hjc, _, hjcv⟩
    refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
    intro below n3 _ _ ⟨hn3, hbel, _, hbelv⟩
    refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
    intro inEnd n4 _ _ ⟨hn4, hin, _, hinv⟩
    refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
    intro nb n5 _ _ ⟨hn5, hnb, _, hnbv⟩
    refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
    intro act n6 _ _ ⟨hn6, hact, _, hactv⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
    intro s' n7 es7 _ ⟨hn7, hs', _, hs'v⟩
    have hjN : (V jc.id).toNat = j := by rw [hjcv, BitVec.toNat_ofNat]; omega
    have hactb : (V act.id).getLsbD 0 =
        decide ((V lo.id).toNat ≤ j ∧ j < (V e.id).toNat) := by
      rw [hactv, hnbv, hbelv, hinv, hjN, BitVec.getLsbD_and, BitVec.getLsbD_not,
        maskOf_getLsbD_zero, maskOf_getLsbD_zero]
      by_cases h1 : j < (V lo.id).toNat <;> by_cases h2 : j < (V e.id).toNat <;> simp [h1, h2] <;> omega
    have hvl : (V v.id).toNat < 16 := by
      rw [hvv, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hstep _ _)
    have hs'l : (V s'.id).toNat < 16 := by
      rw [hs'v]; split <;> assumption
    refine (bwp_scanActW hstep htab js s' n7 es7 (fun j' hj' => hjs j' (by simp [hj'])) (by omega)
      (by omega) (by omega) (by omega) (by omega) hs' hs'l).weaken ?_
    intro out n' es' _ ⟨hn', hout, hov⟩
    refine ⟨by omega, hout, ?_⟩
    rw [hov]
    have hw : V (cellWord w0 w1 j).id = if j < 8 then V w0.id else V w1.id := by
      unfold cellWord; split <;> rfl
    rw [hs'v, hactb]
    by_cases hact' : (V lo.id).toNat ≤ j ∧ j < (V e.id).toNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hact')), List.filter_cons_of_pos (by simpa using hact')]
      simp only [laneBytes, List.map_cons, scanRun_cons]
      rw [hvv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hstep _ _) (by decide)), hw]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hact')), List.filter_cons_of_neg (by simpa using hact')]

/-- The positions of a cell from `lo` to the end of the run, in order. -/
theorem range_filter_window (lo e : Nat) :
    ∀ m, (List.range m).filter (fun j => decide (lo ≤ j ∧ j < e)) =
      (List.range (min m e - lo)).map (lo + ·)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.filter_append, range_filter_window lo e m]
    by_cases h : lo ≤ m ∧ m < e
    · have hk : min (m + 1) e - lo = (min m e - lo) + 1 := by omega
      rw [hk, List.range_succ, List.map_append]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true h, ite_true, List.map_cons,
        List.map_nil]
      congr 2; omega
    · have hk : min (m + 1) e - lo = min m e - lo := by omega
      rw [hk]
      simp [h]

theorem laneBytes_stream (mem : Heap) (p : BitVec 64) (lo k : Nat) (hk : lo + k ≤ 16) :
    laneBytes (mem p).1 (mem p).2 ((List.range k).map (lo + ·)) = streamBytes mem p lo k := by
  unfold laneBytes streamBytes
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  have := List.mem_range.mp ht
  simp only [Function.comp_apply]
  rw [cellBytes mem p (lo + t) (by omega)]

/-! ## 5. The regions -/

/-- The region ids the scanner and its table take in a book. The book that holds them chooses
them (`strIds` in `strCheckBook`); the regions call each other by these ids. -/
structure TextIds where
  part : Nat
  full : Nat
  table : Nat
  deriving DecidableEq, Repr

/-- The ids fit in a word. -/
def TextIds.Small (ids : TextIds) : Prop := ids.part < 2 ^ 64 ∧ ids.full < 2 ^ 64 ∧ ids.table < 2 ^ 64

/-- `str_scan_part` (`ids.part`): `(p, r)` and carried `[tb, s, lo]`. -/
def scanPartProg (ids : TextIds) : SemM (W .u64) := do
  let p ← arg0W
  let r ← arg1W
  let tb ← carryInW 0
  let s ← carryInW 1
  let lo ← carryInW 2
  let (w0, w1) ← consReadW p.toConsPtr
  let e ← addW lo r
  let s16 ← scanActW tb lo e w0 w1 s (List.range 16)
  let c16 ← constW 16#64
  let more ← ltW c16 e
  let rest ← subW e c16
  let p1 ← addKW p 1#64
  let big ← leW c16 rest
  let callFull ← andW more big
  let nbig ← notW big
  let callPart ← andW more nbig
  let fullId ← constW (BitVec.ofNat 64 ids.full)
  let partId ← constW (BitVec.ofNat 64 ids.part)
  let z ← constW 0#64
  let x ← withGuard callFull (callW fullId p1 rest [tb, s16])
  let y ← withGuard callPart (callW partId p1 rest [tb, s16, z])
  let t ← muxW callPart y s16
  muxW callFull x t

/-- `str_scan_full` (`ids.full`): `(p, r)` with `r ≥ 16` and carried `[tb, s]`. -/
def scanFullProg (ids : TextIds) : SemM (W .u64) := do
  let p ← arg0W
  let r ← arg1W
  let tb ← carryInW 0
  let s ← carryInW 1
  let (w0, w1) ← consReadW p.toConsPtr
  let s16 ← scanBytesW tb w0 w1 s (List.range 16)
  let rest ← subKW r 16#64
  let p1 ← addKW p 1#64
  let c16 ← constW 16#64
  let big ← leW c16 rest
  let nz ← neZeroW rest
  let nbig ← notW big
  let small ← andW nz nbig
  let fullId ← constW (BitVec.ofNat 64 ids.full)
  let partId ← constW (BitVec.ofNat 64 ids.part)
  let z ← constW 0#64
  let x ← withGuard big (callNextW fullId p1 rest [tb, s16])
  let y ← withGuard small (callW partId p1 rest [tb, s16, z])
  let t ← muxW small y s16
  muxW big x t

/-- The public table of a sixteen-state byte automaton: row `v` is `[step (v / 256) (v % 256)]`. -/
def stepTable (step : Nat → Nat → Nat) : List (List (BitVec 64)) :=
  (List.range 4096).map fun v => [BitVec.ofNat 64 (step (v / 256) (v % 256))]

theorem stepTable_length (step : Nat → Nat → Nat) : (stepTable step).length = 4096 := by
  simp [stepTable]

theorem stepTable_getD (step : Nat → Nat → Nat) (v : Nat) (hv : v < 4096) :
    ((stepTable step).getD v []).getD 0 0#64 = BitVec.ofNat 64 (step (v / 256) (v % 256)) := by
  simp [stepTable, List.getD_eq_getElem?_getD, hv]

/-- `str_table` (region `id`): lane `u` with carried `[tb]` checks cell `tb + u` against row `u`
of the public table of `step` and continues in the next lane while `u + 1 < 4096`. A book anchors
its row `0` once (`callRow0W id`), from a region every run of its entry reaches. A book may hold
several, one per automaton, each with its own id and `tb`. -/
def tableProg (id : Nat) (step : Nat → Nat → Nat) : SemM (W .u64) := do
  let u ← arg0W
  let a1 ← arg1W
  let tb ← carryInW 0
  let row ← treadW u (stepTable step) (.shift 0) 1
  let a ← addW tb u
  let (x, _) ← consReadW a.toConsPtr
  requireEqW x (row.getD 0 ⟨0⟩)
  let u1 ← addKW u 1#64
  let c ← constW 4096#64
  let more ← ltW u1 c
  let selfId ← constW (BitVec.ofNat 64 id)
  let _ ← withGuard more (callNextW selfId u1 a1 [tb])
  pure u

def scanPartSrc (ids : TextIds) : SemSrc := SemM.regionC ids.part "str_scan_part" 1 3 (scanPartProg ids)
def scanFullSrc (ids : TextIds) : SemSrc := SemM.regionC ids.full "str_scan_full" 1 2 (scanFullProg ids)
def tableSrc (id : Nat) (step : Nat → Nat → Nat) : SemSrc := SemM.regionC id "str_table" 1 1 (tableProg id step)

/-! ## 6. Contracts -/

/-- `str_scan_part` on `(p, r)`, carried `[tb, s, lo]`: for every sixteen-state automaton whose
table is at `tb`, the automaton from state `s` over the `r` bytes from byte `lo` of the stream at
cell `p`. -/
def partC : RegionContract
  | mem, p, r, [tb, s, lo], ret => ∀ step : Nat → Nat → Nat, (∀ s b, step s b < 16) →
    TableFor step mem tb → s.toNat < 16 → lo.toNat < 16 → r.toNat < 2 ^ 62 →
      ret = BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem p lo.toNat r.toNat))
  | _, _, _, _, _ => True

/-- `str_scan_full` on `(p, r)` with `16 ≤ r`, carried `[tb, s]`. -/
def fullC : RegionContract
  | mem, p, r, [tb, s], ret => ∀ step : Nat → Nat → Nat, (∀ s b, step s b < 16) →
    TableFor step mem tb → s.toNat < 16 → 16 ≤ r.toNat → r.toNat < 2 ^ 62 →
      ret = BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem p 0 r.toNat))
  | _, _, _, _, _ => True

/-- `str_table` of `step`, lane `u`, carried `[tb]`: rows `u .. 4096` of the table are at `tb`. -/
def tableC (step : Nat → Nat → Nat) : RegionContract
  | mem, u, _, [tb], _ =>
    u.toNat < 4096 → ∀ v, u.toNat ≤ v → v < 4096 →
      (mem (tb + BitVec.ofNat 64 v)).1 = BitVec.ofNat 64 (step (v / 256) (v % 256))
  | _, _, _, _, _ => True

/-- Row `0` of a table region on `[tb]` certifies the whole table. -/
theorem table_of_row0 (mem : Heap) (step : Nat → Nat → Nat) (a1 tb ret : BitVec 64)
    (h : tableC step mem 0#64 a1 [tb] ret) : TableFor step mem tb :=
  fun v hv => h (by decide) v (Nat.zero_le _) hv

/-- A book's contract table gives the text regions these contracts at their ids. Every region
proof below holds for every book and every table that agrees. -/
def TextIds.Agrees (ids : TextIds) (C : Nat → RegionContract) : Prop :=
  C ids.part = partC ∧ C ids.full = fullC ∧ C ids.table = tableC strScanStep

/-- The text regions' contracts at `ids`, `other` elsewhere. -/
def textContracts (ids : TextIds) (other : Nat → RegionContract) : Nat → RegionContract := fun k =>
  if k = ids.part then partC else if k = ids.full then fullC else if k = ids.table then tableC strScanStep
  else other k

theorem textContracts_agrees (ids : TextIds) (other : Nat → RegionContract)
    (h1 : ids.part ≠ ids.full) (h2 : ids.part ≠ ids.table) (h3 : ids.full ≠ ids.table) :
    ids.Agrees (textContracts ids other) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext <;> simp [textContracts, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem textContracts_other (ids : TextIds) (other : Nat → RegionContract) (k : Nat)
    (h1 : k ≠ ids.part) (h2 : k ≠ ids.full) (h3 : k ≠ ids.table) :
    textContracts ids other k = other k := by
  simp [textContracts, h1, h2, h3]

theorem toNat_id (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem table_satisfies (book : SemBook) (id : Nat) (hid : id < 2 ^ 64) (step : Nat → Nat → Nat)
    (C : BookContracts book) (hC : C id = tableC step) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (tableSrc id step) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨tb, rfl⟩ : ∃ tb, cs = [tb] := by
    match cs, hcs with
    | [tb], _ => exact ⟨tb, rfl⟩
  have htbV : V 2 = tb := hvc 0 (by decide)
  rw [hC]
  unfold tableProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro u n1 es1 _ ⟨rfl, rfl, hu, _, huv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro a1w n2 es2 _ ⟨rfl, rfl, ha1, _, _⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro tbw n3 es3 _ ⟨rfl, rfl, htbw, _, htbwv⟩
  refine (bwp_treadW (m := 1) (by omega)).step ?_
  intro row n4 es4 _ ⟨hn4, he, j, hj, hkj, hev⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro a n5 es5 _ ⟨hn5, ha, _, hav⟩
  refine (bwp_consReadW (p := a.toConsPtr) (by exact ha)).step ?_
  intro x n6 es6 _ ⟨hn6, hx1, _, hxT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by have := he 0 (by decide); omega))).step ?_
  intro _ n7 es7 _ ⟨hn7, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro u1 n8 es8 _ ⟨hn8, hu1, _, hu1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c n9 es9 _ ⟨hn9, hc, _, hcv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro more n10 es10 _ ⟨hn10, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n11 es11 _ ⟨hn11, hsid, _, hsidv⟩
  refine bwp_withGuard_bind (by omega) (fun g' n₀ es_g hn₀ hg' => ?_)
  refine (bwp_callNextW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).weaken ?_
  intro ret n12 es12 _ ⟨hn12, _, hcT, _⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  show tableC step mem a0 a1 [tb] _
  intro hu4096 v hle hv
  have hxv : V x.1.id = (mem (V a.id)).1 := (hxT rfl).1
  have hxe : V x.1.id = V (row.getD 0 ⟨0⟩).id := hreq rfl
  rw [stepTable_length] at hj
  have huN : (V u.id).toNat = j := by rw [hkj, BitVec.toNat_ofNat]; omega
  have ha0 : V u.id = a0 := by rw [huv]; exact h0
  rw [ha0] at huN
  by_cases hveq : v = a0.toNat
  · subst hveq
    have hcell : tb + BitVec.ofNat 64 a0.toNat = V a.id := by
      rw [hav, htbwv, Nat.add_zero, htbV, ha0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hcell, ← hxv, hxe, hev 0 (by decide), huN]
    exact stepTable_getD step j hj
  · have hlt : a0.toNat + 1 < 4096 := by omega
    have hu1N : (V u1.id).toNat = a0.toNat + 1 := by
      rw [hu1v, ha0, BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmoreT : (V more.id).getLsbD 0 = true := by
      rw [hmorev, hcv, maskOf_getLsbD_zero, hu1N]; simp; omega
    have hc := hcT (by rw [hmoreT]; rfl) rfl
    simp only [hsidv, toNat_id _ hid, hC, tableC, List.map_cons, List.map_nil] at hc
    have := hc (by rw [hu1N]; omega) v (by rw [hu1N]; omega) hv
    rwa [htbwv, Nat.add_zero, htbV] at this

/-- A run satisfies every postcondition of a family when it satisfies each. -/
theorem SemBWP.all {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {m : SemM α} {ι : Sort _} {P : ι → α → Nat → ESt → Prop}
    (h : ∀ i, SemBWP mem sponge CallOk V g gVal n es m (P i)) :
    SemBWP mem sponge CallOk V g gVal n es m (fun a n' es' => ∀ i, P i a n' es') :=
  ⟨fun h1 h2 h3 h4 h5 h6 i => (h i).hold h1 h2 h3 h4 h5 h6⟩

/-- A call under a guard, read through the callee's contract. -/
theorem bwp_guardCall {book : SemBook} {Contracts : BookContracts book} {mem : Heap}
    {sponge : SpongeRel} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {c : W .mask} {k a0 a1 : W .u64} {cs : List (W .u64)} {β : Type} {f : W .u64 → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hc : c.id < n) (hk : k.id < n) (ha0 : a0.id < n) (ha1 : a1.id < n) (hcs : ∀ w ∈ cs, w.id < n)
    (hf : ∀ ret n' es', n < n' → ret.id < n' →
      ((V c.id).getLsbD 0 = true →
        Contracts (V k.id).toNat mem (V a0.id) (V a1.id) (cs.map fun w => V w.id) (V ret.id)) →
      ((V c.id).getLsbD 0 = false → V ret.id = 0#64) →
      SemBWP mem sponge (ContractCallOk Contracts mem) V g true n' es' (f ret) Goal) :
    SemBWP mem sponge (ContractCallOk Contracts mem) V g true n es
      (withGuard c (callW k a0 a1 cs) >>= f) Goal := by
  refine bwp_withGuard_bind hc (fun g' n₀ es_g hn₀ hg' => ?_)
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => by have := hcs w hw; omega)).weaken ?_
  intro ret n' es' _ ⟨hn', hret, hT, hF⟩
  exact hf ret n' es' (by omega) hret (fun h => hT (by rw [h]; rfl) rfl) (fun h => hF (by rw [h]; rfl))

/-- An adjacent call under a guard, read through the callee's contract. -/
theorem bwp_guardCallNext {book : SemBook} {Contracts : BookContracts book} {mem : Heap}
    {sponge : SpongeRel} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {c : W .mask} {k a0 a1 : W .u64} {cs : List (W .u64)} {β : Type} {f : W .u64 → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hc : c.id < n) (hk : k.id < n) (ha0 : a0.id < n) (ha1 : a1.id < n) (hcs : ∀ w ∈ cs, w.id < n)
    (hf : ∀ ret n' es', n < n' → ret.id < n' →
      ((V c.id).getLsbD 0 = true →
        Contracts (V k.id).toNat mem (V a0.id) (V a1.id) (cs.map fun w => V w.id) (V ret.id)) →
      ((V c.id).getLsbD 0 = false → V ret.id = 0#64) →
      SemBWP mem sponge (ContractCallOk Contracts mem) V g true n' es' (f ret) Goal) :
    SemBWP mem sponge (ContractCallOk Contracts mem) V g true n es
      (withGuard c (callNextW k a0 a1 cs) >>= f) Goal := by
  refine bwp_withGuard_bind hc (fun g' n₀ es_g hn₀ hg' => ?_)
  refine (bwp_callNextW (by omega) (by omega) (by omega) (fun w hw => by have := hcs w hw; omega)).weaken ?_
  intro ret n' es' _ ⟨hn', hret, hT, hF⟩
  exact hf ret n' es' (by omega) hret (fun h => hT (by rw [h]; rfl) rfl) (fun h => hF (by rw [h]; rfl))

theorem laneBytes_full (mem : Heap) (p : BitVec 64) :
    laneBytes (mem p).1 (mem p).2 (List.range 16) = streamBytes mem p 0 16 := by
  rw [← laneBytes_stream mem p 0 16 (by decide)]
  simp

theorem streamBytes_split (mem : Heap) (p : BitVec 64) (lo k q : Nat) (hk : lo + k = 16) :
    streamBytes mem p lo (k + q) = streamBytes mem p lo k ++ streamBytes mem (p + 1#64) 0 q := by
  rw [streamBytes_add, hk, streamBytes_next]

theorem full_satisfies (book : SemBook) (ids : TextIds) (hids : ids.Small) (C : BookContracts book)
    (hC : ids.Agrees C) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (scanFullSrc ids) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨tb, s, rfl⟩ : ∃ tb s, cs = [tb, s] := by
    match cs, hcs with
    | [tb, s], _ => exact ⟨tb, s, rfl⟩
  have htbV : V 2 = tb := hvc 0 (by decide)
  have hsV : V 3 = s := hvc 1 (by decide)
  rw [hC.2.1]
  refine (SemBWP.all (P := fun (step : Nat → Nat → Nat) (ret : W .u64) (_ : Nat) (_ : ESt) =>
      (∀ x y, step x y < 16) → TableFor step mem tb → s.toNat < 16 → 16 ≤ a1.toNat → a1.toNat < 2 ^ 62 →
        V ret.id = BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem a0 0 a1.toNat)))
    (fun step => ?_)).weaken (fun _ _ _ _ h => h)
  refine (Classical.em ((∀ x y, step x y < 16) ∧ TableFor step mem tb ∧ s.toNat < 16 ∧ 16 ≤ a1.toNat ∧
      a1.toNat < 2 ^ 62)).elim
    (fun hpre => ?_)
    (fun hpre => ⟨fun _ _ _ _ _ _ => fun h0 h1 h2 h3 h4 => absurd ⟨h0, h1, h2, h3, h4⟩ hpre⟩)
  obtain ⟨hstep, htab, hsl, hr16, hr62⟩ := hpre
  unfold scanFullProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro pw n1 es1 _ ⟨rfl, rfl, _, _, hpv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro rw' n2 es2 _ ⟨rfl, rfl, _, _, hrv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro tbw n3 es3 _ ⟨rfl, rfl, _, _, htbwv⟩
  refine (SemBWP.of_semWP (wp_carryInW 1 _ (by omega))).step ?_
  intro sw n4 es4 _ ⟨rfl, rfl, _, _, hswv⟩
  simp only [Nat.add_zero, show 2 + 1 = 3 from rfl] at htbwv hswv
  rw [htbV] at htbwv
  rw [hsV] at hswv
  rw [h0] at hpv
  rw [h1] at hrv
  refine (bwp_consReadW (p := pw.toConsPtr) (by show pw.id < _; omega)).step ?_
  intro w n5 es5 _ ⟨hn5, hw0, hw1, hwT, _⟩
  obtain ⟨hw0v, hw1v⟩ := hwT rfl
  change V w.1.id = (mem (V pw.id)).1 at hw0v
  change V w.2.id = (mem (V pw.id)).2 at hw1v
  rw [hpv] at hw0v hw1v
  refine (bwp_scanBytesW (tb := tbw) (w0 := w.1) (w1 := w.2) hstep (by rwa [htbwv]) (List.range 16) sw n5
    es5 (by omega) hw0 hw1 (by omega) (by rwa [hswv])).step ?_
  intro s16 n6 es6 _ ⟨hn6, hs16, hs16v⟩
  rw [hw0v, hw1v, laneBytes_full, hswv] at hs16v
  refine (SemBWP.of_semWP (wp_subKW (by omega))).step ?_
  intro rest n7 es7 _ ⟨hn7, hrest, _, hrestv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p1 n8 es8 _ ⟨hn8, hp1, _, hp1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c16 n9 es9 _ ⟨hn9, hc16, _, hc16v⟩
  refine (SemBWP.of_semWP (wp_leW (by omega) (by omega))).step ?_
  intro big n10 es10 _ ⟨hn10, hbig, _, hbigv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro nz n11 es11 _ ⟨hn11, hnz, _, hnzv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nbig n12 es12 _ ⟨hn12, hnbig, _, hnbigv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro small n13 es13 _ ⟨hn13, hsmall, _, hsmallv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro fullId n14 es14 _ ⟨hn14, hfull, _, hfullv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro partId n15 es15 _ ⟨hn15, hpart, _, hpartv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n16 es16 _ ⟨hn16, hz, _, hzv⟩
  refine bwp_guardCallNext (by omega) (by omega) (by omega) (by omega) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> omega) ?_
  intro x n17 es17 hn17 hx hxT _
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> omega) ?_
  intro y n18 es18 hn18 hy hyT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t n19 es19 _ ⟨hn19, ht, _, htv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n20 es20 _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _ _ _ _ _
  obtain ⟨S, hS⟩ : ∃ S, S = scanRun step s.toNat (streamBytes mem a0 0 16) := ⟨_, rfl⟩
  have hSl : S < 16 := hS ▸ scanRun_lt step hstep _ hsl _
  rw [← hS] at hs16v
  have hs16N : (V s16.id).toNat = S := by
    rw [hs16v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hqN : (V rest.id).toNat = a1.toNat - 16 := by
    rw [hrestv, hrv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hr16)]; rfl
  have hbytes : streamBytes mem a0 0 a1.toNat =
      streamBytes mem a0 0 16 ++ streamBytes mem (a0 + 1#64) 0 (a1.toNat - 16) := by
    rw [← streamBytes_split mem a0 0 16 _ rfl]; congr 1; omega
  have hgoal : ∀ q, q = a1.toNat - 16 →
      BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem a0 0 a1.toNat)) =
        BitVec.ofNat 64 (scanRun step S (streamBytes mem (a0 + 1#64) 0 q)) := by
    intro q hq; rw [hbytes, scanRun_append, ← hS, hq]
  have hbigb : (V big.id).getLsbD 0 = decide (16 ≤ a1.toNat - 16) := by
    rw [hbigv, maskOf_getLsbD_zero, hc16v, hqN]; rfl
  have hnzb : (V nz.id).getLsbD 0 = decide (a1.toNat - 16 ≠ 0) := by
    rw [hnzv, maskOf_getLsbD_zero]
    by_cases hq : a1.toNat - 16 = 0
    · have : V rest.id = 0#64 := BitVec.eq_of_toNat_eq (by rw [hqN, hq]; rfl)
      simp [this, hq]
    · have : V rest.id ≠ 0#64 := fun h => hq (by rw [← hqN, h]; rfl)
      simp [this, hq]
  have hsmallb : (V small.id).getLsbD 0 = decide (a1.toNat - 16 ≠ 0 ∧ a1.toNat - 16 < 16) := by
    rw [hsmallv, BitVec.getLsbD_and, hnbigv, BitVec.getLsbD_not, hnzb, hbigb]
    by_cases h1 : a1.toNat - 16 = 0 <;> by_cases h2 : 16 ≤ a1.toNat - 16 <;> simp [h1, h2] <;> omega
  rw [hretv]
  show _ = BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem a0 0 a1.toNat))
  rw [hgoal _ rfl]
  by_cases hq16 : 16 ≤ a1.toNat - 16
  · have hb : (V big.id).getLsbD 0 = true := by rw [hbigb]; simpa using hq16
    simp only [hb, ↓reduceIte]
    have hc := hxT hb
    simp only [hfullv, toNat_id _ hids.2.1, hC.2.1, fullC, List.map_cons,
      List.map_nil] at hc
    rw [hc step hstep (by rwa [htbwv]) (by omega) (by omega) (by omega), hs16N, hp1v, hpv, hqN]
  · have hb : (V big.id).getLsbD 0 = false := by rw [hbigb]; simpa using hq16
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [htv]
    by_cases hq0 : a1.toNat - 16 = 0
    · have hs : (V small.id).getLsbD 0 = false := by rw [hsmallb]; simp [hq0]
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [hs16v, hq0]
      simp [streamBytes]
    · have hs : (V small.id).getLsbD 0 = true := by rw [hsmallb]; simp; omega
      simp only [hs, ↓reduceIte]
      have hc := hyT hs
      simp only [hpartv, toNat_id _ hids.1, hC.1, partC, List.map_cons,
        List.map_nil] at hc
      rw [hc step hstep (by rwa [htbwv]) (by omega) (by rw [hzv]; decide) (by omega), hs16N, hp1v, hpv, hqN,
        hzv]
      rfl

set_option maxRecDepth 8000 in
theorem part_satisfies (book : SemBook) (ids : TextIds) (hids : ids.Small) (C : BookContracts book)
    (hC : ids.Agrees C) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (scanPartSrc ids) := by
  unfold scanPartSrc
  refine regionSatisfiesContract_of_bwp book sponge C ids.part "str_scan_part" 1 3
    (scanPartProg ids) ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨tb, s, lo, rfl⟩ : ∃ tb s lo, cs = [tb, s, lo] := by
    match cs, hcs with
    | [tb, s, lo], _ => exact ⟨tb, s, lo, rfl⟩
  have htbV : V 2 = tb := hvc 0 (by decide)
  have hsV : V 3 = s := hvc 1 (by decide)
  have hloV : V 4 = lo := hvc 2 (by decide)
  rw [hC.1]
  refine (SemBWP.all (P := fun (step : Nat → Nat → Nat) (ret : W .u64) (_ : Nat) (_ : ESt) =>
      (∀ x y, step x y < 16) → TableFor step mem tb → s.toNat < 16 → lo.toNat < 16 → a1.toNat < 2 ^ 62 →
        V ret.id = BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem a0 lo.toNat a1.toNat)))
    (fun step => ?_)).weaken (fun _ _ _ _ h => h)
  refine (Classical.em ((∀ x y, step x y < 16) ∧ TableFor step mem tb ∧ s.toNat < 16 ∧ lo.toNat < 16 ∧
      a1.toNat < 2 ^ 62)).elim
    (fun hpre => ?_)
    (fun hpre => ⟨fun _ _ _ _ _ _ => fun h0 h1 h2 h3 h4 => absurd ⟨h0, h1, h2, h3, h4⟩ hpre⟩)
  obtain ⟨hstep, htab, hsl, hlol, hr62⟩ := hpre
  unfold scanPartProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro pw n1 es1 _ ⟨rfl, rfl, _, _, hpv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro rw' n2 es2 _ ⟨rfl, rfl, _, _, hrv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro tbw n3 es3 _ ⟨rfl, rfl, _, _, htbwv⟩
  refine (SemBWP.of_semWP (wp_carryInW 1 _ (by omega))).step ?_
  intro sw n4 es4 _ ⟨rfl, rfl, _, _, hswv⟩
  refine (SemBWP.of_semWP (wp_carryInW 2 _ (by omega))).step ?_
  intro low n5 es5 _ ⟨rfl, rfl, _, _, hlowv⟩
  simp only [Nat.add_zero, show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl] at htbwv hswv hlowv
  rw [htbV] at htbwv
  rw [hsV] at hswv
  rw [hloV] at hlowv
  rw [h0] at hpv
  rw [h1] at hrv
  refine (bwp_consReadW (p := pw.toConsPtr) (by show pw.id < _; omega)).step ?_
  intro w n6 es6 _ ⟨hn6, hw0, hw1, hwT, _⟩
  obtain ⟨hw0v, hw1v⟩ := hwT rfl
  change V w.1.id = (mem (V pw.id)).1 at hw0v
  change V w.2.id = (mem (V pw.id)).2 at hw1v
  rw [hpv] at hw0v hw1v
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro e n7 es7 _ ⟨hn7, he, _, hev⟩
  refine (bwp_scanActW (tb := tbw) (lo := low) (e := e) (w0 := w.1) (w1 := w.2) hstep (by rwa [htbwv])
    (List.range 16) sw n7 es7 (fun j hj => List.mem_range.mp hj) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rwa [hswv])).step ?_
  intro s16 n8 es8 _ ⟨hn8, hs16, hs16v⟩
  have heN : (V e.id).toNat = lo.toNat + a1.toNat := by
    rw [hev, hlowv, hrv, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [hw0v, hw1v, range_filter_window, hlowv, heN, laneBytes_stream mem a0 _ _ (by omega), hswv]
    at hs16v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c16 n9 es9 _ ⟨hn9, hc16, _, hc16v⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro more n10 es10 _ ⟨hn10, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro rest n11 es11 _ ⟨hn11, hrest, _, hrestv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p1 n12 es12 _ ⟨hn12, hp1, _, hp1v⟩
  refine (SemBWP.of_semWP (wp_leW (by omega) (by omega))).step ?_
  intro big n13 es13 _ ⟨hn13, hbig, _, hbigv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro callFull n14 es14 _ ⟨hn14, hcf, _, hcfv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nbig n15 es15 _ ⟨hn15, hnbig, _, hnbigv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro callPart n16 es16 _ ⟨hn16, hcp, _, hcpv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro fullId n17 es17 _ ⟨hn17, hfull, _, hfullv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro partId n18 es18 _ ⟨hn18, hpart, _, hpartv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n19 es19 _ ⟨hn19, hz, _, hzv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> omega) ?_
  intro x n20 es20 hn20 hx hxT _
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> omega) ?_
  intro y n21 es21 hn21 hy hyT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t n22 es22 _ ⟨hn22, ht, _, htv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n23 es23 _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _ _ _ _ _
  rw [hretv]
  show _ = BitVec.ofNat 64 (scanRun step s.toNat (streamBytes mem a0 lo.toNat a1.toNat))
  have hc16N : (V c16.id).toNat = 16 := by rw [hc16v]; rfl
  have hmoreb : (V more.id).getLsbD 0 = decide (16 < lo.toNat + a1.toNat) := by
    rw [hmorev, maskOf_getLsbD_zero, hc16N, heN]
  by_cases hE : 16 < lo.toNat + a1.toNat
  · have hk : min 16 (lo.toNat + a1.toNat) - lo.toNat = 16 - lo.toNat := by omega
    rw [hk] at hs16v
    obtain ⟨S, hS⟩ : ∃ S, S = scanRun step s.toNat (streamBytes mem a0 lo.toNat (16 - lo.toNat)) :=
      ⟨_, rfl⟩
    rw [← hS] at hs16v
    have hSl : S < 16 := hS ▸ scanRun_lt step hstep _ hsl _
    have hs16N : (V s16.id).toNat = S := by
      rw [hs16v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hqN : (V rest.id).toNat = lo.toNat + a1.toNat - 16 := by
      rw [hrestv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc16N, heN]; omega), heN, hc16N]
    have hbytes : streamBytes mem a0 lo.toNat a1.toNat =
        streamBytes mem a0 lo.toNat (16 - lo.toNat) ++
          streamBytes mem (a0 + 1#64) 0 (lo.toNat + a1.toNat - 16) := by
      rw [← streamBytes_split mem a0 lo.toNat (16 - lo.toNat) _ (by omega)]; congr 1; omega
    rw [hbytes, scanRun_append, ← hS]
    have hbigb : (V big.id).getLsbD 0 = decide (16 ≤ lo.toNat + a1.toNat - 16) := by
      rw [hbigv, maskOf_getLsbD_zero, hc16N, hqN]
    by_cases hq16 : 16 ≤ lo.toNat + a1.toNat - 16
    · have hb : (V callFull.id).getLsbD 0 = true := by
        rw [hcfv, BitVec.getLsbD_and, hmoreb, hbigb]; simp [hE, hq16]
      simp only [hb, ↓reduceIte]
      have hc := hxT hb
      simp only [hfullv, toNat_id _ hids.2.1, hC.2.1, fullC, List.map_cons,
        List.map_nil] at hc
      rw [hc step hstep (by rwa [htbwv]) (by omega) (by omega) (by omega), hs16N, hp1v, hpv, hqN]
    · have hb : (V callFull.id).getLsbD 0 = false := by
        rw [hcfv, BitVec.getLsbD_and, hmoreb, hbigb]; simp [hq16]
      have hp : (V callPart.id).getLsbD 0 = true := by
        rw [hcpv, BitVec.getLsbD_and, hnbigv, BitVec.getLsbD_not, hmoreb, hbigb]; simp [hE, hq16]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [htv]
      simp only [hp, ↓reduceIte]
      have hc := hyT hp
      simp only [hpartv, toNat_id _ hids.1, hC.1, partC, List.map_cons,
        List.map_nil] at hc
      rw [hc step hstep (by rwa [htbwv]) (by omega) (by rw [hzv]; decide) (by omega), hs16N, hp1v, hpv, hqN,
        hzv]
      rfl
  · have hk : min 16 (lo.toNat + a1.toNat) - lo.toNat = a1.toNat := by omega
    rw [hk] at hs16v
    have hb : (V callFull.id).getLsbD 0 = false := by
      rw [hcfv, BitVec.getLsbD_and, hmoreb]; simp [hE]
    have hp : (V callPart.id).getLsbD 0 = false := by
      rw [hcpv, BitVec.getLsbD_and, hmoreb]; simp [hE]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [htv]
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact hs16v

/-! ## 7. The string-check book -/

/-- The ids of the text regions in `strCheckBook`. -/
def strIds : TextIds := { part := 1, full := 2, table := 3 }

theorem strIds_small : strIds.Small := ⟨by decide, by decide, by decide⟩

/-- The stream the entry scans starts at this cell; the table is at cell `0`. -/
def streamBase : BitVec 64 := 4096#64

/-- `str_check` (0, entry): `(pos, len)`. -/
def checkProg : SemM (W .u64) := do
  let pos ← arg0W
  let len ← arg1W
  let z ← constW 0#64
  let lim ← constW (BitVec.ofNat 64 (2 ^ 60))
  requireLtW pos lim
  requireLtW len lim
  let _ ← callRow0W strIds.table z z [z]
  let q ← shrW pos 4
  let base ← constW streamBase
  let p ← addW base q
  let m15 ← constW 15#64
  let lo ← andW pos m15
  let partId ← constW (BitVec.ofNat 64 strIds.part)
  let s ← callW partId p len [z, z, lo]
  requireEqW s z
  pure s

def checkSrc : SemSrc := SemM.region 0 "str_check" 1 checkProg

def strCheckBook : SemBook :=
  { name := "witnessed_call_str_check", hashKind := .keccak256, rootMode := .retWord,
    srcs := [checkSrc, scanPartSrc strIds, scanFullSrc strIds, tableSrc strIds.table strScanStep] }

/-- `str_check`'s contract. -/
def strCheckEntry : RegionContract
  | mem, pos, len, [], ret =>
    ret = 0#64 ∧ ∃ v, streamBytes mem streamBase pos.toNat len.toNat = esc v ∧ Utf8 v
  | _, _, _, _, _ => True

def strContracts : BookContracts strCheckBook :=
  textContracts strIds fun k => if k = 0 then strCheckEntry else fun _ _ _ _ _ => True

theorem strContracts_agrees : strIds.Agrees strContracts :=
  textContracts_agrees _ _ (by decide) (by decide) (by decide)

theorem check_satisfies (sponge : SpongeRel) :
    RegionSatisfiesContract strCheckBook sponge strContracts checkSrc := by
  have hent : strContracts 0 = strCheckEntry := by
    funext; simp [strContracts, textContracts, strIds]
  unfold checkSrc
  refine regionSatisfiesContract_of_bwp0 strCheckBook sponge strContracts 0 "str_check" 1
    checkProg ?_
  intro mem a0 a1 V es₁ h0 h1
  unfold checkProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro pw n1 es1 _ ⟨hn1e, _, _, _, hpv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro lw n2 es2 _ ⟨hn2e, _, _, _, hlv⟩
  rw [h0] at hpv
  rw [h1] at hlv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n3 es3 _ ⟨hn3, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n4 es4 _ ⟨hn4, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n5 es5 _ ⟨hn5, _, hposlt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n6 es6 _ ⟨hn6, _, hlenlt⟩
  refine (bwp_callRow0W (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).step ?_
  intro tret n7 es7 _ ⟨hn7, _, htT, _⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro q n8 es8 _ ⟨hn8, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro base n9 es9 _ ⟨hn9, hbase, _, hbasev⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p n10 es10 _ ⟨hn10, hp, _, hpv'⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m15 n11 es11 _ ⟨hn11, hm15, _, hm15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n12 es12 _ ⟨hn12, hlo, _, hlov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro partId n13 es13 _ ⟨hn13, hpart, _, hpartv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega)).step ?_
  intro sret n14 es14 _ ⟨hn14, hs, hsT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n15 es15 _ ⟨hn15, _, hseq⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  rw [hent]
  show strCheckEntry mem a0 a1 [] _
  have hpos : a0.toNat < 2 ^ 60 := by have := hposlt rfl; rw [hpv, hlimv] at this; simpa using this
  have hlen : a1.toNat < 2 ^ 60 := by have := hlenlt rfl; rw [hlv, hlimv] at this; simpa using this
  have htabC := htT rfl rfl
  simp only [toNat_id _ strIds_small.2.2, strContracts_agrees.2.2, tableC, List.map_cons,
    List.map_nil, hzv] at htabC
  have htab : TableOk mem 0#64 := fun v hv => htabC (by decide) v (Nat.zero_le _) hv
  have hsC := hsT rfl rfl
  simp only [hpartv, toNat_id _ strIds_small.1, strContracts_agrees.1, partC,
    List.map_cons, List.map_nil, hzv] at hsC
  have hloN : (V lo.id).toNat = a0.toNat % 16 := by
    rw [hlov, hpv, hm15v, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hpE : V p.id = streamBase + BitVec.ofNat 64 (a0.toNat / 16) := by
    rw [hpv', hbasev, hqv, hpv]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have hsv := hsC strScanStep strScanStep_lt htab (by decide) (by rw [hloN]; omega) (by rw [hlv]; omega)
  rw [hloN, hlv, hpE, ← streamBytes_cell] at hsv
  have hz0 : V sret.id = 0#64 := by rw [hseq rfl, hzv]
  refine ⟨hz0, ?_⟩
  rw [hz0] at hsv
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at hsv
  have hrun : strScanRun 0 (streamBytes mem streamBase a0.toNat a1.toNat) = 0 := by
    have h1 := congrArg BitVec.toNat hsv
    rw [toNat_scanRun strScanStep strScanStep_lt 0 (by decide)] at h1
    simpa [strScanRun_eq] using h1.symm
  exact (strScan_iff _ (streamBytes_byteRange _ _ _ _)).mp hrun

-- The facts of `strCheckBook`'s regions, each checked by the kernel over its own region.
book_facts strCheckFacts := strCheckBook

/-- The book passes the anchor gate and makes one row-0 call a target, decided over its regions'
facts (`SemBookFacts.anchors_of_facts`), which compile no region. -/
theorem strCheckBook_anchors : checkBookAnchors strCheckBook 0 = true ∧ row0Once strCheckBook 0 = true :=
  PanZk.Zkvm.SemBookFacts.anchors_of_facts _ _ (by rw [strCheckFacts_eq]; decide +kernel)

set_option maxRecDepth 8000 in
/-- **Soundness of the string-body check.** On any heap, every run of the entry region
`str_check` on `(pos, len)` that ends with status `0` has bytes `pos .. pos + len` of the stream at
cell `streamBase` equal to the escaped form `esc v` of a UTF-8 string `v`; so (`Json.lean`,
`strBody_esc`) followed by a closing quote they read back as `v` and nothing else. -/
theorem strCheckBook_sound (mem : Heap) (sponge : SpongeRel) (rec : SRec)
    (hsem : BookSem strCheckBook mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    ∃ v, streamBytes mem streamBase rec.arg0.toNat rec.arg1.toNat = esc v ∧ Utf8 v ∧
      strBody (streamBytes mem streamBase rec.arg0.toNat rec.arg1.toNat ++ [34]) = some (v, []) := by
  have h := prove_sembook_sound strCheckBook 0 strCheckBook_anchors.1 sponge strContracts
    (by
      intro src hsrc
      change src ∈ [checkSrc, scanPartSrc strIds, scanFullSrc strIds, tableSrc strIds.table strScanStep] at hsrc
      rcases List.mem_cons.mp hsrc with h | h
      · rw [h]; exact check_satisfies sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact part_satisfies _ _ strIds_small _ strContracts_agrees sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact full_satisfies _ _ strIds_small _ strContracts_agrees sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact table_satisfies _ _ strIds_small.2.2 _ _ strContracts_agrees.2.2 sponge
      · exact absurd h List.not_mem_nil)
    mem rec hsem hentry hok
  rw [hcarry] at h
  have hent : strContracts 0 = strCheckEntry := by
    funext; simp [strContracts, textContracts, strIds]
  rw [hent] at h
  obtain ⟨_, v, hv, hu⟩ := h
  exact ⟨v, hv, hu, by rw [hv]; exact strBody_esc v []⟩

/-! ## 8. Emission -/

/-- Write `witnessed_call_str_check.sembook` into `outDir` and print each region's size. -/
def emitStrCheckBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook strCheckBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_str_check.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call_str_check.sembook (name={strCheckBook.name}, regions={strCheckBook.regions.length}, bytes={bytes.size})"
  for r in strCheckBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.Text

#assert_std_axioms PanZk.WitnessedCall.Text.strCheckBook_sound
  PanZk.WitnessedCall.Text.check_satisfies PanZk.WitnessedCall.Text.part_satisfies
  PanZk.WitnessedCall.Text.full_satisfies PanZk.WitnessedCall.Text.table_satisfies
  PanZk.WitnessedCall.Text.strCheckBook_anchors
  PanZk.WitnessedCall.Text.checkTableFor_ok PanZk.WitnessedCall.Text.checkTableOk_ok

import PanZk.WitnessedCall.TextRegions
import PanZk.WitnessedCall.ValueCommit
import PanZk.WitnessedCall.RequestLayout
import PanZk.WitnessedCall.Example
import PanZk.Zkvm.SemVmLinks
import Dsig.Emit.TurboShake

/-! # `PanZk.WitnessedCall.RequestRegions` — the request of a witnessed call checked against its template

One book checks the request of every call template and every choice of hidden lengths. The
request layout (`RequestLayout.lean`: the template's literal bytes at their positions, shown holes
among them, and the hidden runs with their positions and lengths) is public, so it is data in the
arena, and the proof states which layout it checked by a digest of it.

## The layout in the arena (`layoutCells`, from cell `lay`, `lay` even)

* `(tag, N)`, `(nl, nr)`: the format tag, the request length, the number of literal rows and runs.
* `M` (two cells) and `D` (two cells): the digest after the literal rows and the final digest
  (advice; `D` is where `req_check` returns its hash record).
* `nl` literal rows of two cells, `(c, e0) (e1, mm)`: stream cell `c` holds the literal bytes of
  `e0`, `e1` (little-endian) at the byte positions whose bit is set in `mm`.
* `nr` runs of six cells, `(pos, len) (state, kind) (c0, c1) (c2, c3) (s0, s1) (s2, s3)`: bytes
  `pos .. pos + len` of the stream run the scanner from `state` back to `state` (`0` a body hole:
  an escaped UTF-8 string; `14` a credential: a header value). `kind` `1` marks a committed hole:
  `c0 .. c3` are its commitment (zero otherwise) and the last two cells hold its salt, 32 bytes of
  advice, which no digest covers.

The digest is a chain of the book's one-block sponge (`hash8W`) over four-word blocks, from zero:
the header block `[tag, N, nl, nr]`, each literal row, each run's first four cells as two blocks
(`layoutBlocks`).

## Regions (ids chosen by the book, `ReqIds`)

* `req_check` on `(base, lay)`, carried `[tb]`: hashes the header, runs `req_lits` from the first
  row with the header's digest towards `M` and `req_runs` from `M` towards `D` (or requires `M = D`
  when there is no run), returns `lay + 4`, the hash record `D`.
* `req_lits` on `(q, r)`, carried `[base, h, d]`: one literal row per lane, the masked comparison
  with the stream cell, one sponge step, the next lane by `callW` while `1 < r`, `h = d` in the last.
* `req_runs` on `(q, r)`, carried `[base, tb, h, d]`: one run per lane through the scanner region;
  for a committed run (`kind ≠ 0`) the value commitment (`ValueCommit`: `val_commit` on the run
  with the salt at `q + 4`) under a guard, its four words compared with `c0 .. c3`; two sponge
  steps, as `req_lits`.
* `val_commit`, `val_commit_block` (`ValueCommit.lean`) at `ids.commit`, `ids.commit + 1`.

No region of the request is a chain anchored at row `0`, so a book may check any number of
requests; the table of the scanner is anchored once by the book's entry.

`checkC`: every status-`0` run of `req_check`, on any heap, gives `ReqChecked`: the rows and runs in
the arena hold of the stream, and `D` is the chain digest of the layout in the arena. With the
book's real sponge the digest is a function of the layout (`hashChain_real`), and
`request_of_checked`: when the layout in the arena is `layoutBlocks` of a template's layout, the
stream over the request's length is `requestBytes` of the template with its body rendered from
strings that agree with what the template shows of each hole (`HoleAgrees realPrimitives`: UTF-8,
the shown value where it shows one, a value whose escaped form opens the commitment with the salt
in the arena where it commits), and header-safe credentials. A verifier compares the public digest
with `chainDigest` of the layout it computes from the template and the lengths. -/

namespace PanZk.WitnessedCall.Text

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall

set_option autoImplicit false

/-! ## 1. Bytes, words and masks -/

/-- The literal byte at position `p`, if any. -/
def litAt (lits : List (Nat × Nat)) (p : Nat) : Option Nat :=
  (lits.find? fun q => q.1 == p).map (·.2)

/-- Eight bytes, little-endian. -/
def packN (bs : Nat → Nat) : Nat :=
  bs 0 + 256 * (bs 1 + 256 * (bs 2 + 256 * (bs 3 + 256 * (bs 4 + 256 * (bs 5 + 256 * (bs 6 +
    256 * bs 7))))))

def packW (bs : Nat → Nat) : BitVec 64 := BitVec.ofNat 64 (packN bs)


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



/-- Booleans as the bits of a number, the first the lowest. -/
def bitsOf : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsOf bs

theorem testBit_bitsOf : ∀ (bs : List Bool) (j : Nat), (bitsOf bs).testBit j = bs.getD j false
  | [], j => by simp [bitsOf]
  | b :: bs, 0 => by
    cases b <;> simp [bitsOf, Nat.testBit_zero] <;> omega
  | b :: bs, j + 1 => by
    rw [Nat.testBit_succ]
    have : (bitsOf (b :: bs)) / 2 = bitsOf bs := by cases b <;> simp [bitsOf] <;> omega
    rw [this, testBit_bitsOf bs j]
    rfl

theorem bitsOf_lt : ∀ bs : List Bool, bitsOf bs < 2 ^ bs.length
  | [] => by simp [bitsOf]
  | b :: bs => by
    have := bitsOf_lt bs
    simp only [bitsOf, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- The byte mask of the bits of `b`: byte `j` is `0xff` where bit `j` is set. -/
def maskWord (b : Nat) : BitVec 64 := packW fun j => if b.testBit j then 255 else 0

theorem byteOf_maskWord (b j : Nat) (hj : j < 8) :
    byteOf (maskWord b) j = if b.testBit j then 255 else 0 :=
  byteOf_packW _ (fun k _ => by split <;> omega) j hj

/-- The byte mask of a byte by word operations: its bits spread to the low bits of the bytes
(three shift-or-and steps), then times `255`. -/
def spreadBV (x : BitVec 64) : BitVec 64 :=
  let a := (x ||| (x <<< 28)) &&& 0x0000000F0000000F#64
  let b := (a ||| (a <<< 14)) &&& 0x0003000300030003#64
  let c := (b ||| (b <<< 7)) &&& 0x0101010101010101#64
  (c <<< 8) - c

/-- Checked on every byte. -/
theorem spreadBV_eq : ∀ b < 256, spreadBV (BitVec.ofNat 64 b) = maskWord b := by decide +kernel

/-- `spreadBV` in a region. -/
def spreadW (x : W .u64) : SemM (W .u64) := do
  let s1 ← shlW x 28
  let o1 ← orW x s1
  let k1 ← constW 0x0000000F0000000F#64
  let a ← andW o1 k1
  let s2 ← shlW a 14
  let o2 ← orW a s2
  let k2 ← constW 0x0003000300030003#64
  let b ← andW o2 k2
  let s3 ← shlW b 7
  let o3 ← orW b s3
  let k3 ← constW 0x0101010101010101#64
  let c ← andW o3 k3
  let c8 ← shlW c 8
  c8 -w c

theorem bwp_spreadW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g true n es (spreadW x) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧ V out.id = spreadBV (V x.id)) := by
  unfold spreadW
  refine (SemBWP.of_semWP (wp_shlW hx)).step ?_
  intro s1 n1 _ _ ⟨hn1, hs1, _, hs1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) hs1)).step ?_
  intro o1 n2 _ _ ⟨hn2, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k1 n3 _ _ ⟨hn3, hk1, _, hk1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hk1)).step ?_
  intro a n4 _ _ ⟨hn4, ha, _, hav⟩
  refine (SemBWP.of_semWP (wp_shlW ha)).step ?_
  intro s2 n5 _ _ ⟨hn5, hs2, _, hs2v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) hs2)).step ?_
  intro o2 n6 _ _ ⟨hn6, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k2 n7 _ _ ⟨hn7, hk2, _, hk2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hk2)).step ?_
  intro b n8 _ _ ⟨hn8, hb, _, hbv⟩
  refine (SemBWP.of_semWP (wp_shlW hb)).step ?_
  intro s3 n9 _ _ ⟨hn9, hs3, _, hs3v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) hs3)).step ?_
  intro o3 n10 _ _ ⟨hn10, ho3, _, ho3v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k3 n11 _ _ ⟨hn11, hk3, _, hk3v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hk3)).step ?_
  intro c n12 _ _ ⟨hn12, hc, _, hcv⟩
  refine (SemBWP.of_semWP (wp_shlW hc)).step ?_
  intro c8 n13 _ _ ⟨hn13, hc8, _, hc8v⟩
  refine (SemBWP.of_semWP (wp_subW hc8 (by omega))).weaken ?_
  intro out n14 _ _ ⟨hn14, hout, _, houtv⟩
  refine ⟨by omega, hout, ?_⟩
  rw [houtv, hc8v, hcv, ho3v, hs3v, hbv, ho2v, hs2v, hav, ho1v, hs1v, hk1v, hk2v, hk3v]
  rfl

/-- The four words of cells `q` and `q + 1`. -/
def quad (mem : Heap) (q : BitVec 64) : List (BitVec 64) :=
  [(mem q).1, (mem q).2, (mem (q + 1#64)).1, (mem (q + 1#64)).2]

/-! ## 2. Literal rows -/

/-- Row `[c, e0, e1, mm]` holds of the stream at `base`: every byte of cell `c` whose bit is set in
`mm` is the byte of `e0` (bytes `0 .. 8`) or `e1` (bytes `8 .. 16`) at that position. -/
def LitOk (mem : Heap) (base : BitVec 64) (row : List (BitVec 64)) : Prop :=
  ∀ j < 16, (row.getD 3 0#64).toNat.testBit j = true →
    streamByte mem (base + row.getD 0 0#64) j =
      byteOf (if j < 8 then row.getD 1 0#64 else row.getD 2 0#64) (j % 8)

/-- The literal row of stream cell `c`. -/
def litRow (lits : List (Nat × Nat)) (c : Nat) : List (BitVec 64) :=
  let e (j : Nat) := (litAt lits (16 * c + j)).getD 0
  [BitVec.ofNat 64 c, packW e, packW (fun j => e (8 + j)),
   BitVec.ofNat 64 (bitsOf ((List.range 16).map fun j => (litAt lits (16 * c + j)).isSome))]

/-- One row per stream cell holding a literal byte of the layout. -/
def litBlocks (ps : List RPiece) : List (List (BitVec 64)) :=
  let lits := litBytes 0 ps
  (lits.map (·.1 / 16)).eraseDups.map (litRow lits)

/-! ## 3. Runs -/

/-- A run `[pos, len, state, kind]` with commitment words `cw` and salt `salt` holds of the stream
at `base`: the scanner from `state` over bytes `pos .. pos + len` ends in `state`, and when `kind`
is not zero, `cw` are the four words of `valueCommitBytes salt` of those bytes. -/
def RunRowOk (mem : Heap) (base : BitVec 64) (row cw : List (BitVec 64)) (salt : Bytes) : Prop :=
  (row.getD 0 0#64).toNat < 2 ^ 60 ∧ (row.getD 1 0#64).toNat < 2 ^ 40 ∧ (row.getD 2 0#64).toNat < 16 ∧
    strScanRun (row.getD 2 0#64).toNat
      (streamBytes mem base (row.getD 0 0#64).toNat (row.getD 1 0#64).toNat) = (row.getD 2 0#64).toNat ∧
    (row.getD 3 0#64 ≠ 0#64 →
      cw = leWords4 (valueCommitBytes salt
        (streamBytes mem base (row.getD 0 0#64).toNat (row.getD 1 0#64).toNat)))

/-- The run at cell `a` holds of the stream at `base`: its first four cells, its salt in the next
two. -/
def RunOk (mem : Heap) (base a : BitVec 64) : Prop :=
  RunRowOk mem base (quad mem a) (quad mem (a + 2#64)) (streamBytes mem (a + 4#64) 0 32)

/-- Executable check for `RunRowOk`. -/
def checkRunRowOk (mem : Heap) (base : BitVec 64) (row cw : List (BitVec 64)) (salt : Bytes) : Bool :=
  decide ((row.getD 0 0#64).toNat < 2 ^ 60) &&
  decide ((row.getD 1 0#64).toNat < 2 ^ 40) &&
  decide ((row.getD 2 0#64).toNat < 16) &&
  decide (strScanRun (row.getD 2 0#64).toNat
    (streamBytes mem base (row.getD 0 0#64).toNat (row.getD 1 0#64).toNat) = (row.getD 2 0#64).toNat) &&
  (decide (row.getD 3 0#64 = 0#64) ||
    decide (cw = leWords4 (valueCommitBytes salt
      (streamBytes mem base (row.getD 0 0#64).toNat (row.getD 1 0#64).toNat))))

/-- Executable check for `RunOk`. -/
def checkRunOk (mem : Heap) (base a : BitVec 64) : Bool :=
  checkRunRowOk mem base (quad mem a) (quad mem (a + 2#64)) (streamBytes mem (a + 4#64) 0 32)

theorem checkRunOk_ok {mem : Heap} {base a : BitVec 64} (h : checkRunOk mem base a = true) :
    RunOk mem base a := by
  simp only [checkRunOk, checkRunRowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, hscan⟩, hcw⟩ := h
  refine ⟨h0, h1, h2, hscan, fun hne => ?_⟩
  rcases hcw with hz | heq
  · exact False.elim (hne hz)
  · exact heq

/-- `1` for a committed hole. -/
def kindOf (views : Nat → HoleView) (i : Nat) : Nat :=
  match views i with
  | .committed _ => 1
  | _ => 0

/-- The commitment of a committed hole as four words, zero for any other. -/
def commitOf (views : Nat → HoleView) (i : Nat) : List (BitVec 64) :=
  match views i with
  | .committed c => leWords4 c
  | _ => [0#64, 0#64, 0#64, 0#64]

/-- Each hidden run of a layout: its two blocks. -/
def runPairs (views : Nat → HoleView) (ps : List RPiece) : List (List (BitVec 64) × List (BitVec 64)) :=
  (offsets 0 ps).filterMap fun q => match q.2 with
    | .body i l => some ([BitVec.ofNat 64 q.1, BitVec.ofNat 64 l, 0#64, BitVec.ofNat 64 (kindOf views i)],
        commitOf views i)
    | .cred _ l => some ([BitVec.ofNat 64 q.1, BitVec.ofNat 64 l, 14#64, 0#64], [0#64, 0#64, 0#64, 0#64])
    | .lit _ => none

def pairBlocks (pr : List (BitVec 64) × List (BitVec 64)) : List (List (BitVec 64)) := [pr.1, pr.2]

/-! ## 4. The layout and its digest -/

/-- The format tag, the little-endian word of `wc/req/1`. -/
def layoutTag : BitVec 64 := BitVec.ofNat 64 (leNat (ascii "wc/req/1"))

/-- The blocks a layout's digest is the chain of. -/
def layoutBlocks (views : Nat → HoleView) (ps : List RPiece) : List (List (BitVec 64)) :=
  [layoutTag, BitVec.ofNat 64 (piecesLen ps), BitVec.ofNat 64 (litBlocks ps).length,
    BitVec.ofNat 64 (runPairs views ps).length] ::
    (litBlocks ps ++ (runPairs views ps).flatMap pairBlocks)

/-- The literal rows at cell `q`, two cells each. -/
def litBlocksAt (mem : Heap) : BitVec 64 → Nat → List (List (BitVec 64))
  | _, 0 => []
  | q, k + 1 => quad mem q :: litBlocksAt mem (q + 2#64) k

/-- The cells of `k` runs from cell `q`, six cells each. -/
def runCells : BitVec 64 → Nat → List (BitVec 64)
  | _, 0 => []
  | q, k + 1 => q :: runCells (q + 6#64) k

/-- The runs at cell `q`: each run's first four cells as two blocks. -/
def runPairsAt (mem : Heap) (q : BitVec 64) (k : Nat) : List (List (BitVec 64) × List (BitVec 64)) :=
  (runCells q k).map fun a => (quad mem a, quad mem (a + 2#64))

theorem runPairsAt_zero (mem : Heap) (q : BitVec 64) : runPairsAt mem q 0 = [] := rfl

theorem runPairsAt_succ (mem : Heap) (q : BitVec 64) (k : Nat) :
    runPairsAt mem q (k + 1) = (quad mem q, quad mem (q + 2#64)) :: runPairsAt mem (q + 6#64) k := rfl

/-- The layout in the arena at `lay`, read by its header. -/
def layoutBlocksAt (mem : Heap) (lay : BitVec 64) : List (List (BitVec 64)) :=
  let nl := (mem (lay + 1#64)).1.toNat
  let nr := (mem (lay + 1#64)).2.toNat
  quad mem lay :: (litBlocksAt mem (lay + 6#64) nl ++
    (runPairsAt mem (lay + 6#64 + BitVec.ofNat 64 (2 * nl)) nr).flatMap pairBlocks)

/-- One step of the book's one-block sponge: `out` is the four words it returns for `inp`. -/
def SpongeStep (sponge : SpongeRel) (inp out : List (BitVec 64)) : Prop :=
  out.length = 4 ∧ sponge (inp ++ out)

/-- Any 4-word compression function `f` satisfies `SpongeStep` under its functional sponge relation. -/
theorem spongeStep_of_fn (f : List (BitVec 64) → List (BitVec 64)) (inp : List (BitVec 64))
    (hinp : inp.length = 8) (hout : (f inp).length = 4) :
    SpongeStep (fun l => l.length = 12 → l.drop 8 = f (l.take 8)) inp (f inp) := by
  refine ⟨hout, fun _ => ?_⟩
  rw [← hinp, List.drop_left, List.take_left]

/-- A chain of sponge steps from `h` over the blocks, ending in `d`. -/
def HashChain (sponge : SpongeRel) : List (BitVec 64) → List (List (BitVec 64)) → List (BitVec 64) → Prop
  | h, [], d => h = d
  | h, b :: bs, d => ∃ g, SpongeStep sponge (h ++ b) g ∧ HashChain sponge g bs d

theorem hashChain_append (sponge : SpongeRel) :
    ∀ (h m d : List (BitVec 64)) (a b : List (List (BitVec 64))),
      HashChain sponge h a m → HashChain sponge m b d → HashChain sponge h (a ++ b) d
  | h, m, d, [], b, ha, hb => by simp only [HashChain] at ha; subst ha; exact hb
  | h, m, d, x :: a, b, ⟨g, hs, ha⟩, hb => ⟨g, hs, hashChain_append sponge g m d a b ha hb⟩

/-- The four words of the hash record at `p` (cells `p` and `p ^^^ 1`). -/
def digestAt (mem : Heap) (p : BitVec 64) : List (BitVec 64) :=
  [(mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2]

/-- What a run of `req_check` on `(base, lay)` establishes. -/
def ReqChecked (sponge : SpongeRel) (mem : Heap) (base lay : BitVec 64) : Prop :=
  let nl := (mem (lay + 1#64)).1.toNat
  let nr := (mem (lay + 1#64)).2.toNat
  1 ≤ nl ∧ nl < 2 ^ 60 ∧ nr < 2 ^ 60 ∧
    (∀ row ∈ litBlocksAt mem (lay + 6#64) nl, LitOk mem base row) ∧
    (∀ a ∈ runCells (lay + 6#64 + BitVec.ofNat 64 (2 * nl)) nr, RunOk mem base a) ∧
    HashChain sponge [0#64, 0#64, 0#64, 0#64] (layoutBlocksAt mem lay) (digestAt mem (lay + 4#64))

/-! ## 5. The regions -/

/-- The ids of the request regions and of the regions they call: the text regions, and the value
commitment at `commit` (`val_commit`) and `commit + 1` (`val_commit_block`). -/
structure ReqIds where
  text : TextIds
  check : Nat
  lits : Nat
  runs : Nat
  commit : Nat
  deriving DecidableEq, Repr

def ReqIds.Small (ids : ReqIds) : Prop :=
  ids.text.Small ∧ ids.check < 2 ^ 64 ∧ ids.lits < 2 ^ 64 ∧ ids.runs < 2 ^ 64 ∧ ids.commit + 1 < 2 ^ 64

/-- The chain's last step of a lane: the next lane of region `sid` on `(q', r - 1)` with carried
`pre ++ g ++ d` while `1 < r`; in the last lane the digest `g` is the claimed `d`. -/
def chainTailW (sid : Nat) (q' r : W .u64) (pre : List (W .u64))
    (g0 g1 g2 g3 d0 d1 d2 d3 : W .u64) : SemM Unit := do
  let one ← constW 1#64
  let more ← ltW one r
  let r1 ← subKW r 1#64
  let k ← constW (BitVec.ofNat 64 sid)
  let _ ← withGuard more (callW k q' r1 (pre ++ [g0, g1, g2, g3, d0, d1, d2, d3]))
  let t0 ← muxW more d0 g0
  requireEqW t0 d0
  let t1 ← muxW more d1 g1
  requireEqW t1 d1
  let t2 ← muxW more d2 g2
  requireEqW t2 d2
  let t3 ← muxW more d3 g3
  requireEqW t3 d3

/-- `req_lits` on `(q, r)`, carried `[base, h0 .. h3, d0 .. d3]`. -/
def litsProg (ids : ReqIds) : SemM (W .u64) := do
  let q ← arg0W
  let r ← arg1W
  let base ← carryInW 0
  let h0 ← carryInW 1
  let h1 ← carryInW 2
  let h2 ← carryInW 3
  let h3 ← carryInW 4
  let d0 ← carryInW 5
  let d1 ← carryInW 6
  let d2 ← carryInW 7
  let d3 ← carryInW 8
  let (c, e0) ← consReadW q.toConsPtr
  let q1 ← addKW q 1#64
  let (e1, mm) ← consReadW q1.toConsPtr
  let a ← addW base c
  let (s0, s1) ← consReadW a.toConsPtr
  let ff ← constW 0xff#64
  let lo8 ← andW mm ff
  let hi ← shrW mm 8
  let hi8 ← andW hi ff
  let m0 ← spreadW lo8
  let m1 ← spreadW hi8
  let x0 ← xorW s0 e0
  let y0 ← andW x0 m0
  let x1 ← xorW s1 e1
  let y1 ← andW x1 m1
  let o ← orW y0 y1
  let z ← constW 0#64
  requireEqW o z
  let g ← hash8W h0 h1 h2 h3 c e0 e1 mm
  let q2 ← addKW q 2#64
  chainTailW ids.lits q2 r [base] g.1 g.2.1 g.2.2.1 g.2.2.2 d0 d1 d2 d3
  pure z

/-- `req_runs` on `(q, r)`, carried `[base, tb, h0 .. h3, d0 .. d3]`. -/
def runsProg (ids : ReqIds) : SemM (W .u64) := do
  let q ← arg0W
  let r ← arg1W
  let base ← carryInW 0
  let tb ← carryInW 1
  let h0 ← carryInW 2
  let h1 ← carryInW 3
  let h2 ← carryInW 4
  let h3 ← carryInW 5
  let d0 ← carryInW 6
  let d1 ← carryInW 7
  let d2 ← carryInW 8
  let d3 ← carryInW 9
  let (pos, len) ← consReadW q.toConsPtr
  let q1 ← addKW q 1#64
  let (st, kind) ← consReadW q1.toConsPtr
  let q2 ← addKW q 2#64
  let (c0, c1) ← consReadW q2.toConsPtr
  let q3 ← addKW q 3#64
  let (c2, c3) ← consReadW q3.toConsPtr
  let lim ← constW (BitVec.ofNat 64 (2 ^ 60))
  requireLtW pos lim
  let lim40 ← constW (BitVec.ofNat 64 (2 ^ 40))
  requireLtW len lim40
  let c16 ← constW 16#64
  requireLtW st c16
  let z ← constW 0#64
  let cq ← shrW pos 4
  let p ← addW base cq
  let m15 ← constW 15#64
  let lo ← andW pos m15
  let pid ← constW (BitVec.ofNat 64 ids.text.part)
  let s' ← callW pid p len [tb, st, lo]
  requireEqW s' st
  let isK ← neZeroW kind
  let sp ← addKW q 4#64
  let cid ← constW (BitVec.ofNat 64 ids.commit)
  let hv ← withGuard isK (callW cid p len [lo, sp] >>= fun ret => hashReadW ret.toHashPtr)
  let t0 ← muxW isK hv.1 c0
  requireEqW t0 c0
  let t1 ← muxW isK hv.2.1 c1
  requireEqW t1 c1
  let t2 ← muxW isK hv.2.2.1 c2
  requireEqW t2 c2
  let t3 ← muxW isK hv.2.2.2 c3
  requireEqW t3 c3
  let g ← hash8W h0 h1 h2 h3 pos len st kind
  let k ← hash8W g.1 g.2.1 g.2.2.1 g.2.2.2 c0 c1 c2 c3
  let q6 ← addKW q 6#64
  chainTailW ids.runs q6 r [base, tb] k.1 k.2.1 k.2.2.1 k.2.2.2 d0 d1 d2 d3
  pure z

/-- `req_check` on `(base, lay)`, carried `[tb]`. -/
def checkProgR (ids : ReqIds) : SemM (W .u64) := do
  let base ← arg0W
  let lay ← arg1W
  let tb ← carryInW 0
  let z ← constW 0#64
  let (tag, n) ← consReadW lay.toConsPtr
  let l1 ← addKW lay 1#64
  let (nl, nr) ← consReadW l1.toConsPtr
  let l2 ← addKW lay 2#64
  let (m0, m1) ← consReadW l2.toConsPtr
  let l3 ← addKW lay 3#64
  let (m2, m3) ← consReadW l3.toConsPtr
  let l4 ← addKW lay 4#64
  let d ← hashReadW l4.toHashPtr
  let lim ← constW (BitVec.ofNat 64 (2 ^ 60))
  requireLtW z nl
  requireLtW nl lim
  requireLtW nr lim
  let h ← hash8W z z z z tag n nl nr
  let l6 ← addKW lay 6#64
  let lid ← constW (BitVec.ofNat 64 ids.lits)
  let _ ← callW lid l6 nl [base, h.1, h.2.1, h.2.2.1, h.2.2.2, m0, m1, m2, m3]
  let nl2 ← shlW nl 1
  let qr ← addW l6 nl2
  let nz ← neZeroW nr
  let rid ← constW (BitVec.ofNat 64 ids.runs)
  let _ ← withGuard nz (callW rid qr nr [base, tb, m0, m1, m2, m3, d.1, d.2.1, d.2.2.1, d.2.2.2])
  let t0 ← muxW nz d.1 m0
  requireEqW t0 d.1
  let t1 ← muxW nz d.2.1 m1
  requireEqW t1 d.2.1
  let t2 ← muxW nz d.2.2.1 m2
  requireEqW t2 d.2.2.1
  let t3 ← muxW nz d.2.2.2 m3
  requireEqW t3 d.2.2.2
  pure l4

def litsSrc (ids : ReqIds) : SemSrc := SemM.regionC ids.lits "req_lits" 1 9 (litsProg ids)
def runsSrc (ids : ReqIds) : SemSrc := SemM.regionC ids.runs "req_runs" 1 10 (runsProg ids)
def checkSrcR (ids : ReqIds) : SemSrc := SemM.regionC ids.check "req_check" 1 1 (checkProgR ids)

/-! ## 6. Contracts -/

def litsC (sponge : SpongeRel) : RegionContract
  | mem, q, r, [base, h0, h1, h2, h3, d0, d1, d2, d3], _ => 1 ≤ r.toNat →
    (∀ row ∈ litBlocksAt mem q r.toNat, LitOk mem base row) ∧
    HashChain sponge [h0, h1, h2, h3] (litBlocksAt mem q r.toNat) [d0, d1, d2, d3]
  | _, _, _, _, _ => True

def runsC (sponge : SpongeRel) : RegionContract
  | mem, q, r, [base, tb, h0, h1, h2, h3, d0, d1, d2, d3], _ => TableOk mem tb → 1 ≤ r.toNat →
    (∀ a ∈ runCells q r.toNat, RunOk mem base a) ∧
    HashChain sponge [h0, h1, h2, h3] ((runPairsAt mem q r.toNat).flatMap pairBlocks) [d0, d1, d2, d3]
  | _, _, _, _, _ => True

def checkC (sponge : SpongeRel) : RegionContract
  | mem, base, lay, [tb], ret => TableOk mem tb → ret = lay + 4#64 ∧ ReqChecked sponge mem base lay
  | _, _, _, _, _ => True

/-- A contract table agrees with the request regions and the text regions at their ids. -/
def ReqIds.Agrees (ids : ReqIds) (sponge : SpongeRel) (C : Nat → RegionContract) : Prop :=
  ids.text.Agrees C ∧ C ids.check = checkC sponge ∧ C ids.lits = litsC sponge ∧ C ids.runs = runsC sponge ∧
    C ids.commit = commitC ∧ C (ids.commit + 1) = commitBlockC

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

/-! ## 7. Region proofs -/

theorem litBlocksAt_length (mem : Heap) : ∀ (q : BitVec 64) (k : Nat), (litBlocksAt mem q k).length = k
  | _, 0 => rfl
  | q, k + 1 => by simp [litBlocksAt, litBlocksAt_length mem _ k]

theorem runCells_length : ∀ (q : BitVec 64) (k : Nat), (runCells q k).length = k
  | _, 0 => rfl
  | q, k + 1 => by simp [runCells, runCells_length _ k]

theorem runPairsAt_length (mem : Heap) (q : BitVec 64) (k : Nat) : (runPairsAt mem q k).length = k := by
  simp [runPairsAt, runCells_length]

theorem toNat_sub_one (r : BitVec 64) (h : 1 ≤ r.toNat) : (r - 1#64).toNat = r.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]; rfl

/-- The chain's last step, read through the callee's contract. -/
theorem bwp_chainTailW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {sid : Nat} (hsid : sid < 2 ^ 64) {q' r : W .u64} {pre : List (W .u64)}
    {g0 g1 g2 g3 d0 d1 d2 d3 : W .u64}
    (hq : q'.id < n) (hr : r.id < n) (hpre : ∀ w ∈ pre, w.id < n)
    (hg0 : g0.id < n) (hg1 : g1.id < n) (hg2 : g2.id < n) (hg3 : g3.id < n)
    (hd0 : d0.id < n) (hd1 : d1.id < n) (hd2 : d2.id < n) (hd3 : d3.id < n) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es
      (chainTailW sid q' r pre g0 g1 g2 g3 d0 d1 d2 d3)
      (fun _ n' _ => n ≤ n' ∧
        (1 < (V r.id).toNat → ∃ ret, C sid mem (V q'.id) (V r.id - 1#64)
            ((pre ++ [g0, g1, g2, g3, d0, d1, d2, d3]).map fun w => V w.id) ret) ∧
        (¬ 1 < (V r.id).toNat →
          [V g0.id, V g1.id, V g2.id, V g3.id] = [V d0.id, V d1.id, V d2.id, V d3.id])) := by
  unfold chainTailW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n1 es1 _ ⟨hn1, hone, _, honev⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro more n2 es2 _ ⟨hn2, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_subKW (by omega))).step ?_
  intro r1 n3 es3 _ ⟨hn3, hr1, _, hr1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n4 es4 _ ⟨hn4, hk, _, hkv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw
    · have := hpre w hw; omega
    all_goals (subst hw; omega)) ?_
  intro x n5 es5 hn5 _ hxT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t0 n6 es6 _ ⟨hn6, ht0, _, ht0v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n7 es7 _ ⟨hn7, _, hq0⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t1 n8 es8 _ ⟨hn8, ht1, _, ht1v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n9 es9 _ ⟨hn9, _, hq1⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t2 n10 es10 _ ⟨hn10, ht2, _, ht2v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n11 es11 _ ⟨hn11, _, hq2⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t3 n12 es12 _ ⟨hn12, ht3, _, ht3v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ n13 es13 _ ⟨hn13, _, hq3⟩
  have hmb : (V more.id).getLsbD 0 = decide (1 < (V r.id).toNat) := by
    rw [hmorev, maskOf_getLsbD_zero, honev]; rfl
  refine ⟨by omega, fun hm => ?_, fun hm => ?_⟩
  · have hb : (V more.id).getLsbD 0 = true := by rw [hmb]; simpa using hm
    have hc := hxT hb
    rw [hkv, toNat_id _ hsid, hr1v] at hc
    exact ⟨_, hc⟩
  · have hb : (V more.id).getLsbD 0 = false := by rw [hmb]; simpa using hm
    have e0 := hq0 rfl
    have e1 := hq1 rfl
    have e2 := hq2 rfl
    have e3 := hq3 rfl
    rw [ht0v, hb] at e0
    rw [ht1v, hb] at e1
    rw [ht2v, hb] at e2
    rw [ht3v, hb] at e3
    simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1 e2 e3
    rw [e0, e1, e2, e3]

/-- The masked comparison of a row with its stream cell gives `LitOk`. -/
theorem litOk_of_masked (mem : Heap) (base c e0 e1 mm : BitVec 64)
    (hz : (((mem (base + c)).1 ^^^ e0) &&& maskWord (mm.toNat % 256)) |||
      (((mem (base + c)).2 ^^^ e1) &&& maskWord (mm.toNat / 256 % 256)) = 0#64) :
    LitOk mem base [c, e0, e1, mm] := by
  rw [or_eq_zero_iff_and] at hz
  intro j hj hbit
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hbit ⊢
  rw [cellBytes mem (base + c) j hj]
  by_cases h8 : j < 8
  · simp only [h8, ↓reduceIte]
    apply byteOf_of_masked _ _ _ _ hz.1
    rw [byteOf_maskWord _ _ (by omega), Nat.mod_eq_of_lt h8]
    have : (mm.toNat % 2 ^ 8).testBit j = true := by
      rw [Nat.testBit_mod_two_pow, hbit]; simpa using h8
    simp [this]
  · simp only [h8, ↓reduceIte]
    apply byteOf_of_masked _ _ _ _ hz.2
    rw [byteOf_maskWord _ _ (by omega)]
    have hjj : j % 8 + 8 = j := by omega
    have : (mm.toNat / 2 ^ 8 % 2 ^ 8).testBit (j % 8) = true := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hjj, hbit]
      simp only [Bool.and_true, decide_eq_true_eq]; omega
    simp [this]

theorem byteOf_and_ff (x : BitVec 64) : ((x &&& 0xff#64).toNat) = x.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xff#64).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 8000 in
theorem lits_satisfies (book : SemBook) (ids : ReqIds) (hids : ids.Small) (sponge : SpongeRel)
    (C : BookContracts book) (hC : ids.Agrees sponge C) :
    RegionSatisfiesContract book sponge C (litsSrc ids) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ hv0 hv1 hvc
  obtain ⟨base, h0, h1, h2, h3, d0, d1, d2, d3, rfl⟩ :
      ∃ base h0 h1 h2 h3 d0 d1 d2 d3, cs = [base, h0, h1, h2, h3, d0, d1, d2, d3] := by
    match cs, hcs with
    | [a, b, c, d, e, f, g, h, i], _ => exact ⟨a, b, c, d, e, f, g, h, i, rfl⟩
  have hc0 : V 2 = base := hvc 0 (by decide)
  have hc1 : V 3 = h0 := hvc 1 (by decide)
  have hc2 : V 4 = h1 := hvc 2 (by decide)
  have hc3 : V 5 = h2 := hvc 3 (by decide)
  have hc4 : V 6 = h3 := hvc 4 (by decide)
  have hc5 : V 7 = d0 := hvc 5 (by decide)
  have hc6 : V 8 = d1 := hvc 6 (by decide)
  have hc7 : V 9 = d2 := hvc 7 (by decide)
  have hc8 : V 10 = d3 := hvc 8 (by decide)
  rw [hC.2.2.1]
  unfold litsProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro q n1 es1 _ ⟨rfl, rfl, _, _, hqv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro r n2 es2 _ ⟨rfl, rfl, _, _, hrv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro wb _ _ _ ⟨rfl, rfl, hwb, _, hwbv⟩
  refine (SemBWP.of_semWP (wp_carryInW 1 _ (by omega))).step ?_
  intro wh0 _ _ _ ⟨rfl, rfl, hwh0, _, hwh0v⟩
  refine (SemBWP.of_semWP (wp_carryInW 2 _ (by omega))).step ?_
  intro wh1 _ _ _ ⟨rfl, rfl, hwh1, _, hwh1v⟩
  refine (SemBWP.of_semWP (wp_carryInW 3 _ (by omega))).step ?_
  intro wh2 _ _ _ ⟨rfl, rfl, hwh2, _, hwh2v⟩
  refine (SemBWP.of_semWP (wp_carryInW 4 _ (by omega))).step ?_
  intro wh3 _ _ _ ⟨rfl, rfl, hwh3, _, hwh3v⟩
  refine (SemBWP.of_semWP (wp_carryInW 5 _ (by omega))).step ?_
  intro wd0 _ _ _ ⟨rfl, rfl, hwd0, _, hwd0v⟩
  refine (SemBWP.of_semWP (wp_carryInW 6 _ (by omega))).step ?_
  intro wd1 _ _ _ ⟨rfl, rfl, hwd1, _, hwd1v⟩
  refine (SemBWP.of_semWP (wp_carryInW 7 _ (by omega))).step ?_
  intro wd2 _ _ _ ⟨rfl, rfl, hwd2, _, hwd2v⟩
  refine (SemBWP.of_semWP (wp_carryInW 8 _ (by omega))).step ?_
  intro wd3 _ _ _ ⟨rfl, rfl, hwd3, _, hwd3v⟩
  rw [hv0] at hqv
  rw [hv1] at hrv
  refine (bwp_consReadW (p := q.toConsPtr) (by show q.id < _; omega)).step ?_
  intro ce n3 es3 _ ⟨hn3, hce1, hce2, hceT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q1 n4 es4 _ ⟨hn4, hq1, _, hq1v⟩
  refine (bwp_consReadW (p := q1.toConsPtr) (by exact hq1)).step ?_
  intro em n5 es5 _ ⟨hn5, hem1, hem2, hemT, _⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro a n6 es6 _ ⟨hn6, ha, _, hav⟩
  refine (bwp_consReadW (p := a.toConsPtr) (by exact ha)).step ?_
  intro sw n7 es7 _ ⟨hn7, hs1, hs2, hsT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ff n8 es8 _ ⟨hn8, hff, _, hffv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo8 n9 es9 _ ⟨hn9, hlo8, _, hlo8v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro hi n10 es10 _ ⟨hn10, hhi, _, hhiv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro hi8 n11 es11 _ ⟨hn11, hhi8, _, hhi8v⟩
  refine (bwp_spreadW (by omega)).step ?_
  intro m0 n12 es12 _ ⟨hn12, hm0, hm0v⟩
  refine (bwp_spreadW (by omega)).step ?_
  intro m1 n13 es13 _ ⟨hn13, hm1, hm1v⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro x0 n14 es14 _ ⟨hn14, hx0, _, hx0v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro y0 n15 es15 _ ⟨hn15, hy0, _, hy0v⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro x1 n16 es16 _ ⟨hn16, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro y1 n17 es17 _ ⟨hn17, hy1, _, hy1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o n18 es18 _ ⟨hn18, ho, _, hov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n19 es19 _ ⟨hn19, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n20 es20 _ ⟨hn20, _, hreq⟩
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro gg n21 es21 _ ⟨hn21, hg0, hg1, hg2, hg3, hgT⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q2 n22 es22 _ ⟨hn22, hq2, _, hq2v⟩
  refine (bwp_chainTailW hids.2.2.1 (by omega) (by omega)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro _ n23 es23 _ ⟨hn23, hmoreT, hlastT⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  show litsC sponge mem a0 a1 [base, h0, h1, h2, h3, d0, d1, d2, d3] _
  intro hr1
  have hceq := hceT rfl
  have hemq := hemT rfl
  have hsq := hsT rfl
  change V ce.1.id = (mem (V q.id)).1 ∧ V ce.2.id = (mem (V q.id)).2 at hceq
  change V em.1.id = (mem (V q1.id)).1 ∧ V em.2.id = (mem (V q1.id)).2 at hemq
  change V sw.1.id = (mem (V a.id)).1 ∧ V sw.2.id = (mem (V a.id)).2 at hsq
  rw [hq1v, hqv] at hemq
  rw [hqv] at hceq
  -- the masks
  have hlo8N : V lo8.id = BitVec.ofNat 64 ((V em.2.id).toNat % 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [hlo8v, hffv, byteOf_and_ff, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (V em.2.id).toNat % 256 < 2 ^ 64 by omega)]
  have hhi8N : V hi8.id = BitVec.ofNat 64 ((V em.2.id).toNat / 256 % 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [hhi8v, hffv, byteOf_and_ff, hhiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, show (2 : Nat) ^ UInt8.toNat 8 = 256 from rfl,
      Nat.mod_eq_of_lt (show (V em.2.id).toNat / 256 % 256 < 2 ^ 64 by omega)]
  have hM0 : V m0.id = maskWord ((V em.2.id).toNat % 256) := by
    rw [hm0v, hlo8N]; exact spreadBV_eq _ (Nat.mod_lt _ (by decide))
  have hM1 : V m1.id = maskWord ((V em.2.id).toNat / 256 % 256) := by
    rw [hm1v, hhi8N]; exact spreadBV_eq _ (Nat.mod_lt _ (by decide))
  have hrow : LitOk mem base (quad mem a0) := by
    have hz' := hreq rfl
    rw [hov, hy0v, hy1v, hx0v, hx1v, hM0, hM1, hzv, hsq.1, hsq.2, hav, hwbv, hc0] at hz'
    rw [hceq.1] at hz'
    have := litOk_of_masked mem base _ _ _ _ (by rw [hceq.2, hemq.1] at hz'; exact hz')
    simpa [quad, hceq.1, hemq.2] using this
  have hstep : SpongeStep sponge ([h0, h1, h2, h3] ++ quad mem a0)
      [V gg.1.id, V gg.2.1.id, V gg.2.2.1.id, V gg.2.2.2.id] := by
    have hsp := hgT rfl
    refine ⟨rfl, ?_⟩
    rw [hwh0v, hwh1v, hwh2v, hwh3v, hceq.1, hceq.2, hemq.1, hemq.2] at hsp
    simp only [show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl,
      show 2 + 3 = 5 from rfl, show 2 + 4 = 6 from rfl, hc1, hc2, hc3, hc4] at hsp
    simpa [quad] using hsp
  obtain ⟨k, hk⟩ : ∃ k, a1.toNat = k + 1 := ⟨a1.toNat - 1, by omega⟩
  rw [hk, litBlocksAt]
  by_cases hm : 1 < a1.toNat
  · obtain ⟨ret, hc⟩ := hmoreT (by rw [hrv]; exact hm)
    rw [hC.2.2.1] at hc
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc
    have hcall := hc (by rw [hrv, toNat_sub_one _ (by omega)]; omega)
    rw [hrv, toNat_sub_one _ (by omega), hk, Nat.add_sub_cancel, hq2v, hqv, hwbv, hwd0v, hwd1v, hwd2v,
      hwd3v] at hcall
    simp only [Nat.add_zero, show 2 + 5 = 7 from rfl, show 2 + 6 = 8 from rfl, show 2 + 7 = 9 from rfl,
      show 2 + 8 = 10 from rfl, hc0, hc5, hc6, hc7, hc8] at hcall
    refine ⟨?_, ⟨_, hstep, hcall.2⟩⟩
    intro row hrowm
    simp only [List.mem_cons] at hrowm
    rcases hrowm with rfl | hrowm
    · exact hrow
    · exact hcall.1 row hrowm
  · have hk0 : k = 0 := by omega
    subst hk0
    have hlast := hlastT (by rw [hrv]; exact hm)
    rw [hwd0v, hwd1v, hwd2v, hwd3v] at hlast
    simp only [show 2 + 5 = 7 from rfl, show 2 + 6 = 8 from rfl, show 2 + 7 = 9 from rfl,
      show 2 + 8 = 10 from rfl, hc5, hc6, hc7, hc8] at hlast
    refine ⟨?_, ⟨_, hstep, by simp only [litBlocksAt, HashChain]; exact hlast⟩⟩
    intro row hrowm
    simp only [litBlocksAt, List.mem_cons, List.not_mem_nil, or_false] at hrowm
    rw [hrowm]; exact hrow

theorem add_two_one (q : BitVec 64) : q + 2#64 + 1#64 = q + 3#64 := by
  rw [BitVec.add_assoc]; rfl

/-- A call under a guard whose returned hash record is read, through the callee's contract. -/
theorem bwp_guardCallHash {book : SemBook} {Contracts : BookContracts book} {mem : Heap}
    {sponge : SpongeRel} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {c : W .mask} {k a0 a1 : W .u64} {cs : List (W .u64)} {β : Type}
    {f : W .u64 × W .u64 × W .u64 × W .u64 → SemM β} {Goal : β → Nat → ESt → Prop}
    (hc : c.id < n) (hk : k.id < n) (ha0 : a0.id < n) (ha1 : a1.id < n) (hcs : ∀ w ∈ cs, w.id < n)
    (hf : ∀ h n' es', n < n' → h.1.id < n' → h.2.1.id < n' → h.2.2.1.id < n' → h.2.2.2.id < n' →
      ((V c.id).getLsbD 0 = true → ∃ ret,
        Contracts (V k.id).toNat mem (V a0.id) (V a1.id) (cs.map fun w => V w.id) ret ∧
        [V h.1.id, V h.2.1.id, V h.2.2.1.id, V h.2.2.2.id] =
          [(mem ret).1, (mem ret).2, (mem (ret ^^^ 1#64)).1, (mem (ret ^^^ 1#64)).2]) →
      SemBWP mem sponge (ContractCallOk Contracts mem) V g true n' es' (f h) Goal) :
    SemBWP mem sponge (ContractCallOk Contracts mem) V g true n es
      (withGuard c (callW k a0 a1 cs >>= fun ret => hashReadW ret.toHashPtr) >>= f) Goal := by
  refine bwp_withGuard_bind hc (fun g' n₀ es_g hn₀ hg' => ?_)
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => by have := hcs w hw; omega)).step ?_
  intro ret n1 es1 _ ⟨hn1, hret, hT, _⟩
  refine (bwp_hashReadW (p := ret.toHashPtr) hret).weaken ?_
  intro h n2 es2 _ ⟨hn2, h0, h1, h2, h3, hR, _⟩
  refine hf h n2 es2 (by omega) h0 h1 h2 h3 (fun hb => ?_)
  have hg : (true && (V c.id).getLsbD 0) = true := by rw [hb]; rfl
  obtain ⟨e0, e1, e2, e3⟩ := hR hg
  refine ⟨V ret.id, hT hg rfl, ?_⟩
  change V h.1.id = (mem (V ret.id)).1 at e0
  change V h.2.1.id = (mem (V ret.id)).2 at e1
  change V h.2.2.1.id = (mem (V ret.id ^^^ 1#64)).1 at e2
  change V h.2.2.2.id = (mem (V ret.id ^^^ 1#64)).2 at e3
  rw [e0, e1, e2, e3]

set_option maxRecDepth 8000 in
theorem runs_satisfies (book : SemBook) (ids : ReqIds) (hids : ids.Small) (sponge : SpongeRel)
    (C : BookContracts book) (hC : ids.Agrees sponge C) :
    RegionSatisfiesContract book sponge C (runsSrc ids) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ hv0 hv1 hvc
  obtain ⟨base, tb, h0, h1, h2, h3, d0, d1, d2, d3, rfl⟩ :
      ∃ base tb h0 h1 h2 h3 d0 d1 d2 d3, cs = [base, tb, h0, h1, h2, h3, d0, d1, d2, d3] := by
    match cs, hcs with
    | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩
  have hc0 : V 2 = base := hvc 0 (by decide)
  have hc1 : V 3 = tb := hvc 1 (by decide)
  have hc2 : V 4 = h0 := hvc 2 (by decide)
  have hc3 : V 5 = h1 := hvc 3 (by decide)
  have hc4 : V 6 = h2 := hvc 4 (by decide)
  have hc5 : V 7 = h3 := hvc 5 (by decide)
  have hc6 : V 8 = d0 := hvc 6 (by decide)
  have hc7 : V 9 = d1 := hvc 7 (by decide)
  have hc8 : V 10 = d2 := hvc 8 (by decide)
  have hc9 : V 11 = d3 := hvc 9 (by decide)
  rw [hC.2.2.2.1]
  unfold runsProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro q n1 es1 _ ⟨rfl, rfl, _, _, hqv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro r n2 es2 _ ⟨rfl, rfl, _, _, hrv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro wb _ _ _ ⟨rfl, rfl, hwb, _, hwbv⟩
  refine (SemBWP.of_semWP (wp_carryInW 1 _ (by omega))).step ?_
  intro wtb _ _ _ ⟨rfl, rfl, hwtb, _, hwtbv⟩
  refine (SemBWP.of_semWP (wp_carryInW 2 _ (by omega))).step ?_
  intro wh0 _ _ _ ⟨rfl, rfl, hwh0, _, hwh0v⟩
  refine (SemBWP.of_semWP (wp_carryInW 3 _ (by omega))).step ?_
  intro wh1 _ _ _ ⟨rfl, rfl, hwh1, _, hwh1v⟩
  refine (SemBWP.of_semWP (wp_carryInW 4 _ (by omega))).step ?_
  intro wh2 _ _ _ ⟨rfl, rfl, hwh2, _, hwh2v⟩
  refine (SemBWP.of_semWP (wp_carryInW 5 _ (by omega))).step ?_
  intro wh3 _ _ _ ⟨rfl, rfl, hwh3, _, hwh3v⟩
  refine (SemBWP.of_semWP (wp_carryInW 6 _ (by omega))).step ?_
  intro wd0 _ _ _ ⟨rfl, rfl, hwd0, _, hwd0v⟩
  refine (SemBWP.of_semWP (wp_carryInW 7 _ (by omega))).step ?_
  intro wd1 _ _ _ ⟨rfl, rfl, hwd1, _, hwd1v⟩
  refine (SemBWP.of_semWP (wp_carryInW 8 _ (by omega))).step ?_
  intro wd2 _ _ _ ⟨rfl, rfl, hwd2, _, hwd2v⟩
  refine (SemBWP.of_semWP (wp_carryInW 9 _ (by omega))).step ?_
  intro wd3 _ _ _ ⟨rfl, rfl, hwd3, _, hwd3v⟩
  rw [hv0] at hqv
  rw [hv1] at hrv
  refine (bwp_consReadW (p := q.toConsPtr) (by show q.id < _; omega)).step ?_
  intro pl n3 es3 _ ⟨hn3, hpl1, hpl2, hplT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q1 n4 es4 _ ⟨hn4, hq1, _, hq1v⟩
  refine (bwp_consReadW (p := q1.toConsPtr) (by exact hq1)).step ?_
  intro sk n5 es5 _ ⟨hn5, hsk1, hsk2, hskT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q2 n6 es6 _ ⟨hn6, hq2, _, hq2v⟩
  refine (bwp_consReadW (p := q2.toConsPtr) (by exact hq2)).step ?_
  intro ca n7 es7 _ ⟨hn7, hca1, hca2, hcaT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q3 n8 es8 _ ⟨hn8, hq3, _, hq3v⟩
  refine (bwp_consReadW (p := q3.toConsPtr) (by exact hq3)).step ?_
  intro cb n9 es9 _ ⟨hn9, hcb1, hcb2, hcbT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n10 es10 _ ⟨hn10, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n11 es11 _ ⟨hn11, _, hposlt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim40 n11' es11' _ ⟨hn11', hlim40, _, hlim40v⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n12 es12 _ ⟨hn12, _, hlenlt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c16 n13 es13 _ ⟨hn13, hc16, _, hc16v⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n14 es14 _ ⟨hn14, _, hstlt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n15 es15 _ ⟨hn15, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro cq n17 es17 _ ⟨hn17, hcq, _, hcqv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p n18 es18 _ ⟨hn18, hp, _, hpv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m15 n19 es19 _ ⟨hn19, hm15, _, hm15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n20 es20 _ ⟨hn20, hlo, _, hlov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pid n21 es21 _ ⟨hn21, hpid, _, hpidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega)).step ?_
  intro sret n22 es22 _ ⟨hn22, hs, hsT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n23 es23 _ ⟨hn23, _, hseq⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro isK n24 es24 _ ⟨hn24, hisK, _, hisKv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro sp n25 es25 _ ⟨hn25, hsp, _, hspv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n26 es26 _ ⟨hn26, hcid, _, hcidv⟩
  refine bwp_guardCallHash (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega) ?_
  intro hv n27 es27 hn27 hv0 hv1 hv2 hv3 hvT
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t0 n28 es28 _ ⟨hn28, ht0, _, ht0v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n29 es29 _ ⟨hn29, _, hq0⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t1 n30 es30 _ ⟨hn30, ht1, _, ht1v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n31 es31 _ ⟨hn31, _, hq1⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t2 n32 es32 _ ⟨hn32, ht2, _, ht2v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n33 es33 _ ⟨hn33, _, hq2⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t3 n34 es34 _ ⟨hn34, ht3, _, ht3v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n35 es35 _ ⟨hn35, _, hq3⟩
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro gg n36 es36 _ ⟨hn36, hg0, hg1, hg2, hg3, hgT⟩
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro kk n37 es37 _ ⟨hn37, hk0, hk1, hk2, hk3, hkT⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro q6 n38 es38 _ ⟨hn38, hq6, _, hq6v⟩
  refine (bwp_chainTailW hids.2.2.2.1 (by omega) (by omega)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro _ n39 es39 _ ⟨hn39, hmoreT, hlastT⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  show runsC sponge mem a0 a1 [base, tb, h0, h1, h2, h3, d0, d1, d2, d3] _
  intro htab hr1
  have hplq := hplT rfl
  have hskq := hskT rfl
  have hcaq := hcaT rfl
  have hcbq := hcbT rfl
  change V pl.1.id = (mem (V q.id)).1 ∧ V pl.2.id = (mem (V q.id)).2 at hplq
  change V sk.1.id = (mem (V q1.id)).1 ∧ V sk.2.id = (mem (V q1.id)).2 at hskq
  change V ca.1.id = (mem (V q2.id)).1 ∧ V ca.2.id = (mem (V q2.id)).2 at hcaq
  change V cb.1.id = (mem (V q3.id)).1 ∧ V cb.2.id = (mem (V q3.id)).2 at hcbq
  rw [hqv] at hplq
  rw [hq1v, hqv] at hskq
  rw [hq2v, hqv] at hcaq
  rw [hq3v, hqv, ← add_two_one] at hcbq
  have hpos : (V pl.1.id).toNat < 2 ^ 60 := by
    have := hposlt rfl; rw [hlimv] at this; simpa using this
  have hlen : (V pl.2.id).toNat < 2 ^ 40 := by
    have := hlenlt rfl; rw [hlim40v] at this; simpa using this
  have hst : (V sk.1.id).toNat < 16 := by
    have := hstlt rfl; rw [hc16v] at this; simpa using this
  -- the run through the scanner
  have hsC := hsT rfl rfl
  simp only [hpidv, toNat_id _ hids.1.1, hC.1.1, partC, List.map_cons, List.map_nil] at hsC
  have hloN : (V lo.id).toNat = (V pl.1.id).toNat % 16 := by
    rw [hlov, hm15v, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hpE : V p.id = base + BitVec.ofNat 64 ((V pl.1.id).toNat / 16) := by
    rw [hpv, hwbv, hc0, hcqv]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have htb' : TableOk mem (V wtb.id) := by rw [hwtbv, hc1]; exact htab
  have hsv := hsC strScanStep strScanStep_lt htb' hst (by rw [hloN]; omega) (by omega)
  rw [hloN, hpE, ← streamBytes_cell] at hsv
  have hrun : strScanRun (V sk.1.id).toNat (streamBytes mem base (V pl.1.id).toNat (V pl.2.id).toNat) =
      (V sk.1.id).toNat := by
    have heq := hseq rfl
    rw [hsv] at heq
    have := congrArg BitVec.toNat heq
    rw [toNat_scanRun strScanStep strScanStep_lt _ hst] at this
    exact this
  -- the commitment of a committed run
  have hcom : V sk.2.id ≠ 0#64 →
      [V ca.1.id, V ca.2.id, V cb.1.id, V cb.2.id] = leWords4 (valueCommitBytes
        (streamBytes mem (a0 + 4#64) 0 32) (streamBytes mem base (V pl.1.id).toNat (V pl.2.id).toNat)) := by
    intro hk
    have hb : (V isK.id).getLsbD 0 = true := by rw [hisKv, maskOf_getLsbD_zero]; simpa using hk
    obtain ⟨ret, hret, hwords⟩ := hvT hb
    rw [hcidv, toNat_id _ (by have := hids.2.2.2.2; omega), hC.2.2.2.2.1] at hret
    simp only [List.map_cons, List.map_nil] at hret
    rw [hspv, hqv] at hret
    have hcw := hret (by rw [hloN]; omega) (by omega)
    rw [hloN, hpE, ← streamBytes_cell] at hcw
    have e0 := hq0 rfl
    have e1 := hq1 rfl
    have e2 := hq2 rfl
    have e3 := hq3 rfl
    rw [ht0v, hb] at e0
    rw [ht1v, hb] at e1
    rw [ht2v, hb] at e2
    rw [ht3v, hb] at e3
    simp only [↓reduceIte] at e0 e1 e2 e3
    rw [← e0, ← e1, ← e2, ← e3, hwords]
    exact hcw
  have hrunOk : RunOk mem base a0 := by
    simp only [RunOk, RunRowOk, quad, List.getD_cons_zero, List.getD_cons_succ]
    rw [← hplq.1, ← hplq.2, ← hskq.1, ← hskq.2, ← hcaq.1, ← hcaq.2, ← hcbq.1, ← hcbq.2]
    exact ⟨hpos, hlen, hst, hrun, hcom⟩
  have hstep1 : SpongeStep sponge ([h0, h1, h2, h3] ++ quad mem a0)
      [V gg.1.id, V gg.2.1.id, V gg.2.2.1.id, V gg.2.2.2.id] := by
    have hsp := hgT rfl
    refine ⟨rfl, ?_⟩
    rw [hwh0v, hwh1v, hwh2v, hwh3v, hplq.1, hplq.2, hskq.1, hskq.2] at hsp
    simp only [show 2 + 2 = 4 from rfl, show 2 + 3 = 5 from rfl, show 2 + 4 = 6 from rfl,
      show 2 + 5 = 7 from rfl, hc2, hc3, hc4, hc5] at hsp
    simpa [quad] using hsp
  have hstep2 : SpongeStep sponge ([V gg.1.id, V gg.2.1.id, V gg.2.2.1.id, V gg.2.2.2.id] ++ quad mem (a0 + 2#64))
      [V kk.1.id, V kk.2.1.id, V kk.2.2.1.id, V kk.2.2.2.id] := by
    have hsp := hkT rfl
    refine ⟨rfl, ?_⟩
    rw [hcaq.1, hcaq.2, hcbq.1, hcbq.2] at hsp
    simpa [quad] using hsp
  obtain ⟨k, hk⟩ : ∃ k, a1.toNat = k + 1 := ⟨a1.toNat - 1, by omega⟩
  rw [hk, runPairsAt_succ]
  simp only [List.flatMap_cons, pairBlocks, List.cons_append, List.nil_append]
  by_cases hm : 1 < a1.toNat
  · obtain ⟨ret, hc⟩ := hmoreT (by rw [hrv]; exact hm)
    rw [hC.2.2.2.1] at hc
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc
    rw [hwbv, hwtbv, hc0, hc1] at hc
    have hcall := hc htab (by rw [hrv, toNat_sub_one _ (by omega)]; omega)
    rw [hrv, toNat_sub_one _ (by omega), hk, Nat.add_sub_cancel, hq6v, hqv, hwd0v, hwd1v, hwd2v,
      hwd3v] at hcall
    simp only [show 2 + 6 = 8 from rfl, show 2 + 7 = 9 from rfl, show 2 + 8 = 10 from rfl,
      show 2 + 9 = 11 from rfl, hc6, hc7, hc8, hc9] at hcall
    refine ⟨?_, ⟨_, hstep1, _, hstep2, hcall.2⟩⟩
    intro a ham
    simp only [runCells, List.mem_cons] at ham
    rcases ham with rfl | ham
    · exact hrunOk
    · exact hcall.1 a ham
  · have hk0 : k = 0 := by omega
    subst hk0
    have hlast := hlastT (by rw [hrv]; exact hm)
    rw [hwd0v, hwd1v, hwd2v, hwd3v] at hlast
    simp only [show 2 + 6 = 8 from rfl, show 2 + 7 = 9 from rfl, show 2 + 8 = 10 from rfl,
      show 2 + 9 = 11 from rfl, hc6, hc7, hc8, hc9] at hlast
    refine ⟨?_, ⟨_, hstep1, _, hstep2, by simp only [runPairsAt_zero, List.flatMap_nil, HashChain]; exact hlast⟩⟩
    intro a ham
    simp only [runCells, List.mem_cons, List.not_mem_nil, or_false] at ham
    rw [ham]; exact hrunOk

set_option maxRecDepth 8000 in
theorem check_satisfiesR (book : SemBook) (ids : ReqIds) (hids : ids.Small) (sponge : SpongeRel)
    (C : BookContracts book) (hC : ids.Agrees sponge C) :
    RegionSatisfiesContract book sponge C (checkSrcR ids) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ hv0 hv1 hvc
  obtain ⟨tb, rfl⟩ : ∃ tb, cs = [tb] := by
    match cs, hcs with
    | [tb], _ => exact ⟨tb, rfl⟩
  have hc0 : V 2 = tb := hvc 0 (by decide)
  rw [hC.2.1]
  unfold checkProgR
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro bw n1 es1 _ ⟨rfl, rfl, _, _, hbv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro lw n2 es2 _ ⟨rfl, rfl, _, _, hlv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro wtb _ _ _ ⟨rfl, rfl, hwtb, _, hwtbv⟩
  rw [hv0] at hbv
  rw [hv1] at hlv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n3 es3 _ ⟨hn3, hz, _, hzv⟩
  refine (bwp_consReadW (p := lw.toConsPtr) (by show lw.id < _; omega)).step ?_
  intro tn n4 es4 _ ⟨hn4, htn1, htn2, htnT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro l1 n5 es5 _ ⟨hn5, hl1, _, hl1v⟩
  refine (bwp_consReadW (p := l1.toConsPtr) (by exact hl1)).step ?_
  intro cnt n6 es6 _ ⟨hn6, hcnt1, hcnt2, hcntT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro l2 n7 es7 _ ⟨hn7, hl2, _, hl2v⟩
  refine (bwp_consReadW (p := l2.toConsPtr) (by exact hl2)).step ?_
  intro ma n8 es8 _ ⟨hn8, hma1, hma2, hmaT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro l3 n9 es9 _ ⟨hn9, hl3, _, hl3v⟩
  refine (bwp_consReadW (p := l3.toConsPtr) (by exact hl3)).step ?_
  intro mb n10 es10 _ ⟨hn10, hmb1, hmb2, hmbT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro l4 n11 es11 _ ⟨hn11, hl4, _, hl4v⟩
  refine (bwp_hashReadW (p := l4.toHashPtr) (by exact hl4)).step ?_
  intro dd n12 es12 _ ⟨hn12, hd0, hd1, hd2, hd3, hdT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n13 es13 _ ⟨hn13, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n14 es14 _ ⟨hn14, _, hnl1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n15 es15 _ ⟨hn15, _, hnllt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n16 es16 _ ⟨hn16, _, hnrlt⟩
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro hh n17 es17 _ ⟨hn17, hh0, hh1, hh2, hh3, hhT⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro l6 n18 es18 _ ⟨hn18, hl6, _, hl6v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lid n19 es19 _ ⟨hn19, hlid, _, hlidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).step ?_
  intro lret n20 es20 _ ⟨hn20, _, hlT, _⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro nl2 n21 es21 _ ⟨hn21, hnl2, _, hnl2v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro qr n22 es22 _ ⟨hn22, hqr, _, hqrv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro nz n23 es23 _ ⟨hn23, hnz, _, hnzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro rid n24 es24 _ ⟨hn24, hrid, _, hridv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) ?_
  intro rret n25 es25 hn25 _ hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t0 n26 es26 _ ⟨hn26, ht0, _, ht0v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n27 es27 _ ⟨hn27, _, hq0⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t1 n28 es28 _ ⟨hn28, ht1, _, ht1v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n29 es29 _ ⟨hn29, _, hq1⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t2 n30 es30 _ ⟨hn30, ht2, _, ht2v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n31 es31 _ ⟨hn31, _, hq2⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t3 n32 es32 _ ⟨hn32, ht3, _, ht3v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n33 es33 _ ⟨hn33, _, hq3⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  show checkC sponge mem a0 a1 [tb] _
  intro htab
  refine ⟨by rw [hl4v, hlv], ?_⟩
  have htnq := htnT rfl
  have hcntq := hcntT rfl
  have hmaq := hmaT rfl
  have hmbq := hmbT rfl
  have hdq := hdT rfl
  change V tn.1.id = (mem (V lw.id)).1 ∧ V tn.2.id = (mem (V lw.id)).2 at htnq
  change V cnt.1.id = (mem (V l1.id)).1 ∧ V cnt.2.id = (mem (V l1.id)).2 at hcntq
  change V ma.1.id = (mem (V l2.id)).1 ∧ V ma.2.id = (mem (V l2.id)).2 at hmaq
  change V mb.1.id = (mem (V l3.id)).1 ∧ V mb.2.id = (mem (V l3.id)).2 at hmbq
  change V dd.1.id = (mem (V l4.id)).1 ∧ V dd.2.1.id = (mem (V l4.id)).2 ∧
    V dd.2.2.1.id = (mem (V l4.id ^^^ 1#64)).1 ∧ V dd.2.2.2.id = (mem (V l4.id ^^^ 1#64)).2 at hdq
  rw [hlv] at htnq
  rw [hl1v, hlv] at hcntq
  rw [hl2v, hlv] at hmaq
  rw [hl3v, hlv] at hmbq
  rw [hl4v, hlv] at hdq
  have hnl1' : 1 ≤ (V cnt.1.id).toNat := by
    have := hnl1 rfl; rw [hzv] at this; simp at this; omega
  have hnl' : (V cnt.1.id).toNat < 2 ^ 60 := by
    have := hnllt rfl; rw [hlimv] at this; simpa using this
  have hnr' : (V cnt.2.id).toNat < 2 ^ 60 := by
    have := hnrlt rfl; rw [hlimv] at this; simpa using this
  -- the literal rows
  have hlC := hlT rfl rfl
  simp only [hlidv, toNat_id _ hids.2.2.1, hC.2.2.1, litsC, List.map_cons, List.map_nil] at hlC
  have hl := hlC hnl1'
  rw [hl6v, hlv, hbv] at hl
  -- the header step
  have hstep0 : SpongeStep sponge ([0#64, 0#64, 0#64, 0#64] ++ quad mem a1)
      [V hh.1.id, V hh.2.1.id, V hh.2.2.1.id, V hh.2.2.2.id] := by
    have hsp := hhT rfl
    refine ⟨rfl, ?_⟩
    rw [hzv, htnq.1, htnq.2, hcntq.1, hcntq.2] at hsp
    simpa [quad] using hsp
  have hqrE : V qr.id = a1 + 6#64 + BitVec.ofNat 64 (2 * (V cnt.1.id).toNat) := by
    rw [hqrv, hl6v, hlv, hnl2v]
    congr 1
  have hD : [V dd.1.id, V dd.2.1.id, V dd.2.2.1.id, V dd.2.2.2.id] = digestAt mem (a1 + 4#64) := by
    simp only [digestAt, hdq.1, hdq.2.1, hdq.2.2.1, hdq.2.2.2]
  have hruns : (∀ a ∈ runCells (a1 + 6#64 + BitVec.ofNat 64 (2 * (V cnt.1.id).toNat))
        (V cnt.2.id).toNat, RunOk mem a0 a) ∧
      HashChain sponge [V ma.1.id, V ma.2.id, V mb.1.id, V mb.2.id]
        ((runPairsAt mem (a1 + 6#64 + BitVec.ofNat 64 (2 * (V cnt.1.id).toNat)) (V cnt.2.id).toNat).flatMap
          pairBlocks) [V dd.1.id, V dd.2.1.id, V dd.2.2.1.id, V dd.2.2.2.id] := by
    by_cases hnr0 : (V cnt.2.id).toNat = 0
    · have hz' : V cnt.2.id = 0#64 := BitVec.eq_of_toNat_eq (by rw [hnr0]; rfl)
      have hb : (V nz.id).getLsbD 0 = false := by rw [hnzv, maskOf_getLsbD_zero]; simp [hz']
      have e0 := hq0 rfl
      have e1 := hq1 rfl
      have e2 := hq2 rfl
      have e3 := hq3 rfl
      rw [ht0v, hb] at e0
      rw [ht1v, hb] at e1
      rw [ht2v, hb] at e2
      rw [ht3v, hb] at e3
      simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1 e2 e3
      rw [hnr0]
      refine ⟨fun a h => by simp [runCells] at h, ?_⟩
      simp only [runPairsAt_zero, List.flatMap_nil, HashChain, e0, e1, e2, e3]
    · have hz' : V cnt.2.id ≠ 0#64 := fun h => hnr0 (by rw [h]; rfl)
      have hb : (V nz.id).getLsbD 0 = true := by rw [hnzv, maskOf_getLsbD_zero]; simp [hz']
      have hrC := hrT hb
      simp only [hridv, toNat_id _ hids.2.2.2.1, hC.2.2.2.1, runsC, List.map_cons, List.map_nil] at hrC
      rw [hqrE, hwtbv, hc0, hbv] at hrC
      exact hrC htab (by omega)
  have e1 : (mem (a1 + 1#64)).1 = V cnt.1.id := hcntq.1.symm
  have e2 : (mem (a1 + 1#64)).2 = V cnt.2.id := hcntq.2.symm
  simp only [ReqChecked, layoutBlocksAt, e1, e2]
  rw [← hD]
  exact ⟨hnl1', hnl', hnr', hl.1, hruns.1, _, hstep0, hashChain_append sponge _ _ _ _ _ hl.2 hruns.2⟩

/-! ## 8. The request book -/

/-- The ids of `reqBook`: the entry `0`, the text regions `1 .. 3`, the request regions `4 .. 6`,
the value commitment `7, 8`. -/
def reqIds : ReqIds := { text := strIds, check := 4, lits := 5, runs := 6, commit := 7 }

theorem reqIds_small : reqIds.Small := ⟨strIds_small, by decide, by decide, by decide, by decide⟩

/-- `req_main` (0, entry) on `(base, lay)`: anchors the scanner's table at cell `0` and checks the
request; returns the hash record of the layout's digest. -/
def mainProg : SemM (W .u64) := do
  let base ← arg0W
  let lay ← arg1W
  let z ← constW 0#64
  let _ ← callRow0W reqIds.text.table z z [z]
  let cid ← constW (BitVec.ofNat 64 reqIds.check)
  callW cid base lay [z]

def mainSrc : SemSrc := SemM.region 0 "req_main" 1 mainProg

/-- The request book: one book for every call template and every choice of hidden lengths. -/
def reqBook : SemBook :=
  { name := "witnessed_call_request", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [mainSrc, scanPartSrc strIds, scanFullSrc strIds, tableSrc strIds.table strScanStep,
      checkSrcR reqIds, litsSrc reqIds, runsSrc reqIds, commitSrc 7, commitBlockSrc 8] }

def mainC (sponge : SpongeRel) : RegionContract
  | mem, base, lay, [], ret => ret = lay + 4#64 ∧ ReqChecked sponge mem base lay
  | _, _, _, _, _ => True

def reqContracts (sponge : SpongeRel) : BookContracts reqBook :=
  textContracts strIds fun k => if k = 0 then mainC sponge else if k = 4 then checkC sponge
    else if k = 5 then litsC sponge else if k = 6 then runsC sponge else if k = 7 then commitC
    else if k = 8 then commitBlockC else fun _ _ _ _ _ => True

theorem reqContracts_agrees (sponge : SpongeRel) : reqIds.Agrees sponge (reqContracts sponge) := by
  refine ⟨textContracts_agrees _ _ (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [reqContracts, textContracts, reqIds, strIds]

theorem reqContracts_main (sponge : SpongeRel) : reqContracts sponge 0 = mainC sponge := by
  simp [reqContracts, textContracts, strIds]

theorem main_satisfies (sponge : SpongeRel) :
    RegionSatisfiesContract reqBook sponge (reqContracts sponge) mainSrc := by
  unfold mainSrc
  refine regionSatisfiesContract_of_bwp0 reqBook sponge _ 0 "req_main" 1 mainProg ?_
  intro mem a0 a1 V es₁ hv0 hv1
  rw [reqContracts_main]
  unfold mainProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro bw n1 es1 _ ⟨hn1e, _, _, _, hbv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro lw n2 es2 _ ⟨hn2e, _, _, _, hlv⟩
  rw [hv0] at hbv
  rw [hv1] at hlv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n3 es3 _ ⟨hn3, hz, _, hzv⟩
  refine (bwp_callRow0W (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).step ?_
  intro _ n4 es4 _ ⟨hn4, _, htT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n5 es5 _ ⟨hn5, hcid, _, hcidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; omega)).weaken ?_
  intro ret n6 es6 _ ⟨hn6, _, hcT, _⟩
  show mainC sponge mem a0 a1 [] _
  have htabC := htT rfl rfl
  have hk3 : (BitVec.ofNat 64 reqIds.text.table).toNat = reqIds.text.table := by decide
  rw [hk3, (reqContracts_agrees sponge).1.2.2] at htabC
  simp only [List.map_cons, List.map_nil, hzv] at htabC
  have htab : TableOk mem 0#64 := fun v hv => htabC (by decide) v (Nat.zero_le _) hv
  have hc := hcT rfl rfl
  simp only [hcidv, toNat_id _ reqIds_small.2.1, (reqContracts_agrees sponge).2.1, checkC,
    List.map_cons, List.map_nil, hzv, hbv, hlv] at hc
  exact hc htab

-- The facts of `reqBook`'s regions, each checked by the kernel over its own region.
book_facts reqFacts := reqBook

/-- The book passes the anchor gate and makes one row-0 call a target, decided over its regions'
facts (`SemBookFacts.anchors_of_facts`), which compile no region. -/
theorem reqBook_anchors : checkBookAnchors reqBook 0 = true ∧ row0Once reqBook 0 = true :=
  PanZk.Zkvm.SemBookFacts.anchors_of_facts _ _ (by rw [reqFacts_eq]; decide +kernel)

set_option maxRecDepth 8000 in
/-- **Soundness of the request book.** On any heap, every run of the entry `req_main` on
`(base, lay)` that ends with status `0` returns the hash record at `lay + 4` and establishes
`ReqChecked`: the layout's literal rows and runs in the arena hold of the stream at `base`, and the
record holds the chain digest of that layout. `hsp`, that the sponge answers 25-word queries with
`Keccak-p[1600, 12]` (the value commitment's blocks), is the relation
`SemVmLinkChecks.trace_sound_real` gives a trace of a `turboShake12` book. -/
theorem reqBook_checked (mem : Heap) (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io)
    (rec : SRec) (hsem : BookSem reqBook mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hst : rec.status = 0#64) :
    rec.ret = rec.arg1 + 4#64 ∧ ReqChecked sponge mem rec.arg0 rec.arg1 := by
  have h := prove_sembook_sound reqBook 0 reqBook_anchors.1 sponge (reqContracts sponge)
    (by
      intro src hsrc
      have hA := reqContracts_agrees sponge
      change src ∈ [mainSrc, scanPartSrc strIds, scanFullSrc strIds, tableSrc strIds.table strScanStep,
        checkSrcR reqIds, litsSrc reqIds, runsSrc reqIds, commitSrc 7, commitBlockSrc 8] at hsrc
      rcases List.mem_cons.mp hsrc with h | h
      · rw [h]; exact main_satisfies sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact part_satisfies _ _ strIds_small _ hA.1 sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact full_satisfies _ _ strIds_small _ hA.1 sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact table_satisfies _ _ strIds_small.2.2 _ _ hA.1.2.2 sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact check_satisfiesR _ _ reqIds_small sponge _ hA
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact lits_satisfies _ _ reqIds_small sponge _ hA
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact runs_satisfies _ _ reqIds_small sponge _ hA
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact commit_satisfies _ 7 (by decide) _ hA.2.2.2.2.1 hA.2.2.2.2.2 sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact commitBlock_satisfies _ 8 (by decide) _ hA.2.2.2.2.2 sponge hsp
      · exact absurd h List.not_mem_nil)
    mem rec hsem hentry hst
  rw [hcarry, reqContracts_main] at h
  exact h

/-! ## 9. What a checked layout says about the request -/

/-- What a layout needs for its checks to determine the request: literal bytes below `256`, a
short request, each hole and credential used once, and counts that fit the header (decided on the
public layout). The literal positions of every layout are distinct (`litBytes_nodup`). -/
def LayoutOk (ps : List RPiece) : Prop :=
  (∀ q ∈ litBytes 0 ps, q.2 < 256) ∧ piecesLen ps < 2 ^ 60 ∧
    (bodyIdx ps).Nodup ∧ (credIdx ps).Nodup ∧ (litBlocks ps).length < 2 ^ 60 ∧
    (offsets 0 ps).length < 2 ^ 60

instance (ps : List RPiece) : Decidable (LayoutOk ps) := by unfold LayoutOk; infer_instance

/-- **The literal rows of a layout cover its literal bytes.** -/
theorem lits_of_rows (mem : Heap) (base : BitVec 64) (ps : List RPiece)
    (hnd : ((litBytes 0 ps).map (·.1)).Nodup) (hlt : ∀ q ∈ litBytes 0 ps, q.2 < 256)
    (hrows : ∀ row ∈ litBlocks ps, LitOk mem base row) :
    ∀ q ∈ litBytes 0 ps, streamByte mem base q.1 = q.2 := by
  intro ⟨p, x⟩ hq
  have hat := litAt_of_mem p x _ hnd hq
  have hrow := hrows (litRow (litBytes 0 ps) (p / 16)) (by
    simp only [litBlocks, List.mem_map]
    exact ⟨p / 16, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(p, x), hq, rfl⟩), rfl⟩)
  have hp : 16 * (p / 16) + p % 16 = p := by omega
  have hj : p % 16 < 16 := Nat.mod_lt _ (by decide)
  have hbl := bitsOf_lt ((List.range 16).map fun j => (litAt (litBytes 0 ps) (16 * (p / 16) + j)).isSome)
  simp only [List.length_map, List.length_range] at hbl
  have hbit : ((litRow (litBytes 0 ps) (p / 16)).getD 3 0#64).toNat.testBit (p % 16) = true := by
    simp only [litRow, List.getD_cons_succ, List.getD_cons_zero]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), testBit_bitsOf]
    simp [List.getD_eq_getElem?_getD, hj, hp, hat]
  have hb := hrow (p % 16) hj hbit
  simp only [litRow, List.getD_cons_succ, List.getD_cons_zero] at hb
  rw [← streamByte_shift, hp] at hb
  show streamByte mem base p = x
  rw [hb]
  have he : ∀ j, (litAt (litBytes 0 ps) (16 * (p / 16) + j)).getD 0 < 256 := fun j => litAt_lt _ hlt _
  by_cases h8 : p % 16 < 8
  · simp only [h8, ↓reduceIte]
    rw [byteOf_packW _ (fun k _ => he k) _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt h8, hp, hat]
    rfl
  · simp only [h8, ↓reduceIte]
    rw [byteOf_packW _ (fun k _ => he (8 + k)) _ (Nat.mod_lt _ (by decide))]
    have : 8 + p % 16 % 8 = p % 16 := by omega
    rw [this, hp, hat]
    rfl

/-- Each run of a template's layout is the run at some cell of the arena's layout. -/
theorem run_of_pair (mem : Heap) (base q : BitVec 64) (k : Nat) (views : Nat → HoleView) (ps : List RPiece)
    (hR : runPairsAt mem q k = runPairs views ps) (hruns : ∀ a ∈ runCells q k, RunOk mem base a)
    (pr : List (BitVec 64) × List (BitVec 64)) (hpr : pr ∈ runPairs views ps) :
    ∃ a, quad mem a = pr.1 ∧ quad mem (a + 2#64) = pr.2 ∧
      RunRowOk mem base pr.1 pr.2 (streamBytes mem (a + 4#64) 0 32) := by
  rw [← hR] at hpr
  simp only [runPairsAt, List.mem_map] at hpr
  obtain ⟨a, ha, rfl⟩ := hpr
  exact ⟨a, rfl, rfl, hruns a ha⟩

/-- **The runs of a layout are the scanned runs**, and the run of a committed hole opens its
commitment with the salt beside it in the arena. -/
theorem runs_of_pairs (mem : Heap) (base q : BitVec 64) (k : Nat) (views : Nat → HoleView)
    (ps : List RPiece) (hlen : piecesLen ps < 2 ^ 60) (hR : runPairsAt mem q k = runPairs views ps)
    (hruns : ∀ a ∈ runCells q k, RunOk mem base a) :
    (∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → strScanRun 0 (streamBytes mem base o l) = 0) ∧
    (∀ o i l, (o, RPiece.cred i l) ∈ offsets 0 ps → strScanRun 14 (streamBytes mem base o l) = 14) ∧
    (∀ o i l c, (o, RPiece.body i l) ∈ offsets 0 ps → views i = .committed c →
      ∃ salt : Bytes, salt.length = 32 ∧ leWords4 c = leWords4 (valueCommitBytes salt (streamBytes mem base o l))) := by
  refine ⟨fun o i l h => ?_, fun o i l h => ?_, fun o i l c h hc => ?_⟩
  · have hb := offsets_bound ps 0 _ h
    simp only [RPiece.len] at hb
    obtain ⟨_, _, _, hok⟩ := run_of_pair mem base q k views ps hR hruns _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
    have := hok.2.2.2.1
    simp only [List.getD_cons_zero, List.getD_cons_succ, toNat_id o (by omega), toNat_id l (by omega)] at this
    exact this
  · have hb := offsets_bound ps 0 _ h
    simp only [RPiece.len] at hb
    obtain ⟨_, _, _, hok⟩ := run_of_pair mem base q k views ps hR hruns _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
    have := hok.2.2.2.1
    simp only [List.getD_cons_zero, List.getD_cons_succ, toNat_id o (by omega), toNat_id l (by omega)] at this
    exact this
  · have hb := offsets_bound ps 0 _ h
    simp only [RPiece.len] at hb
    obtain ⟨a, _, _, hok⟩ := run_of_pair mem base q k views ps hR hruns _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
    have hcm := hok.2.2.2.2
    simp only [List.getD_cons_zero, List.getD_cons_succ, toNat_id o (by omega), toNat_id l (by omega)] at hcm
    refine ⟨streamBytes mem (a + 4#64) 0 32, streamBytes_length _ _ _ _, ?_⟩
    have hk : BitVec.ofNat 64 (kindOf views i) ≠ 0#64 := by simp [kindOf, hc]
    have := hcm hk
    simpa [commitOf, hc] using this

/-! ### Commitments as words -/

theorem leBytes_mod (k : Nat) : ∀ n, leBytes k (n % 256 ^ k) = leBytes k n := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    simp only [leBytes]
    rw [Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem leBytes_leNat : ∀ b : Bytes, ByteRange b → leBytes b.length (leNat b) = b
  | [], _ => rfl
  | x :: b, h => by
    have hx : x < 256 := h x (by simp)
    have ih := leBytes_leNat b (fun y hy => h y (by simp [hy]))
    unfold leNat at ih
    simp only [List.length_cons, leBytes, leNat, List.foldr_cons]
    rw [show (x + 256 * List.foldr (fun x acc => x + 256 * acc) 0 b) / 256 =
      List.foldr (fun x acc => x + 256 * acc) 0 b by omega, ih]
    congr 1
    omega

theorem flatMap_chunks (b : Bytes) : ∀ m : Nat,
    (List.range m).flatMap (fun k => (b.drop (8 * k)).take 8) = b.take (8 * m)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_chunks b m, show 8 * (m + 1) = 8 * m + 8 by omega,
      List.take_add]
    simp

/-- A 32-byte commitment is its four words' little-endian bytes. -/
theorem leWords4_bytes (b : Bytes) (hl : b.length = 32) (hr : ByteRange b) :
    (leWords4 b).flatMap (fun w => leBytes 8 w.toNat) = b := by
  unfold leWords4
  rw [List.flatMap_map]
  have hk : ∀ k ∈ List.range 4,
      leBytes 8 (BitVec.ofNat 64 (((b.drop (8 * k)).take 8).foldr (fun x acc => x + 256 * acc) 0)).toNat =
        (b.drop (8 * k)).take 8 := by
    intro k hk
    simp only [List.mem_range] at hk
    have hlen : ((b.drop (8 * k)).take 8).length = 8 := by simp [hl]; omega
    have hrange : ByteRange ((b.drop (8 * k)).take 8) :=
      fun x hx => hr x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    rw [BitVec.toNat_ofNat, show (2 : Nat) ^ 64 = 256 ^ 8 by decide, leBytes_mod]
    have := leBytes_leNat _ hrange
    rw [hlen] at this
    unfold leNat at this
    exact this
  have hc : (List.range 4).flatMap (fun k =>
        leBytes 8 (BitVec.ofNat 64 (((b.drop (8 * k)).take 8).foldr (fun x acc => x + 256 * acc) 0)).toNat) =
      (List.range 4).flatMap (fun k => (b.drop (8 * k)).take 8) := by
    simp only [List.flatMap_def, List.map_congr_left hk]
  rw [hc, flatMap_chunks b 4, List.take_of_length_le (by omega)]

theorem leWords4_inj (a b : Bytes) (ha : a.length = 32) (hb : b.length = 32) (hra : ByteRange a)
    (hrb : ByteRange b) (h : leWords4 a = leWords4 b) : a = b := by
  rw [← leWords4_bytes a ha hra, ← leWords4_bytes b hb hrb, h]

theorem valueCommitBytes_length (salt v : Bytes) : (valueCommitBytes salt v).length = 32 := by
  unfold valueCommitBytes ofU8
  rw [turboShake_eq, squeeze_eq _ 32 0 (by decide)]
  simp

theorem valueCommitBytes_range (salt v : Bytes) : ByteRange (valueCommitBytes salt v) := by
  intro x hx
  unfold valueCommitBytes ofU8 at hx
  simp only [List.mem_map] at hx
  obtain ⟨u, _, rfl⟩ := hx
  exact u.toNat_lt

theorem pairBlocks_inj : ∀ xs ys : List (List (BitVec 64) × List (BitVec 64)),
    xs.flatMap pairBlocks = ys.flatMap pairBlocks → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pairBlocks] at h
  | _ :: _, [], h => by simp [pairBlocks] at h
  | x :: xs, y :: ys, h => by
    simp only [List.flatMap_cons, pairBlocks, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [pairBlocks_inj xs ys h3, Prod.ext h1 h2]

/-- A layout in the arena equal to a template's layout has its rows and its runs. -/
theorem layout_split (mem : Heap) (lay : BitVec 64) (views : Nat → HoleView) (ps : List RPiece)
    (hlb : (litBlocks ps).length < 2 ^ 60) (hrp : (runPairs views ps).length < 2 ^ 60)
    (h : layoutBlocksAt mem lay = layoutBlocks views ps) :
    litBlocksAt mem (lay + 6#64) (mem (lay + 1#64)).1.toNat = litBlocks ps ∧
    runPairsAt mem (lay + 6#64 + BitVec.ofNat 64 (2 * (mem (lay + 1#64)).1.toNat))
      (mem (lay + 1#64)).2.toNat = runPairs views ps := by
  simp only [layoutBlocksAt, layoutBlocks, List.cons.injEq, quad] at h
  obtain ⟨⟨_, _, hnl, hnr, _⟩, hrest⟩ := h
  have hnlN : (mem (lay + 1#64)).1.toNat = (litBlocks ps).length := by
    rw [hnl, toNat_id _ (by omega)]
  have hnrN : (mem (lay + 1#64)).2.toNat = (runPairs views ps).length := by
    rw [hnr, toNat_id _ (by omega)]
  have hsplit := List.append_inj hrest (by rw [litBlocksAt_length, hnlN])
  exact ⟨hsplit.1, pairBlocks_inj _ _ hsplit.2⟩

theorem runPairs_length_le (views : Nat → HoleView) (ps : List RPiece) :
    (runPairs views ps).length ≤ (offsets 0 ps).length := List.length_filterMap_le _ _

/-- **A checked request is the template's request.** For the layout of a call template (request
line, `Host`, the template's headers with credential values of the given lengths, the body skeleton
with each shown hole the shown value and every other hole a run of the given length), if a run of
`req_check` established `ReqChecked` and the layout in the arena is the template's, then the
stream over the request's length is `requestBytes` of the template with its body rendered from
strings that agree with what the template tells of each hole of the skeleton (`HoleAgrees` with
`realPrimitives`: UTF-8 text, the shown value where it shows one, a value whose escaped form opens
the commitment with the salt in the arena where it commits one), with header-safe credentials.

Who discharges the hypotheses. `hok` and `hviews` are decided on the template. `hlay`: the
verifier recomputes `chainDigest` of `layoutBlocks` from the template and the lengths and compares
it with the proof's public digest (`reqBook_request`); that equal digests mean equal layouts is an
assumption, not a theorem here: collision resistance of the book's one-block sponge (`spongeOutOf 12 0x1F`,
`Keccak-p[1600, 12]` with the domain byte `0x1F`). -/
theorem request_of_checked (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat)
    (hok : LayoutOk (requestPieces method target host headers skel views bodyLens credLens))
    (hviews : ∀ i ∈ skelHoles skel, ViewOk views i)
    (sponge : SpongeRel) (mem : Heap) (base lay : BitVec 64) (hchk : ReqChecked sponge mem base lay)
    (hlay : layoutBlocksAt mem lay =
      layoutBlocks views (requestPieces method target host headers skel views bodyLens credLens)) :
    ∃ σ cred salt : Nat → Bytes,
      streamBytes mem base 0 (piecesLen (requestPieces method target host headers skel views bodyLens credLens)) =
        requestBytes method target host headers cred (render σ skel) ∧
      (∀ i ∈ skelHoles skel, HoleAgrees realPrimitives (views i) (σ i) (salt i)) ∧
      (∀ i, HeaderSafe (cred i)) := by
  obtain ⟨hlt, hlen, hbnd, hcnd, hlb, hof⟩ := hok
  have hnd := litBytes_nodup 0 (requestPieces method target host headers skel views bodyLens credLens)
  obtain ⟨_, _, _, hlits, hruns, _⟩ := hchk
  obtain ⟨hL, hR⟩ := layout_split mem lay views _ hlb
    (Nat.lt_of_le_of_lt (runPairs_length_le _ _) hof) hlay
  rw [hL] at hlits
  have hlitB := lits_of_rows mem base _ hnd hlt hlits
  obtain ⟨hb, hc, hcm⟩ := runs_of_pairs mem base _ _ views _ hlen hR hruns
  obtain ⟨hfill, hutf, hbr, hcred, hbytes⟩ := layout_of_checks (streamByte mem base) _
    (fun k => byteOf_lt _ _) ⟨hbnd, hcnd⟩ hlitB
    (fun o i l h => (strScan_iff _ (streamBytes_byteRange _ _ _ _)).mp (hb o i l h))
    (fun o i l h => (strScan_header_iff _).mp (hc o i l h))
  obtain ⟨hreq, hsh⟩ := request_of_layout method target host headers skel views bodyLens credLens _ _
    (streamBytes mem base 0 _) hfill (fun o i l h => by rw [← hbytes o i l h]; simp [bytesAt])
  have hsalt : ∀ i, ∃ s : Bytes, s.length = 32 ∧ ∀ c, i ∈ skelHoles skel → views i = .committed c →
      valueCommitBytes s (esc (withShown views (runsOf (streamByte mem base)
        (requestPieces method target host headers skel views bodyLens credLens)).1 i)) = c := by
    intro i
    by_cases hcase : ∃ c, i ∈ skelHoles skel ∧ views i = .committed c
    · obtain ⟨c, hi, hv⟩ := hcase
      have hns : ∀ v, views i ≠ .shown v := by intro v h; rw [hv] at h; cases h
      obtain ⟨o, ho⟩ := hole_run method target host headers skel views bodyLens credLens i hi hns
      obtain ⟨s, hsl, hs⟩ := hcm o i _ c ho hv
      refine ⟨s, hsl, fun c' _ hv' => ?_⟩
      obtain rfl : c = c' := by rw [hv] at hv'; cases hv'; rfl
      rw [(hsh i).2 hns, ← hbytes o i _ ho]
      have hvo := hviews i hi
      unfold ViewOk at hvo
      rw [hv] at hvo
      exact leWords4_inj _ _ (valueCommitBytes_length _ _) hvo.1 (valueCommitBytes_range _ _) hvo.2 hs.symm
    · exact ⟨List.replicate 32 0, List.length_replicate .., fun c hi hv => absurd ⟨c, hi, hv⟩ hcase⟩
  obtain ⟨salt, hsalt⟩ := Classical.skolem.mp hsalt
  refine ⟨_, _, salt, hreq, fun i hi => ?_, hcred⟩
  unfold HoleAgrees
  have hns : (∀ v, views i ≠ .shown v) → withShown views (runsOf (streamByte mem base)
      (requestPieces method target host headers skel views bodyLens credLens)).1 i =
        (runsOf (streamByte mem base) (requestPieces method target host headers skel views bodyLens credLens)).1 i :=
    (hsh i).2
  cases hv : views i with
  | shown v =>
    have hs := hviews i hi
    unfold ViewOk at hs
    rw [hv] at hs
    rw [(hsh i).1 v hv]
    exact ⟨hs.1, hs.2, rfl⟩
  | hidden =>
    rw [hns (by intro v h; rw [hv] at h; cases h)]
    exact ⟨hutf _, hbr _, trivial⟩
  | committed c =>
    have hn : ∀ v, views i ≠ .shown v := by intro v h; rw [hv] at h; cases h
    refine ⟨by rw [hns hn]; exact hutf _, by rw [hns hn]; exact hbr _, (hsalt i).1, (hsalt i).2 c hi hv⟩

/-! ## 10. The digest with the book's sponge -/

open PanZk.Zkvm.SemVmLinks (SpongeReal PermReal spongeOutOf spongeReal_of_length spongeReal_append)

/-- The chain digest a verifier computes, with the one-block sponge of a `turboShake12` book
(`Keccak-p[1600, 12]`, domain byte `0x1F`). -/
def chainDigest : List (BitVec 64) → List (List (BitVec 64)) → List (BitVec 64)
  | h, [] => h
  | h, b :: bs => chainDigest (spongeOutOf 12 0x1F (h ++ b)) bs

/-- **A sponge step over the exported relation is the one-block sponge.** Over the relation
`SemVmLinkChecks.trace_sound_real` gives a trace of a `turboShake12` book, a step on eight words
returns `spongeOutOf 12 0x1F` of them: its twelve words are not a permutation instance's 50. -/
theorem spongeStep_real (inp out : List (BitVec 64)) (hinp : inp.length = 8)
    (h : SpongeStep (fun io => SpongeReal 12 0x1F io ∨ PermReal 12 io) inp out) :
    out = spongeOutOf 12 0x1F inp := by
  obtain ⟨hl, hsp⟩ := h
  exact spongeReal_append hinp (spongeReal_of_length hsp (by rw [List.length_append, hinp, hl]; decide))

/-- **The four words a step returns are not free.** Over the exported relation, no eight words
have every four words as a step's output: `[0, 0, 0, 0]` and `[1, 0, 0, 0]` would both be
`spongeOutOf 12 0x1F` of them. (Before a hash query named its reply's width, every four words were
an output: the reply could be the 42 words that make a permutation instance.) -/
theorem spongeStep_not_free (inp : List (BitVec 64)) (hinp : inp.length = 8) :
    ¬ ∀ out : List (BitVec 64), out.length = 4 →
      SpongeStep (fun io => SpongeReal 12 0x1F io ∨ PermReal 12 io) inp out := by
  intro h
  have h0 := spongeStep_real inp _ hinp (h [0#64, 0#64, 0#64, 0#64] rfl)
  have h1 := spongeStep_real inp _ hinp (h [1#64, 0#64, 0#64, 0#64] rfl)
  have := h0.trans h1.symm
  simp at this

/-- **Over the exported relation the chain is a function.** -/
theorem hashChain_real : ∀ (h : List (BitVec 64)) (bs : List (List (BitVec 64))) (d : List (BitVec 64)),
    h.length = 4 → (∀ b ∈ bs, b.length = 4) →
      HashChain (fun io => SpongeReal 12 0x1F io ∨ PermReal 12 io) h bs d → d = chainDigest h bs
  | h, [], d, _, _, hc => by simp only [HashChain] at hc; rw [hc]; rfl
  | h, b :: bs, d, hh, hb, ⟨g, hs, hc⟩ => by
    have hg := spongeStep_real _ _ (by rw [List.length_append, hh, hb b List.mem_cons_self]) hs
    subst hg
    exact hashChain_real _ bs d (by simp [spongeOutOf]) (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
      hc

theorem quad_length (mem : Heap) (q : BitVec 64) : (quad mem q).length = 4 := rfl

theorem layoutBlocksAt_lengths (mem : Heap) (lay : BitVec 64) :
    ∀ b ∈ layoutBlocksAt mem lay, b.length = 4 := by
  have hl : ∀ (q : BitVec 64) (k : Nat), ∀ b ∈ litBlocksAt mem q k, b.length = 4 := by
    intro q k
    induction k generalizing q with
    | zero => simp [litBlocksAt]
    | succ k ih =>
      intro b hb
      simp only [litBlocksAt, List.mem_cons] at hb
      rcases hb with rfl | hb
      · rfl
      · exact ih _ b hb
  have hr : ∀ (q : BitVec 64) (k : Nat), ∀ b ∈ (runPairsAt mem q k).flatMap pairBlocks, b.length = 4 := by
    intro q k
    induction k generalizing q with
    | zero => simp [runPairsAt_zero]
    | succ k ih =>
      intro b hb
      simp only [runPairsAt_succ, List.flatMap_cons, pairBlocks, List.cons_append, List.nil_append,
        List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · rfl
      · rfl
      · exact ih _ b hb
  intro b hb
  simp only [layoutBlocksAt, List.mem_cons, List.mem_append] at hb
  rcases hb with rfl | hb | hb
  · rfl
  · exact hl _ _ b hb
  · exact hr _ _ b hb

/-- **The request a proof of the request book attests.** A run of `req_main` on `(base, lay)` with
status `0`, with the book's one-block sponge, returns the hash record of `chainDigest` of the
layout in the arena (its public root); when that layout is the template's, the request stream is
the template's request with its body rendered from strings that agree with every hole's view
(`HoleAgrees realPrimitives`: UTF-8, the shown values in the shown holes, openings of the
commitments in the committed holes) and header-safe credentials.

Who discharges the hypotheses. `hok`, `hviews`: decided on the template. `hsem`, over the
relation "a one-block sponge instance or a permutation instance": the first alternative of
`SemVmLinkChecks.trace_sound_real` for an accepted trace of `reqBook` with `rounds = 12`,
`dom = 0x1F`. The premise of the last conjunct: the verifier compares the root with `chainDigest`
of `layoutBlocks` of the template's layout; equal digests give equal layouts under collision
resistance of `spongeOutOf 12 0x1F`, an assumption. -/
theorem reqBook_request (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat)
    (hok : LayoutOk (requestPieces method target host headers skel views bodyLens credLens))
    (hviews : ∀ i ∈ skelHoles skel, ViewOk views i)
    (mem : Heap) (rec : SRec)
    (hsem : BookSem reqBook mem (fun io => SpongeReal 12 0x1F io ∨ PermReal 12 io) rec)
    (hentry : rec.region = 0#64) (hcarry : rec.carry = []) (hst : rec.status = 0#64) :
    rec.ret = rec.arg1 + 4#64 ∧
      digestAt mem rec.ret = chainDigest [0#64, 0#64, 0#64, 0#64] (layoutBlocksAt mem rec.arg1) ∧
      (layoutBlocksAt mem rec.arg1 =
          layoutBlocks views (requestPieces method target host headers skel views bodyLens credLens) →
        ∃ σ cred salt : Nat → Bytes,
          streamBytes mem rec.arg0 0
              (piecesLen (requestPieces method target host headers skel views bodyLens credLens)) =
            requestBytes method target host headers cred (render σ skel) ∧
          (∀ i ∈ skelHoles skel, HoleAgrees realPrimitives (views i) (σ i) (salt i)) ∧
          (∀ i, HeaderSafe (cred i))) := by
  obtain ⟨hret, hchk⟩ := reqBook_checked mem _ (fun _ h => h) rec hsem hentry hcarry hst
  refine ⟨hret, ?_, fun hlay =>
    request_of_checked method target host headers skel views bodyLens credLens hok hviews _ mem _ _ hchk hlay⟩
  rw [hret]
  exact hashChain_real _ _ _ rfl (layoutBlocksAt_lengths mem _) hchk.2.2.2.2.2

/-! ## 11. The example request (`Example.lean`'s messages body) -/

namespace ReqExample

/-- The headers of the notarized `witnessed-call` fixture's request
(`panzk-zktls/tests/fixtures/pqtlsn/witnessed-call.pqtlsn`): the credential, then three public
headers. -/
def headers : List (Bytes × HeaderValue) :=
  [(ascii "x-api-key", .credential 0), (ascii "content-type", .shown (ascii "application/json")),
   (ascii "anthropic-version", .shown (ascii "2023-06-01")), (ascii "Connection", .shown (ascii "close"))]

/-- A placeholder credential of the fixture's credential length, 75 bytes (not a key). -/
def cred : Nat → Bytes
  | 0 => ascii "test-credential-0123456789-abcdefghijklmnopqrstuvwxyz-ABCDEFGHIJKLMNOPQRSTU"
  | _ => []

/-- The salt of the system prompt's commitment (a fixed test value). -/
def salt : Nat → Bytes
  | 0 => ascii "witnessed-call/example/salt/0000"
  | _ => []

/-- The system prompt (hole `0`) hidden and committed, the user's message (hole `1`) hidden. -/
def views : Nat → HoleView
  | 0 => .committed (valueCommitBytes (salt 0) (esc (Example.σ 0)))
  | _ => .hidden

def bodyLens (i : Nat) : Nat := (esc (Example.σ i)).length
def credLens (i : Nat) : Nat := (cred i).length

def pieces : List RPiece :=
  requestPieces (ascii "POST") (ascii "/v1/messages") (ascii "api.anthropic.com") headers
    Example.chatTemplate.skel views bodyLens credLens

/-- The request bytes the example layout is for. -/
def request : Bytes :=
  requestBytes (ascii "POST") (ascii "/v1/messages") (ascii "api.anthropic.com") headers cred
    (render Example.σ Example.chatTemplate.skel)

/-- Each run's salt in the arena, in the layout's order: a committed hole's salt, zeros elsewhere. -/
def runSalts : List Bytes :=
  (offsets 0 pieces).filterMap fun q => match q.2 with
    | .body i _ => some (match views i with | .committed _ => salt i | _ => List.replicate 32 0)
    | .cred _ _ => some (List.replicate 32 0)
    | .lit _ => none

theorem pieces_ok : LayoutOk pieces := by decide +kernel

/-- The example's layout filled is its request (`requestPieces_fill`: every hole's run is as long
as its escaped value, which holds for these lengths by their definition). -/
example : fillAll Example.σ cred pieces = request :=
  requestPieces_fill _ _ _ _ _ _ _ _ _ _ fun i _ => by cases i <;> rfl

example : piecesLen pieces = request.length ∧ request.length = 521 ∧ (cred 0).length = 75 ∧
    (salt 0).length = 32 ∧ runSalts.length = (runPairs views pieces).length := by
  decide +kernel

/-- Every hole's view is well formed: the committed one's commitment is 32 bytes
(`valueCommitBytes_length`, `valueCommitBytes_range`). -/
example : ∀ i, ViewOk views i
  | 0 => ⟨valueCommitBytes_length _ _, valueCommitBytes_range _ _⟩
  | _ + 1 => trivial

end ReqExample

/-! ## 12. Emission -/

/-- Little-endian bytes of words. -/
def wordsLE (ws : List (BitVec 64)) : ByteArray :=
  ByteArray.mk (ws.flatMap fun w => (List.range 8).map fun k => (byteOf w k).toUInt8).toArray

/-- Write `witnessed_call_request.sembook`, and for the example request its bytes, its layout
blocks (`layoutBlocks`, four little-endian words a block) and its runs' salts (32 bytes a run),
into `outDir`. -/
def emitRequestBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook reqBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_request.sembook" bytes
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_request_example.bin"
    (ByteArray.mk (ReqExample.request.map (·.toUInt8)).toArray)
  let blocks := layoutBlocks ReqExample.views ReqExample.pieces
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_request_example.layout" (wordsLE blocks.flatten)
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_request_example.salts"
    (ByteArray.mk (ReqExample.runSalts.flatten.map (·.toUInt8)).toArray)
  IO.println s!"SEMBOOK {outDir}/witnessed_call_request.sembook (regions={reqBook.regions.length}, bytes={bytes.size}); example request={ReqExample.request.length} B, literal rows={(litBlocks ReqExample.pieces).length}, runs={(runPairs ReqExample.views ReqExample.pieces).length}"
  for r in reqBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.Text

#assert_std_axioms PanZk.WitnessedCall.Text.reqBook_checked PanZk.WitnessedCall.Text.reqBook_request
  PanZk.WitnessedCall.Text.request_of_checked PanZk.WitnessedCall.Text.hashChain_real
  PanZk.WitnessedCall.Text.spongeStep_real PanZk.WitnessedCall.Text.spongeStep_not_free
  PanZk.WitnessedCall.Text.lits_satisfies PanZk.WitnessedCall.Text.runs_satisfies
  PanZk.WitnessedCall.Text.runs_of_pairs PanZk.WitnessedCall.Text.leWords4_inj
  PanZk.WitnessedCall.Text.check_satisfiesR PanZk.WitnessedCall.Text.reqBook_anchors
  PanZk.WitnessedCall.Text.ReqExample.pieces_ok
  PanZk.WitnessedCall.Text.checkRunOk_ok PanZk.WitnessedCall.Text.spongeStep_of_fn

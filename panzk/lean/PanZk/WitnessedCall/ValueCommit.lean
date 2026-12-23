import PanZk.WitnessedCall.ValueCommitGadgets
import Dsig.CallTree.CallTree

/-! # `PanZk.WitnessedCall.ValueCommit` — the value commitment of a witnessed call as `sem_vm` regions

A committed hole of a witnessed call shows the verifier `c = valueCommitBytes salt v`
(`Primitives.lean`: `TurboSHAKE256(salt ‖ v, 0x2A)`, its first 32 bytes), the commitment
`dsig-calltree` proves (`Dsig.CallTree.zkSegmentCommit`, `valueCommitBytes_eq_zkSegmentCommit`). The regions here compute it from
the arena: the salt is the 32 bytes of the two cells at `sp`, the value a run of a stream
(`TextRegions` §1: `streamBytes mem p lo len`), the bytes `esc v` the text scanner has checked.

Regions (a book chooses the id `id` of the entry; the block region is `id + 1`):

* `val_commit` (`commitSrc id`, carried `[lo, sp]`): on `(p, len)` calls the block region on the
  stream from the cell `p - 2`, which puts the run at message byte `32`, with the salt flag set and
  the zero state.
* `val_commit_block` (`commitBlockSrc (id + 1)`, carried `[o, first, sp, st₀ .. st₂₄]`): one lane
  per 136-byte block of the message. It reads eleven cells from `c` and aligns their words to the
  byte `o` with a funnel shifter (a stage per bit of `o`: 64, 32, 16 and 8 bits, `stageW`); with the
  salt flag the words of the salt replace lanes `0 .. 3`. It masks the bytes past the message's end
  and adds the padding (`0x2A` after the last byte, `0x80` at byte 135) with words computed from
  the byte count `min r 136` (`maskAllW`), xors the 17 rate words into the state and applies
  `Keccak-p[1600, 12]` by an aligned port (`permW`, `SOp.hashAl`). While 136 or more bytes remain
  it calls itself on the next block (`callW`); on the last block it allocates the hash record of
  the first four output words and returns it.

One lane per block: the aligned permutation is the expensive part of a lane, and a lane holds one
(`SOp.hashAl` is performed in every lane), so a lane covering several blocks would hold several
and pay for all of them on runs that end early.

The proof. `keccakPRounds 12 12` on 25 words is `Dsig.Emit.keccakP12` on the `KeccakState` whose
lanes they are (`perm_lane`, lane by lane against `Dsig.Emit.keccakRound`). `turboShake_eq` puts
`Dsig.Emit.turboShake256List` in block form (`absorbFin`: a full block xored and permuted, then
the padded last block). `blockWord_bits` is the bit-level form of one block's rate words, which
`maskLane_eq` matches with the masked, padded words the lane computes.

`commit_satisfies` and `commitBlock_satisfies`: for every book that gives these regions their
contracts, every run that ends with status `0` returns a hash record holding the four
little-endian words of `valueCommitBytes salt run`, when the book's sponge answers 25-word
queries with `Keccak-p[1600, 12]` (the relation `SemVmLinkChecks.trace_sound_real` gives a trace
of a `turboShake12` book). `commitBook_sound` composes them for the example book. The hash on words
and the gadgets the regions use are in `ValueCommitGadgets`. -/

namespace PanZk.WitnessedCall

/-- The value commitment is the call tree's segment commitment, with its arguments in the other
order: a commitment one of them shows is a commitment the other opens. -/
theorem valueCommitBytes_eq_zkSegmentCommit (salt value : Bytes) :
    valueCommitBytes salt value = Dsig.CallTree.zkSegmentCommit value salt := rfl

end PanZk.WitnessedCall

namespace PanZk.WitnessedCall.Text

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open Dsig.Emit (KeccakState getLaneKs keccakP12 xorByteKs xorLaneKs absorbByteList squeezeByteList keccakRate)
open Dsig.Compiler.SlabKeccak (keccakRoundBV rhoPiLimb thetaLimb colParity rhoOff)
open PanZk.Zkvm.SemVmTranscript (xorBytesFrom placed)

set_option autoImplicit false
/-! ## 8. The regions -/

theorem getD_map_lt {α β : Type} (l : List α) (f : α → β) (d : α) (d' : β) (n : Nat) (h : n < l.length) :
    (l.map f).getD n d' = f (l.getD n d) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Word `u` of `ws`, or of `ss` where `ss` has one and bit `0` of `f` is set. -/
def selW (f : W .mask) : List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | s :: ss, w :: ws => do
    let x ← muxW f s w
    let xs ← selW f ss ws
    pure (x :: xs)
  | _, ws => pure ws

theorem bwp_selW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {f : W .mask} :
    ∀ (ss ws : List (W .u64)) (n : Nat) (es : ESt), f.id < n → (∀ w ∈ ss, w.id < n) → (∀ w ∈ ws, w.id < n) →
      ss.length ≤ ws.length →
      SemBWP mem sponge CallOk V g gVal n es (selW f ss ws) (fun out n' _ =>
        n ≤ n' ∧ out.length = ws.length ∧ (∀ w ∈ out, w.id < n') ∧
        ∀ u < ws.length, V (out.getD u ⟨0⟩).id =
          if u < ss.length ∧ (V f.id).getLsbD 0 = true then V (ss.getD u ⟨0⟩).id else V (ws.getD u ⟨0⟩).id)
  | [], ws, n, es, _, _, hw, _ => SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, rfl, hw, fun u _ => by simp⟩
  | _ :: _, [], n, es, _, _, _, h => absurd h (by simp)
  | s :: ss, w :: ws, n, es, hf, hs, hw, hl => by
    simp only [selW]
    refine (SemBWP.of_semWP (wp_muxW hf (hs s (by simp)) (hw w (by simp)))).step ?_
    intro x n1 es1 _ ⟨hn1, hx, _, hxv⟩
    refine (bwp_selW ss ws n1 es1 (by omega) (fun a ha => by have := hs a (List.mem_cons_of_mem _ ha); omega)
      (fun a ha => by have := hw a (List.mem_cons_of_mem _ ha); omega) (by simp at hl; omega)).step ?_
    intro xs n2 es2 _ ⟨hn2, hlen, hxs, hxsv⟩
    refine SemBWP.pure fun _ _ _ => ⟨by omega, by simp [hlen], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      · exact hxs a ha
    · intro u hu
      match u with
      | 0 =>
        simp only [List.getD_cons_zero, hxv, List.length_cons]
        by_cases hb : (V f.id).getLsbD 0 <;> simp [hb]
      | u + 1 =>
        simp only [List.getD_cons_succ, List.length_cons]
        rw [hxsv u (by simp at hu; omega)]
        simp

/-- The four words of the hash record at `p`. -/
def hashWords (mem : Heap) (p : BitVec 64) : List (BitVec 64) :=
  [(mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2]

/-- `val_commit_block` (`selfId`): on `(c, r)` with carried `[o, first, sp, st₀ .. st₂₄]`, one block
of the message `msgOf mem c o r first sp` from the state `st`. -/
def blockProg (selfId : Nat) : SemM (W .u64) := do
  let c ← arg0W
  let r ← arg1W
  let o ← carryInW 0
  let first ← carryInW 1
  let sp ← carryInW 2
  let st : List (W .u64) := (List.range 25).map fun j => ⟨5 + j⟩
  let one ← constW 1#64
  let ws ← alignW one o c
  let salt ← readCellsW one sp 2
  let msg ← selW (asM first) salt ws
  let c136 ← constW 136#64
  let isLast ← ltW r c136
  let v ← muxW isLast r c136
  let b ← shrW v 3
  let c7 ← constW 7#64
  let s ← andW v c7
  let (pm, pd) ← maskConstsW s
  let top ← constW topWord
  let blk ← maskAllW b pm pd (asU isLast) top (msg.take 17) 0
  let xs ← xorStW (st.take 17) blk
  let out ← permW (xs ++ st.drop 17)
  let more ← notW isLast
  let t ← addW o c136
  let q ← shrW t 4
  let c' ← addW c q
  let c15 ← constW 15#64
  let o' ← andW t c15
  let rest ← subW r c136
  let z ← constW 0#64
  let sid ← constW (BitVec.ofNat 64 selfId)
  let x ← withGuard more (callW sid c' rest ([o', z, sp] ++ out))
  let h ← withGuard isLast
    (hashAllocW (out.getD 0 ⟨0⟩) (out.getD 1 ⟨0⟩) (out.getD 2 ⟨0⟩) (out.getD 3 ⟨0⟩))
  muxW more x (⟨h.id⟩ : W .u64)

def commitBlockSrc (id : Nat) : SemSrc := SemM.regionC id "val_commit_block" 1 28 (blockProg id)

/-- `val_commit_block`'s contract: the hash record it returns holds the first four lanes of the
sponge after the message from state `st` (`msgOf`; with the salt flag the message is
`salt ‖ run`). -/
def commitBlockC : RegionContract
  | mem, c, r, o :: first :: sp :: st, ret =>
    o.toNat < 16 → r.toNat < 2 ^ 48 → (first.getLsbD 0 = true → 32 ≤ r.toNat) →
      hashWords mem ret = (List.range 4).map (lanesOf (absorbFin 0x2A (r.toNat / 136) (ksOf st)
        (msgOf mem c o.toNat r.toNat (first.getLsbD 0) sp)))
  | _, _, _, _, _ => True

/-- `val_commit` (the book's id; the block region is `blockId`): on `(p, len)` with carried
`[lo, sp]`, the block region on the stream from cell `p - 2`, `32 + len` bytes, salt flag set, zero
state. -/
def commitProg (blockId : Nat) : SemM (W .u64) := do
  let p ← arg0W
  let len ← arg1W
  let lo ← carryInW 0
  let sp ← carryInW 1
  let c2 ← constW 2#64
  let c ← subW p c2
  let c32 ← constW 32#64
  let r ← addW len c32
  let one ← constW 1#64
  let z ← constW 0#64
  let bid ← constW (BitVec.ofNat 64 blockId)
  callW bid c r ([lo, one, sp] ++ List.replicate 25 z)

def commitSrc (id : Nat) : SemSrc := SemM.regionC id "val_commit" 1 2 (commitProg (id + 1))

/-- The two regions of the commitment at ids `id` and `id + 1`. -/
def commitSrcs (id : Nat) : List SemSrc := [commitSrc id, commitBlockSrc (id + 1)]

/-- `val_commit`'s contract: the hash record it returns holds the four little-endian words of
`valueCommitBytes salt run`, the salt the 32 bytes at cell `sp`, the run `len` bytes of the stream at
cell `p` from byte `lo`. -/
def commitC : RegionContract
  | mem, p, len, [lo, sp], ret => lo.toNat < 16 → len.toNat < 2 ^ 40 →
      [(mem ret).1, (mem ret).2, (mem (ret ^^^ 1#64)).1, (mem (ret ^^^ 1#64)).2] =
        leWords4 (valueCommitBytes (streamBytes mem sp 0 32) (streamBytes mem p lo.toNat len.toNat))
  | _, _, _, _, _ => True

/-! ## 9. The contracts hold -/

theorem msgOf_entry (mem : Heap) (p sp : BitVec 64) (lo len : Nat) (hlo : lo < 16) :
    msgOf mem (p - 2#64) lo (len + 32) true sp = toU8 (streamBytes mem sp 0 32 ++ streamBytes mem p lo len) := by
  unfold msgOf
  simp only [↓reduceIte]
  rw [streamBytes_drop mem _ lo (len + 32) 32 (by omega), Nat.add_sub_cancel, streamBytes_cell mem (p - 2#64) (lo + 32) len]
  have h1 : (lo + 32) / 16 = 2 := by omega
  have h2 : (lo + 32) % 16 = lo := by omega
  rw [h1, h2, show p - 2#64 + BitVec.ofNat 64 2 = p from BitVec.sub_add_cancel p 2#64]

/-- **`val_commit` meets its contract** in every book that gives the two regions their contracts. -/
theorem commit_satisfies (book : SemBook) (id : Nat) (hid : id + 1 < 2 ^ 64) (C : BookContracts book)
    (hC : C id = commitC) (hCb : C (id + 1) = commitBlockC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (commitSrc id) := by
  unfold commitSrc
  refine regionSatisfiesContract_of_bwp book sponge C id "val_commit" 1 2 (commitProg (id + 1)) ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨lo, sp, rfl⟩ : ∃ lo sp, cs = [lo, sp] := by
    match cs, hcs with
    | [lo, sp], _ => exact ⟨lo, sp, rfl⟩
  have hloV : V 2 = lo := hvc 0 (by decide)
  have hspV : V 3 = sp := hvc 1 (by decide)
  rw [hC]
  unfold commitProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro pw n1 es1 _ ⟨rfl, rfl, _, _, hpv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro lw n2 es2 _ ⟨rfl, rfl, _, _, hlv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro low n3 es3 _ ⟨rfl, rfl, hlow, _, hlowv⟩
  refine (SemBWP.of_semWP (wp_carryInW 1 _ (by omega))).step ?_
  intro spw n4 es4 _ ⟨rfl, rfl, hspw, _, hspwv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c2 n5 _ _ ⟨hn5, hc2, _, hc2v⟩
  refine (SemBWP.of_semWP (wp_subW (by show pw.id < n5; omega) hc2)).step ?_
  intro c n6 _ _ ⟨hn6, hc, _, hcv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c32 n7 _ _ ⟨hn7, hc32, _, hc32v⟩
  refine (SemBWP.of_semWP (wp_addW (by show lw.id < n7; omega) hc32)).step ?_
  intro r n8 _ _ ⟨hn8, hr, _, hrv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n9 _ _ ⟨hn9, hone, _, honev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n10 _ _ ⟨hn10, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bid n11 es11 _ ⟨hn11, hbid, _, hbidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_replicate] at hw
    rcases hw with rfl | rfl | rfl | ⟨_, rfl⟩ <;> omega)).weaken ?_
  intro ret n12 es12 _ ⟨_, _, hcT, _⟩
  show commitC mem a0 a1 [lo, sp] _
  intro hlo hlen
  have hcall := hcT rfl rfl
  simp only [hbidv, toNat_id _ hid, hCb, List.map_cons, List.map_replicate,
    List.cons_append, List.nil_append] at hcall
  simp only [Nat.add_zero, show 2 + 1 = 3 from rfl] at hlowv hspwv
  rw [hlowv, hloV] at hcall
  rw [hspwv, hspV, honev, hzv] at hcall
  have hrN : (V r.id).toNat = a1.toNat + 32 := by
    rw [hrv, hlv, h1, hc32v, BitVec.toNat_add]; simp; omega
  have hcV : V c.id = a0 - 2#64 := by rw [hcv, hpv, h0, hc2v]
  have := hcall hlo (by rw [hrN]; omega) (fun _ => by rw [hrN]; omega)
  unfold hashWords at this
  rw [this, leWords4_valueCommit, hcV, hrN, show (1#64).getLsbD 0 = true from rfl,
    msgOf_entry mem a0 sp lo.toNat a1.toNat hlo, ← ksOf_zero]
  simp [streamBytes_length, Nat.add_comm]

/-- A hash record allocated under a guard. -/
theorem bwp_guardHashAlloc {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {c : W .mask} {v0 v1 v2 v3 : W .u64} {β : Type} {f : W .hashPtr → SemM β} {Goal : β → Nat → ESt → Prop}
    (hc : c.id < n) (h0 : v0.id < n) (h1 : v1.id < n) (h2 : v2.id < n) (h3 : v3.id < n)
    (hf : ∀ p n' es', n < n' → p.id < n' →
      ((V c.id).getLsbD 0 = true →
        mem (V p.id) = (V v0.id, V v1.id) ∧ mem (V p.id ^^^ 1#64) = (V v2.id, V v3.id)) →
      SemBWP mem sponge CallOk V g true n' es' (f p) Goal) :
    SemBWP mem sponge CallOk V g true n es (withGuard c (hashAllocW v0 v1 v2 v3) >>= f) Goal := by
  refine bwp_withGuard_bind hc (fun g' n₀ es_g hn₀ hg' => ?_)
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).weaken ?_
  intro p n' es' _ ⟨hn', hp, hT, _⟩
  exact hf p n' es' (by omega) hp (fun h => hT (by rw [h]; rfl))

theorem getD_range_map_off (k m u : Nat) (hu : u < m) :
    ((List.range m).map fun j => (⟨k + j⟩ : W .u64)).getD u ⟨0⟩ = ⟨k + u⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem getD_take_lt {α : Type} (l : List α) (d : α) (k u : Nat) (h : u < k) : (l.take k).getD u d = l.getD u d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop' {α : Type} (l : List α) (d : α) (k u : Nat) : (l.drop k).getD u d = l.getD (k + u) d := by
  simp [List.getD_eq_getElem?_getD]

set_option maxRecDepth 8000 in
/-- **`val_commit_block` meets its contract** in every book that gives it its contract at its id,
when the sponge answers 25-word queries with `Keccak-p[1600, 12]` (the relation
`SemVmLinkChecks.trace_sound_real` gives a trace of a `turboShake12` book; `hsp` is discharged
there). -/
theorem commitBlock_satisfies (book : SemBook) (bid : Nat) (hid : bid < 2 ^ 64) (C : BookContracts book)
    (hCb : C bid = commitBlockC) (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io) :
    RegionSatisfiesContract book sponge C (commitBlockSrc bid) := by
  unfold commitBlockSrc
  refine regionSatisfiesContract_of_bwp book sponge C bid "val_commit_block" 1 28 (blockProg bid) ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨o, first, sp, stv, rfl, hstl⟩ : ∃ o first sp stv, cs = o :: first :: sp :: stv ∧ stv.length = 25 := by
    match cs, hcs with
    | o :: first :: sp :: stv, h => exact ⟨o, first, sp, stv, rfl, by simp at h; omega⟩
  have hoV : V 2 = o := hvc 0 (by decide)
  have hfV : V 3 = first := hvc 1 (by decide)
  have hspV : V 4 = sp := hvc 2 (by decide)
  have hstV : ∀ j < 25, V (5 + j) = stv.getD j 0#64 := fun j hj => by
    have := hvc (3 + j) (by omega)
    rw [show 2 + (3 + j) = 5 + j by omega] at this
    rw [this, show 3 + j = j + 1 + 1 + 1 by omega]; simp [List.getD_eq_getElem?_getD]
  rw [hCb]
  refine (Classical.em (o.toNat < 16 ∧ a1.toNat < 2 ^ 48 ∧ (first.getLsbD 0 = true → 32 ≤ a1.toNat))).elim
    (fun hpre => ?_)
    (fun hpre => ⟨fun _ _ _ _ _ _ => fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hpre⟩)
  obtain ⟨hol, hr48, hfirst⟩ := hpre
  unfold blockProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro cw n1 es1 _ ⟨rfl, rfl, _, _, hcwv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro rw' n2 es2 _ ⟨rfl, rfl, _, _, hrwv⟩
  refine (SemBWP.of_semWP (wp_carryInW 0 _ (by omega))).step ?_
  intro ow n3 es3 _ ⟨rfl, rfl, how, _, howv⟩
  refine (SemBWP.of_semWP (wp_carryInW 1 _ (by omega))).step ?_
  intro fw n4 es4 _ ⟨rfl, rfl, hfw, _, hfwv⟩
  refine (SemBWP.of_semWP (wp_carryInW 2 _ (by omega))).step ?_
  intro spw n5 es5 _ ⟨rfl, rfl, hspw, _, hspwv⟩
  simp only [Nat.add_zero, show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl] at howv hfwv hspwv
  rw [hoV] at howv
  rw [hfV] at hfwv
  rw [hspV] at hspwv
  rw [h0] at hcwv
  rw [h1] at hrwv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n6 es6 _ ⟨hn6, hone, _, honev⟩
  refine (bwp_alignW honev hone (by omega) (by show cw.id < n6; omega) (by rw [howv]; exact hol)).step ?_
  intro ws n7 es7 _ ⟨hn7, hwsl, hwsid, hwsw⟩
  refine (bwp_readCellsW honev 2 spw n7 es7 (by omega) (by omega)).step ?_
  intro salt n8 es8 _ ⟨hn8, hsaltl, hsaltid, hsaltw⟩
  refine (bwp_selW (f := asM fw) salt ws n8 es8 (by show fw.id < n8; omega) hsaltid
    (fun w hw => by have := hwsid w hw; omega) (by omega)).step ?_
  intro msg n9 es9 _ ⟨hn9, hmsgl, hmsgid, hmsgv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c136 n10 es10 _ ⟨hn10, hc136, _, hc136v⟩
  refine (SemBWP.of_semWP (wp_ltW (by show rw'.id < n10; omega) hc136)).step ?_
  intro isLast n11 es11 _ ⟨hn11, hisLast, _, hisLastv⟩
  refine (SemBWP.of_semWP (wp_muxW hisLast (by show rw'.id < n11; omega) (by omega))).step ?_
  intro v n12 es12 _ ⟨hn12, hv, _, hvv⟩
  refine (SemBWP.of_semWP (wp_shrW hv)).step ?_
  intro b n13 es13 _ ⟨hn13, hb, _, hbv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c7 n14 es14 _ ⟨hn14, hc7, _, hc7v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hc7)).step ?_
  intro sw n15 es15 _ ⟨hn15, hsw, _, hswv⟩
  -- the byte count
  have hrN : (V rw'.id).toNat = a1.toNat := by rw [hrwv]
  have hLast : (V isLast.id).getLsbD 0 = decide (a1.toNat < 136) := by
    rw [hisLastv, maskOf_getLsbD_zero, hrN, hc136v]; rfl
  have hvN : (V v.id).toNat = min a1.toNat 136 := by
    rw [hvv, hLast]
    by_cases h : a1.toNat < 136
    · simp [h, hrN]; omega
    · simp [h, hc136v]; omega
  have hbV : V b.id = BitVec.ofNat 64 (min a1.toNat 136 / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [hbv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hvN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have hsN : (V sw.id).toNat = min a1.toNat 136 % 8 := by
    rw [hswv, BitVec.toNat_and, hc7v, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hvN]
  refine (bwp_maskConstsW hsw (by rw [hsN]; omega)).step ?_
  intro pp n16 es16 _ ⟨hn16, hpm, hpd, hpmv, hpdv⟩
  rw [hsN] at hpmv hpdv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro top n17 es17 _ ⟨hn17, htop, _, htopv⟩
  have hmsgT : ∀ w ∈ msg.take 17, w.id < n17 := fun w hw => by
    have := hmsgid w (List.mem_of_mem_take hw); omega
  refine (bwp_maskAllW (v := min a1.toNat 136) (isLast := decide (a1.toNat < 136)) (by omega) hbV hpmv hpdv
    (by show V isLast.id = _; rw [hisLastv, hrN, hc136v]; rfl) htopv (msg.take 17) 0 n17 es17
    (by simp [hmsgl, hwsl]) (by omega) (by omega) (by omega) (by show isLast.id < n17; omega) htop hmsgT).step ?_
  intro blk n18 es18 _ ⟨hn18, hblkl, hblkid, hblkv⟩
  have hstid : ∀ w ∈ ((List.range 25).map fun j => (⟨5 + j⟩ : W .u64)), w.id < 31 := by
    intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    show 5 + j < 31; omega
  refine (bwp_xorStW (((List.range 25).map fun j => (⟨5 + j⟩ : W .u64)).take 17) blk n18 es18
    (fun w hw => by have := hstid w (List.mem_of_mem_take hw); omega) hblkid
    (by simp [hblkl, hmsgl, hwsl])).step ?_
  intro xs n19 es19 _ ⟨hn19, hxsl, hxsid, hxsv⟩
  refine (bwp_permW (st := xs ++ ((List.range 25).map fun j => (⟨5 + j⟩ : W .u64)).drop 17) (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hxsid w hw
    · have := hstid w (List.mem_of_mem_drop hw); omega)).step ?_
  intro out n20 es20 _ ⟨hn20, houtl, houtid, rep, hsponge, houtv⟩
  -- the block
  obtain ⟨R, hR⟩ : ∃ R, R = msgOf mem a0 o.toNat a1.toNat (first.getLsbD 0) sp := ⟨_, rfl⟩
  have hRl : R.length = a1.toNat := by rw [hR]; exact msgOf_length _ _ _ _ _ _ hfirst
  have hlane : ∀ u < 17, LaneOk R u (V ((msg.take 17).getD u ⟨0⟩).id) := by
    intro u hu z hz ht
    rw [getD_take_lt _ _ _ _ hu, hmsgv u (by omega), hR,
      msgOf_bit _ _ _ _ _ _ hfirst _ _ (by rw [← hRl]; exact ht) (Nat.mod_lt _ (by decide)), hsaltl]
    have hfb : (V (asM fw).id).getLsbD 0 = first.getLsbD 0 := by show (V fw.id).getLsbD 0 = _; rw [hfwv]
    rw [hfb]
    by_cases hc : u < 4 ∧ first.getLsbD 0 = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.2, by omega⟩), hsaltw u (by omega) z hz]
      congr 1; omega
    · have hc' : ¬ (first.getLsbD 0 = true ∧ 8 * u + z / 8 < 32) := fun h => hc ⟨by omega, h.1⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc'), hwsw u (by omega) z hz, howv]
      congr 1; omega
  have hblkW : ∀ u < 17, V (blk.getD u ⟨0⟩).id = (blockWord R u).toBitVec := by
    intro u hu
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    rw [hblkv u (by simp [hmsgl, hwsl]; omega) z hz, Nat.zero_add, ← hRl]
    exact laneBits_eq R u hu _ (hlane u hu) z hz
  -- the permutation
  obtain ⟨F, hF⟩ : ∃ F, F = keccakP12 (blockIn (ksOf stv) R) := ⟨_, rfl⟩
  have hins : ∀ j < 25, ((xs ++ ((List.range 25).map fun j => (⟨5 + j⟩ : W .u64)).drop 17).map
      fun w => V w.id).getD j 0#64 = lanesOf (blockIn (ksOf stv) R) j := by
    intro j hj
    rw [← blockIn_lanes stv R (fun j => V (blk.getD j ⟨0⟩).id) hblkW j hj,
      getD_map_lt _ _ ⟨0⟩ _ _ (by simp [hxsl]; omega)]
    by_cases h17 : j < 17
    · rw [getD_app_l _ _ _ _ (by rw [hxsl]; simpa using h17), hxsv j (by simpa using h17),
        getD_take_lt _ _ _ _ h17, getD_range_map_off _ _ _ hj, hstV j hj]
      simp [h17]
    · rw [getD_app_r _ _ _ _ (by rw [hxsl]; simp; omega), getD_drop', hxsl]
      simp only [List.length_take, List.length_map, List.length_range, show min 17 25 = 17 from rfl]
      rw [show 17 + (j - 17) = j by omega, getD_range_map_off _ _ _ hj, hstV j hj]
      simp [h17]
  have hrep := perm_reply sponge hsp _ rep _ (by simp [hxsl]) hins hsponge
  have hOut : ∀ i < 25, V (out.getD i ⟨0⟩).id = lanesOf F i := fun i hi => by
    rw [houtv i hi, hrep i hi, hF]
  have hisLast' : isLast.id < n20 := by omega
  refine (SemBWP.of_semWP (wp_notW hisLast')).step ?_
  intro more n21 es21 _ ⟨hn21, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_addW (by show ow.id < n21; omega) (by omega))).step ?_
  intro t n22 es22 _ ⟨hn22, ht, _, htv⟩
  refine (SemBWP.of_semWP (wp_shrW ht)).step ?_
  intro q n23 es23 _ ⟨hn23, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_addW (by show cw.id < n23; omega) hq)).step ?_
  intro c' n24 es24 _ ⟨hn24, hc', _, hc'v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c15 n25 es25 _ ⟨hn25, hc15, _, hc15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hc15)).step ?_
  intro o' n26 es26 _ ⟨hn26, ho', _, ho'v⟩
  refine (SemBWP.of_semWP (wp_subW (by show rw'.id < n26; omega) (by omega))).step ?_
  intro rest n27 es27 _ ⟨hn27, hrest, _, hrestv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n28 es28 _ ⟨hn28, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n29 es29 _ ⟨hn29, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) hsid (by omega) (by omega) (by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · have := houtid w hw; omega) ?_
  intro x n30 es30 hn30 hx hxT _
  refine bwp_guardHashAlloc (by show isLast.id < n30; omega)
    (by have := houtid _ (getD_mem _ _ _ (by omega) : out.getD 0 ⟨0⟩ ∈ out); omega)
    (by have := houtid _ (getD_mem _ _ _ (by omega) : out.getD 1 ⟨0⟩ ∈ out); omega)
    (by have := houtid _ (getD_mem _ _ _ (by omega) : out.getD 2 ⟨0⟩ ∈ out); omega)
    (by have := houtid _ (getD_mem _ _ _ (by omega) : out.getD 3 ⟨0⟩ ∈ out); omega) ?_
  intro h n31 es31 hn31 hh hhT
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (show (⟨h.id⟩ : W .u64).id < n31 from hh))).weaken ?_
  intro ret n32 es32 _ ⟨_, _, _, hretv⟩
  -- the contract
  show commitBlockC mem a0 a1 (o :: first :: sp :: stv) _
  intro _ _ _
  rw [← hR, ← hRl, absorbFin_step, ← hF]
  have hmoreb : (V more.id).getLsbD 0 = !decide (a1.toNat < 136) := by
    rw [hmorev, BitVec.getLsbD_not, hLast]; simp
  rw [hretv, hmoreb]
  by_cases hlt : a1.toNat < 136
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬ 136 ≤ R.length by omega]
    obtain ⟨hm0, hm1⟩ := hhT (by rw [hLast]; simpa using hlt)
    show hashWords mem (V h.id) = _
    unfold hashWords
    rw [hm0, hm1]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.map_append]
    rw [hOut 0 (by decide), hOut 1 (by decide), hOut 2 (by decide), hOut 3 (by decide)]
    rfl
  · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, show 136 ≤ R.length by omega]
    have hc := hxT (by rw [hmoreb]; simpa using hlt)
    simp only [hsidv, toNat_id _ hid, hCb, List.map_cons, List.cons_append, List.nil_append] at hc
    have htN : (V t.id).toNat = o.toNat + 136 := by
      rw [htv, howv, hc136v, BitVec.toNat_add]; simp; omega
    have ho'N : (V o'.id).toNat = (o.toNat + 136) % 16 := by
      rw [ho'v, BitVec.toNat_and, hc15v, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, htN]
    have hrestN : (V rest.id).toNat = a1.toNat - 136 := by
      rw [hrestv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc136v, hrN]; simp; omega), hrN, hc136v]; rfl
    have hc'V : V c'.id = a0 + BitVec.ofNat 64 ((o.toNat + 136) / 16) := by
      rw [hc'v, hcwv]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [hqv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htN, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    have hcall := hc (by rw [ho'N]; omega) (by rw [hrestN]; omega) (by rw [hzv]; intro h; exact absurd h (by decide))
    rw [hzv, hspwv, hrestN, ho'N, hc'V] at hcall
    have hks : ksOf (out.map fun w => V w.id) = F := by
      apply ks_eq_of_lanes
      intro j hj
      rw [lanesOf_ksOf _ j hj, getD_map_lt _ _ ⟨0⟩ _ _ (by omega), hOut j hj]
    have hmsg : msgOf mem (a0 + BitVec.ofNat 64 ((o.toNat + 136) / 16)) ((o.toNat + 136) % 16) (a1.toNat - 136)
        ((0#64).getLsbD 0) sp = R.drop 136 := by
      rw [hR, msgOf_drop _ _ _ _ _ _ (by omega)]
      simp only [msgOf, show (0#64).getLsbD 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [← streamBytes_cell]
    rw [hks, hmsg] at hcall
    rw [hRl]
    exact hcall

/-! ## 10. An example book -/

/-- The stream of the example book starts at this cell; the salt is in cells `0` and `1`. -/
def commitStreamBase : BitVec 64 := 16#64

/-- `commit_example` (0, entry): on `(pos, len)` the commitment of the run of `len` bytes at byte
`pos` of the stream at cell `commitStreamBase` under the salt at cell `0`; it returns the hash
record. -/
def commitExampleProg : SemM (W .u64) := do
  let pos ← arg0W
  let len ← arg1W
  let lim ← constW (BitVec.ofNat 64 (2 ^ 40))
  requireLtW pos lim
  requireLtW len lim
  let q ← shrW pos 4
  let base ← constW commitStreamBase
  let p ← addW base q
  let m15 ← constW 15#64
  let lo ← andW pos m15
  let sp ← constW 0#64
  let cid ← constW 1#64
  callW cid p len [lo, sp]

def commitExampleSrc : SemSrc := SemM.region 0 "commit_example" 1 commitExampleProg

def commitBook : SemBook :=
  { name := "witnessed_call_value_commit", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [commitExampleSrc] ++ commitSrcs 1 }

def commitExampleC : RegionContract
  | mem, pos, len, [], ret =>
    [(mem ret).1, (mem ret).2, (mem (ret ^^^ 1#64)).1, (mem (ret ^^^ 1#64)).2] =
      leWords4 (valueCommitBytes (streamBytes mem 0#64 0 32) (streamBytes mem commitStreamBase pos.toNat len.toNat))
  | _, _, _, _, _ => True

def commitContracts : BookContracts commitBook := fun k =>
  if k = 0 then commitExampleC else if k = 1 then commitC else if k = 2 then commitBlockC
  else fun _ _ _ _ _ => True

theorem commitExample_satisfies (sponge : SpongeRel) :
    RegionSatisfiesContract commitBook sponge commitContracts commitExampleSrc := by
  unfold commitExampleSrc
  refine regionSatisfiesContract_of_bwp0 commitBook sponge commitContracts 0 "commit_example" 1
    commitExampleProg ?_
  intro mem a0 a1 V es₁ h0 h1
  unfold commitExampleProg
  refine (SemBWP.of_semWP (wp_arg0W _ (by omega))).step ?_
  intro pw n1 es1 _ ⟨hn1e, _, _, _, hpv⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro lw n2 es2 _ ⟨hn2e, _, _, _, hlv⟩
  rw [h0] at hpv
  rw [h1] at hlv
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n3 es3 _ ⟨hn3, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n4 es4 _ ⟨hn4, _, hposlt⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n5 es5 _ ⟨hn5, _, hlenlt⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro q n6 es6 _ ⟨hn6, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro base n7 es7 _ ⟨hn7, hbase, _, hbasev⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p n8 es8 _ ⟨hn8, hp, _, hpv'⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m15 n9 es9 _ ⟨hn9, hm15, _, hm15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n10 es10 _ ⟨hn10, hlo, _, hlov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sp n11 es11 _ ⟨hn11, hsp, _, hspv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n12 es12 _ ⟨hn12, hcid, _, hcidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)).weaken ?_
  intro ret n13 es13 _ ⟨_, _, hcT, _⟩
  have hent : commitContracts 0 = commitExampleC := rfl
  rw [hent]
  show commitExampleC mem a0 a1 [] _
  have hpos : a0.toNat < 2 ^ 40 := by have := hposlt rfl; rw [hpv, hlimv] at this; simpa using this
  have hlen : a1.toNat < 2 ^ 40 := by have := hlenlt rfl; rw [hlv, hlimv] at this; simpa using this
  have hc := hcT rfl rfl
  have hc1 : commitContracts 1 = commitC := rfl
  simp only [hcidv, show (1#64).toNat = 1 from rfl, hc1, List.map_cons, List.map_nil] at hc
  have hloN : (V lo.id).toNat = a0.toNat % 16 := by
    rw [hlov, hpv, hm15v, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hpE : V p.id = commitStreamBase + BitVec.ofNat 64 (a0.toNat / 16) := by
    rw [hpv', hbasev, hqv, hpv]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have := hc (by rw [hloN]; omega) (by rw [hlv]; exact hlen)
  rw [hloN, hlv, hpE, ← streamBytes_cell, hspv] at this
  exact this

-- The facts of `commitBook`'s regions, each checked by the kernel over its own region.
book_facts commitFacts := commitBook

/-- The book passes the anchor gate and makes one row-0 call a target, decided over its regions'
facts (`SemBookFacts.anchors_of_facts`), which compile no region. -/
theorem commitBook_anchors : checkBookAnchors commitBook 0 = true ∧ row0Once commitBook 0 = true :=
  PanZk.Zkvm.SemBookFacts.anchors_of_facts _ _ (by rw [commitFacts_eq]; decide +kernel)

set_option maxRecDepth 8000 in
/-- **Soundness of the example book.** On any heap and any sponge that answers 25-word queries with
`Keccak-p[1600, 12]` (`SemVmLinkChecks.trace_sound_real` gives such a sponge for a trace of this
`turboShake12` book), every run of the entry on `(pos, len)` that ends with status `0` returns a
hash record holding the four little-endian words of `valueCommitBytes salt run`: the salt the 32
bytes at cell `0`, the run bytes `pos .. pos + len` of the stream at cell `commitStreamBase`. -/
theorem commitBook_sound (mem : Heap) (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io)
    (rec : SRec) (hsem : BookSem commitBook mem sponge rec) (hentry : rec.region = 0#64)
    (hcarry : rec.carry = []) (hok : rec.status = 0#64) :
    [(mem rec.ret).1, (mem rec.ret).2, (mem (rec.ret ^^^ 1#64)).1, (mem (rec.ret ^^^ 1#64)).2] =
      leWords4 (valueCommitBytes (streamBytes mem 0#64 0 32)
        (streamBytes mem commitStreamBase rec.arg0.toNat rec.arg1.toNat)) := by
  have h := prove_sembook_sound commitBook 0 commitBook_anchors.1 sponge commitContracts
    (by
      intro src hsrc
      change src ∈ [commitExampleSrc, commitSrc 1, commitBlockSrc 2] at hsrc
      rcases List.mem_cons.mp hsrc with h | h
      · rw [h]; exact commitExample_satisfies sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact commit_satisfies _ 1 (by decide) _ rfl rfl sponge
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact commitBlock_satisfies _ 2 (by decide) _ rfl sponge hsp
      · exact absurd h List.not_mem_nil)
    mem rec hsem hentry hok
  rw [hcarry] at h
  exact h

/-! ## 11. Emission -/

/-- Write `witnessed_call_value_commit.sembook` into `outDir` and print each region's size. -/
def emitCommitBook (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook commitBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_call_value_commit.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_call_value_commit.sembook (name={commitBook.name}, regions={commitBook.regions.length}, bytes={bytes.size})"
  for r in commitBook.regions do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, effects={r.effects.length}"

/-! ## 12. Known answers -/

-- RFC 9861: `TurboSHAKE256` of the empty message, domain byte `0x1F`, 32 bytes.
#guard hexOf (ofU8 (Dsig.Emit.turboShake256List [] 0x1F 32)) =
  "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db"

-- The block form against the byte-at-a-time sponge on messages of every length class: inside one
-- block, ending one byte before a block boundary, on a boundary, and across three blocks.
#guard [0, 1, 103, 104, 135, 136, 137, 300].all fun len =>
  let msg := toU8 ((List.range 32).map (fun i => (7 * i + 3) % 256) ++ (List.range len).map (fun i => (i * i + 1) % 256))
  Dsig.Emit.turboShake256List msg 0x2A 32 = squeezeByteList 32 0 (absorbFin 0x2A (msg.length / 136) {} msg)

end PanZk.WitnessedCall.Text

#assert_std_axioms PanZk.WitnessedCall.Text.commit_satisfies
  PanZk.WitnessedCall.Text.commitBlock_satisfies PanZk.WitnessedCall.Text.commitExample_satisfies
  PanZk.WitnessedCall.Text.commitBook_sound PanZk.WitnessedCall.Text.commitBook_anchors
  PanZk.WitnessedCall.Text.perm_lane PanZk.WitnessedCall.Text.turboShake_eq
  PanZk.WitnessedCall.Text.leWords4_valueCommit
  PanZk.WitnessedCall.valueCommitBytes_eq_zkSegmentCommit

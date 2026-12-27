-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRules
import PanZk.Zkvm.SolanaSquaredBook.ClosedPaid
import PanZk.Zkvm.SbpfSparseSound.Statement
import Dsig.Tactics.StdAxioms

/-!
# Region soundness for the outer regions of `sbpfEvidenceBook` (regions 24..28)

Proves `SemBWP` contracts for:
* Region 26 (`touches`): every dictionary entry hashes into `rowChain` and matches `dense`
  on active input words (and starts at `0` on stack/heap/expansion gaps).
* Regions 27 & 28 (`project false`, `project true`): constructs the exact `EvItem` list,
  proves `Nodup` write keys, `EvItem.In`, `EvItem.posted ∈ items`, `ChainIn`, written
  dictionary membership, and non-mutable word preservation for both `crossing-counter-sbf`
  and `spl_token.so` `TransferChecked`.
* Region 25 (`runOne`): induction over `1..64` runs, pairing the relocated sparse call
  (region 0), `touches`, `executionRoot`, `programRoot`, and `project` into `JoinedRun`.
* Region 24 (`entry`): authenticates the instance opening (`hereM`), manifest (`program/v2`
  and `chain/v1`), feature-set check (`features = 0`), shared `opTabBoth` (region 29), and
  the `1..64` claim stretch from `pre` to `post` returning `[count]`.
-/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs bwp_sameL)
open PanZk.Zkvm.SbpfWordSem (Dig)
open PanZk.Zkvm.SbpfChipletSound (Touched)
open PanZk.Zkvm.SbpfSparseSound (rowChain)

set_option autoImplicit false

/-! ## Digest conversions & shared specs -/

def dgToDig (d : Dg) : Dig := (d.a, d.b, d.c, d.d)
def digToDg (d : Dig) : Dg := ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩

def compToH (H : Comp) : Dig → Dig → Dig :=
  fun x y => dgToDig (H (digToDg x) (digToDg y))

theorem digToDg_dgToDig (d : Dg) : digToDg (dgToDig d) = d := rfl
theorem dgToDig_digToDg (d : Dig) : dgToDig (digToDg d) = d := rfl

theorem isHash_of_isComp {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    SbpfChipletSound.IsHash (compToH H) sponge :=
  ⟨fun a b r h => by
    rcases r with ⟨r1, r2, r3, r4⟩
    have ⟨e, _⟩ := hs (digToDg a) (digToDg b) (digToDg (r1, r2, r3, r4)) h
    exact congrArg dgToDig e⟩

theorem recAt_eq_digToDg (mem : Heap) (p : Word) :
    recAt mem p = digToDg (SbpfChipletSound.rec4 mem p) := rfl

theorem dgToDig_recAt (mem : Heap) (p : Word) :
    dgToDig (recAt mem p) = SbpfChipletSound.rec4 mem p := rfl

def tokenIdSpec : Dg :=
  ⟨0x93a165d7e1f6dd06#64, 0xac79ebce46e1cbd9#64, 0x91375b5fed85b41c#64, 0xa900ff7e85f58c3a#64⟩

def bridgeIdSpec : Dg :=
  headDgOf (literalWords "SolanaSquared bridge program v1.").2

/-- Materialized 25-word Keccak-p[1600, 12] round (linear in rounds for fast `decide +kernel`). -/
def keccakRoundList (rc : Word) (st : List Word) : List Word :=
  let c := (List.range 5).map fun x =>
    st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^ st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64
  let d := (List.range 5).map fun x =>
    c.getD ((x + 4) % 5) 0#64 ^^^ (c.getD ((x + 1) % 5) 0#64).rotateLeft 1
  let th := (List.range 25).map fun l => st.getD l 0#64 ^^^ d.getD (l % 5) 0#64
  let rp := (List.range 25).map fun i =>
    let src := Dsig.Emit.MlDsa.piSrc i
    (th.getD src 0#64).rotateLeft (Dsig.Compiler.SlabKeccak.rhoOff src)
  (List.range 25).map fun i =>
    (rp.getD i 0#64 ^^^ (~~~ rp.getD ((i + 1) % 5 + 5 * (i / 5)) 0#64 &&& rp.getD ((i + 2) % 5 + 5 * (i / 5)) 0#64)) ^^^
      (if i = 0 then rc else 0#64)

def keccakRoundsList : Nat → List Word → List Word
  | 0, st => st
  | n + 1, st => keccakRoundList (Dsig.Compiler.SlabKeccak.rc12 n) (keccakRoundsList n st)

private theorem piSrc_lt (i : Nat) (_hi : i < 25) : Dsig.Emit.MlDsa.piSrc i < 25 := by
  unfold Dsig.Emit.MlDsa.piSrc; omega

private theorem keccakRoundList_eq (rc : Word) (st : List Word) :
    keccakRoundList rc st = (List.range 25).map (Dsig.Compiler.SlabKeccak.keccakRoundBV rc (fun j => st.getD j 0#64)) := by
  unfold keccakRoundList
  apply List.map_congr_left
  intro i hi
  have hi25 : i < 25 := List.mem_range.1 hi
  have hget : ∀ (k : Nat) (f : Nat → Word) (j : Nat), j < k → ((List.range k).map f).getD j 0#64 = f j := by
    intro k f j hj
    simp [List.getD_eq_getElem?_getD, hj]
  have hth : ∀ l < 25,
      ((List.range 25).map fun l => st.getD l 0#64 ^^^
        ((List.range 5).map fun x =>
          ((List.range 5).map fun x => st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^ st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64).getD ((x + 4) % 5) 0#64 ^^^
          (((List.range 5).map fun x => st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^ st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64).getD ((x + 1) % 5) 0#64).rotateLeft 1).getD (l % 5) 0#64).getD l 0#64 =
      Dsig.Compiler.SlabKeccak.thetaLimb (fun j => st.getD j 0#64) l := by
    intro l hl
    rw [hget 25 _ l hl, hget 5 _ (l % 5) (by omega), hget 5 _ ((l % 5 + 4) % 5) (by omega), hget 5 _ ((l % 5 + 1) % 5) (by omega)]
    rfl
  have hrp : ∀ j < 25,
      ((List.range 25).map fun i =>
        (((List.range 25).map fun l => st.getD l 0#64 ^^^
          ((List.range 5).map fun x =>
            ((List.range 5).map fun x => st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^ st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64).getD ((x + 4) % 5) 0#64 ^^^
            (((List.range 5).map fun x => st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^ st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64).getD ((x + 1) % 5) 0#64).rotateLeft 1).getD (l % 5) 0#64).getD (Dsig.Emit.MlDsa.piSrc i) 0#64).rotateLeft (Dsig.Compiler.SlabKeccak.rhoOff (Dsig.Emit.MlDsa.piSrc i))).getD j 0#64 =
      Dsig.Compiler.SlabKeccak.rhoPiLimb (fun j => st.getD j 0#64) j := by
    intro j hj
    rw [hget 25 _ j hj, hth _ (piSrc_lt j hj)]
    rfl
  rw [hrp i hi25, hrp _ (by omega), hrp _ (by omega)]
  rfl

private theorem keccakRoundBV_congr (rc : Word) {f g : Nat → Word} (h : ∀ j < 25, f j = g j) :
    ∀ i < 25, Dsig.Compiler.SlabKeccak.keccakRoundBV rc f i = Dsig.Compiler.SlabKeccak.keccakRoundBV rc g i := by
  have hcol : ∀ x < 5, Dsig.Compiler.SlabKeccak.colParity f x = Dsig.Compiler.SlabKeccak.colParity g x := fun x hx => by
    unfold Dsig.Compiler.SlabKeccak.colParity
    rw [h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega), h (x + 15) (by omega), h (x + 20) (by omega)]
  have hth : ∀ l < 25, Dsig.Compiler.SlabKeccak.thetaLimb f l = Dsig.Compiler.SlabKeccak.thetaLimb g l := fun l hl => by
    unfold Dsig.Compiler.SlabKeccak.thetaLimb
    rw [h l hl, hcol _ (by omega), hcol _ (by omega)]
  have hrp : ∀ i < 25, Dsig.Compiler.SlabKeccak.rhoPiLimb f i = Dsig.Compiler.SlabKeccak.rhoPiLimb g i := fun i hi => by
    unfold Dsig.Compiler.SlabKeccak.rhoPiLimb
    rw [hth _ (piSrc_lt i hi)]
  intro i hi
  unfold Dsig.Compiler.SlabKeccak.keccakRoundBV
  rw [hrp i hi, hrp _ (by omega), hrp _ (by omega)]

private theorem keccakRoundsList_eq (n : Nat) (st : List Word) (hlen : st.length = 25) :
    (List.range 25).map (Dsig.Compiler.SlabKeccak.keccakRounds n (fun j => st.getD j 0#64)) =
    keccakRoundsList n st := by
  induction n with
  | zero =>
    unfold Dsig.Compiler.SlabKeccak.keccakRounds keccakRoundsList
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, h2]
  | succ k ih =>
    rw [Dsig.Compiler.SlabKeccak.keccakRounds_succ, keccakRoundsList, keccakRoundList_eq]
    apply List.map_congr_left
    intro i hi
    refine keccakRoundBV_congr _ (fun j hj => ?_) i (List.mem_range.1 hi)
    rw [← ih, List.getD_eq_getElem?_getD]
    simp [hj]

/-- `dataHashSpec Dg.zero (0, [])` equals `Book.emptyData` (the System empty-account digest). -/
theorem dataHash_empty : dataHashSpec Dg.zero (0, []) = emptyData := by
  have hp12 : ∀ st : List Word, st.length = 25 → p12List st = keccakRoundsList 12 st := fun st hlen => by
    unfold p12List Dsig.Compiler.SlabKeccak.keccakP12
    exact keccakRoundsList_eq 12 st hlen
  unfold dataHashSpec framedSpec spongeSpec absorbSpec
  have heq : (packSpec (framePartsSpec (literalWords "solana-squared.account/v1" :: [(32, Dg.zero.words), (1, [0#64]), (0, [])]) ++ [(1, [BitVec.ofNat 64 31])])).1 = 91 := by decide +kernel
  dsimp only
  rw [heq]
  simp only [show (91 + 135) / 136 = 1 by decide, absorbSpec, show (31 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hp12 _ (by decide +kernel)]
  decide +kernel

def dictRowAt (mem : Heap) (dict : Word) (i : Nat) : Touched :=
  let atRow := dict + (BitVec.ofNat 64 i <<< 1)
  let addr := (mem atRow).1 &&& ~~~7#64
  let old := (mem atRow).2
  let last := (mem (atRow + 1#64)).1
  let new := (mem (dict + (last <<< 1))).2
  ⟨addr, old, new⟩

def dictRowsFrom (mem : Heap) (dict : Word) : Nat → Nat → List Touched
  | _, 0 => []
  | i, m + 1 => dictRowAt mem dict i :: dictRowsFrom mem dict (i + 1) m

theorem dictRowsFrom_length (mem : Heap) (dict : Word) :
    ∀ (i m : Nat), (dictRowsFrom mem dict i m).length = m
  | _, 0 => rfl
  | i, m + 1 => by simp [dictRowsFrom, dictRowsFrom_length mem dict (i + 1) m]

def touchMatches (mem : Heap) (dense ver : Word) (t : Touched) : Prop :=
  let isInput := decide (t.addr >>> 32 = 4#64)
  let pos := (t.addr &&& 0xffffffff#64) >>> 3
  let spl := decide (ver = 0#64)
  let gaps := if spl then [33, 56, 89, 101] else [17, 29]
  let idx := inputIndexSpec pos gaps
  let lim := if spl then 109 else 36
  let active := isInput && !idx.2 && decide (idx.1.toNat < lim)
  (active = true → t.before = (mem (dense + idx.1)).1 ∧ t.after = (mem (dense + idx.1)).2) ∧
  (active = false → t.before = 0#64)

/-- What region 26 (`touches`) establishes for indices `i ..< n`. -/
def TouchesOk (H : Comp) (mem : Heap) (i n dict dense ver : Word) (acc : Dg) (ret : Word) : Prop :=
  i.toNat < n.toNat →
    dgToDig (recAt mem ret) = rowChain (compToH H) i.toNat (dgToDig acc) (dictRowsFrom mem dict i.toNat (n.toNat - i.toNat)) ∧
    ∀ k, i.toNat ≤ k → k < n.toNat → touchMatches mem dense ver (dictRowAt mem dict k)

/-- What region 29 (`opTabBoth`) establishes for both v0 and v3 opcode tables. -/
def OpTabBothOk (mem : Heap) (tabV0 tabV3 : Word) : Prop :=
  ∀ j < 256,
    (mem (tabV0 + BitVec.ofNat 64 j)).1 = (SbpfChiplets.opTable.getD j []).getD 0 0#64 ∧
    (mem (tabV3 + BitVec.ofNat 64 j)).1 = (SbpfChiplets.opTable.getD j []).getD 3 0#64

/-- Pure word list read by `cellsM p k`. -/
def heapWords (mem : Heap) (p : Word) : Nat → List Word
  | 0 => []
  | k + 1 => (mem p).1 :: (mem p).2 :: heapWords mem (p + 1#64) k

theorem heapWords_length (mem : Heap) (p : Word) : ∀ k, (heapWords mem p k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [heapWords, heapWords_length mem (p + 1#64) k]; omega

theorem heapWords_getD (mem : Heap) : ∀ (p : Word) (k j : Nat), j < k →
    (heapWords mem p k).getD (2 * j) 0#64 = (mem (p + BitVec.ofNat 64 j)).1 ∧
    (heapWords mem p k).getD (2 * j + 1) 0#64 = (mem (p + BitVec.ofNat 64 j)).2
  | _, 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | p, k + 1, 0, _ => by simp [heapWords]
  | p, k + 1, j + 1, hj => by
    have ih := heapWords_getD mem (p + 1#64) k j (by omega)
    have hadd : p + 1#64 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [hadd] at ih
    simpa [heapWords, show 2 * (j + 1) = (2 * j) + 2 by omega, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using ih

def headDgAt (mem : Heap) (p : Word) : Dg :=
  ⟨(mem p).1, (mem p).2, (mem (p + 1#64)).1, (mem (p + 1#64)).2⟩

theorem headDgOf_heapWords2 (mem : Heap) (p : Word) :
    headDgOf (heapWords mem p 2) = headDgAt mem p := rfl

def denseBefore (mem : Heap) (dense : Word) (m : Nat) : List Word :=
  (List.range m).map fun j => (mem (dense + BitVec.ofNat 64 j)).1

def denseAfter (mem : Heap) (dense : Word) (m : Nat) : List Word :=
  (List.range m).map fun j => (mem (dense + BitVec.ofNat 64 j)).2

/-- Pure spec for `programRoot` given header words and roots. -/
def programRootSpec (H : Comp) (codeTag ver slots entryPc roLen textVaddr roVaddr roTag gaps : Word)
    (codeRoot roRoot : Dg) : Dg :=
  let top := H codeRoot roRoot
  let seed := H ⟨codeTag, ver, slots, entryPc⟩ ⟨roLen, textVaddr, roVaddr, (roTag <<< 1) + gaps⟩
  H seed top

/-- Pure spec for `executionRoot` matching `SbpfSparseSound.sparseRoot` with `salt = zeroD`, `tape = []`, `exit = 0`. -/
def executionRootSpec (H : Comp) (program words : Dg) (stk len cu n : Word) : Dg :=
  let h0 := H ⟨SbpfZkExec.domSbpfRegs, 0x400000000#64, 0#64, 0#64⟩ Dg.zero
  let h1 := H h0 ⟨0#64, 0#64, 0x200001000#64, 0#64⟩
  let regs := H h1 ⟨stk, 32768#64, len, 1#64⟩
  let dom := SbpfChiplets.domSbpfCalls
  let tape := H (H ⟨dom, 0#64, 0#64, 0#64⟩ Dg.zero) ⟨1#64, dom, 0#64, 0#64⟩
  let both := H (H program regs) (H words tape)
  H (H both ⟨SbpfSparse.domSparse, 0#64, cu, n⟩) Dg.zero

/-- Pure spec for a posted transaction digest. -/
def postedTxSpec (H : Comp) (spl : Bool) (keys : List Dg) (program life : Dg) (ix : Nat × List Word) : Dg :=
  let head : Word := BitVec.ofNat 64 (if spl then 0x05020001 else 0x03010001)
  let advice : Nat × List Word := if spl then (8, [0x0a00020301040401#64]) else (6, [0x010001020201#64])
  let ks := (keys ++ [program, life]).map fun d => (32, d.words)
  let payload := spongeSpec 1 ([literalWords "SSQPLD01", (4, [head])] ++ ks ++ [advice, ix])
  chain H (H (headDgOf payload) Dg.zero :: keys)

/-- Check-account conditions on a dense before-word slice `a`. -/
structure AccountChecked (a : List Word) (start len flags : Nat) (owner : Dg) : Prop where
  flags_eq : a.getD start 0#64 = BitVec.ofNat 64 flags
  owner_eq : headDgOf (a.drop (start + 5)) = owner
  lam_lt : (a.getD (start + 9) 0#64).toNat < 2 ^ 62
  len_eq : a.getD (start + 10) 0#64 = BitVec.ofNat 64 len
  rent_eq : a.getD (start + 11 + (len + 7) / 8) 0#64 = 0xffffffffffffffff#64

/-- Complete meaning of region 27 (`spl = false`, counter) or region 28 (`spl = true`, SPL TransferChecked). -/
structure ProjectOk (H : Comp) (Q : Asked) (mem : Heap) (spl : Bool) (p dict n ret : Word) where
  a : List Word
  b : List Word
  len_a : a.length = if spl then 109 else 36
  len_b : b.length = if spl then 109 else 36
  mem_ab : ∀ j < (if spl then 109 else 36),
    a.getD j 0#64 = (mem (p + 5#64 + BitVec.ofNat 64 j)).1 ∧
    b.getD j 0#64 = (mem (p + 5#64 + BitVec.ofNat 64 j)).2 ∧
    (¬ (if spl then [1, 20, 34, 57, 76, 90] else [1, 16, 18]).contains j →
      (mem (p + 5#64 + BitVec.ofNat 64 j)).1 = (mem (p + 5#64 + BitVec.ofNat 64 j)).2)
  program : Dg
  program_eq : program = headDgAt mem (if spl then 20#64 else 11#64)
  counter_prog : Dg
  counter_eq : counter_prog = headDgAt mem 11#64
  slot : Word
  slot_eq : slot = (mem (p + 1#64)).1
  nonce : Word
  nonce_eq : nonce = (mem (p + 1#64)).2
  life : Dg
  life_eq : life = ⟨(mem 4#64).2, (mem 5#64).1, (mem 5#64).2, nonce⟩
  payer : Dg
  payer_eq : payer = headDgOf (a.drop ((if spl then 90 else 18) + 1))
  src : Dg
  src_eq : src = headDgOf (a.drop 2)
  keys : List Dg
  keys_eq : keys = if spl then [payer, src, headDgOf (a.drop 58), headDgOf (a.drop 35)] else [payer, src]
  keys_nodup : keys.Nodup
  keys_apart : ∀ k ∈ keys, ∀ f ∈ [Dg.zero, counter_prog, tokenIdSpec, bridgeIdSpec], k ≠ f
  payer_chk : AccountChecked a (if spl then 90 else 18) 0 0x101ff Dg.zero
  payer_lam : Word
  payer_lam_eq : payer_lam = a.getD ((if spl then 90 else 18) + 9) 0#64
  payer_fee_lt : payer_lam.toNat < (payer_lam + feeW).toNat ∧ (payer_lam + feeW).toNat < 2 ^ 62
  num_accounts : a.getD 0 0#64 = BitVec.ofNat 64 (if spl then 4 else 2)
  ix : Nat × List Word
  tail_eq : a.drop ((if spl then 90 else 18) + 12) = (packSpec [(8, [BitVec.ofNat 64 ix.1]), ix, (32, program.words)]).2
  tx : Dg
  tx_eq : tx = postedTxSpec H spl keys program life ix
  items : List EvItem
  items_nodup : ((items.filterMap EvItem.write?).map (·.1)).Nodup
  items_in : ∀ x ∈ items, x.In H Q tx
  items_posted : EvItem.posted ∈ items
  claim_in : ChainIn H Q Dg.zero (evBlocks H tx slot feeW items)
  claim_eq : recAt mem ret = chain H (evBlocks H tx slot feeW items)
  branch :
    if spl then
      let amount := (mem (p + 3#64)).1
      let decimals := (mem (p + 3#64)).2
      let w0 := (mem (p + 4#64)).1
      let w1 := (mem (p + 4#64)).2
      let mint := headDgOf (a.drop 35)
      let dst := headDgOf (a.drop 58)
      let entry := chain H [mint, ⟨2#64, 0#64, 0#64, 0#64⟩]
      let sData := (a.drop 12).take 21
      let dData := (a.drop 68).take 21
      let mData := (a.drop 45).take 11
      let mSupply := (mData.getD 4 0#64 >>> 32) ||| (mData.getD 5 0#64 <<< 32)
      let mDataZero := (mData.set 4 (mData.getD 4 0#64 &&& 0xffffffff#64)).set 5 (mData.getD 5 0#64 &&& 0xffffffff00000000#64)
      decimals.toNat < 256 ∧
      ix = packSpec [(1, [12#64]), (8, [amount]), (1, [decimals])] ∧
      w0.toNat < n.toNat ∧ (dictRowAt mem dict w0.toNat).addr = BitVec.ofNat 64 (0x400000000 + 8 * 20) ∧
      w1.toNat < n.toNat ∧ (dictRowAt mem dict w1.toNat).addr = BitVec.ofNat 64 (0x400000000 + 8 * (76 + 2 * 1280)) ∧
      0 < entry.a.toNat ∧ entry.a >>> 48 ≠ 0x351d#64 ∧
      headDgOf (a.drop 16) = payer ∧
      AccountChecked a 1 165 0x100ff program ∧
      headDgOf sData = mint ∧ (sData.getD 20 0#64).toNat < 2 ^ 40 ∧
      sData.getD 13 0#64 >>> 32 = 1#64 ∧ sData.getD 14 0#64 &&& 255#64 = 0#64 ∧
      (a.getD 20 0#64).toNat < 2 ^ 62 ∧ (b.getD 20 0#64).toNat < 2 ^ 62 ∧
      AccountChecked a 57 165 0x100ff program ∧
      headDgOf dData = mint ∧ (dData.getD 20 0#64).toNat < 2 ^ 40 ∧
      dData.getD 13 0#64 >>> 32 = 1#64 ∧ dData.getD 14 0#64 &&& 255#64 = 0#64 ∧
      (a.getD 76 0#64).toNat < 2 ^ 62 ∧ (b.getD 76 0#64).toNat < 2 ^ 62 ∧
      AccountChecked a 34 82 0xff program ∧
      mSupply.toNat < 2 ^ 62 ∧ (mData.getD 10 0#64).toNat < 65536 ∧
      items = [
        .posted,
        .write payer (some (wallet (payer_lam + feeW))) (wallet payer_lam),
        .write src (some (tokens (a.getD 10 0#64) entry.a (a.getD 20 0#64) (dataHashSpec program (165, sData.set 8 0#64))))
                   (tokens (a.getD 10 0#64) entry.a (b.getD 20 0#64) (dataHashSpec program (165, sData.set 8 0#64))),
        .write dst (some (tokens (a.getD 66 0#64) entry.a (a.getD 76 0#64) (dataHashSpec program (165, dData.set 8 0#64))))
                   (tokens (a.getD 66 0#64) entry.a (b.getD 76 0#64) (dataHashSpec program (165, dData.set 8 0#64))),
        .write mint (some (.mint (a.getD 43 0#64).toNat entry.a mSupply.toNat (wide (dataHashSpec program (82, mDataZero)))))
                    (.mint (a.getD 43 0#64).toNat entry.a mSupply.toNat (wide (dataHashSpec program (82, mDataZero))))
      ]
    else
      let mark := (mem (p + 2#64)).2
      let amount := (mem (p + 3#64)).1
      let w0 := (mem (p + 4#64)).1
      0 < amount.toNat ∧ amount.toNat < 256 ∧
      ix = (1, [amount]) ∧
      w0.toNat < n.toNat ∧ (dictRowAt mem dict w0.toNat).addr = BitVec.ofNat 64 (0x400000000 + 8 * 16) ∧
      AccountChecked a 1 40 0x100ff program ∧
      headDgOf (a.drop 12) = payer ∧
      items = [
        .posted,
        .write payer (some (wallet (payer_lam + feeW))) (wallet payer_lam),
        .write src (some (.svm (a.getD 10 0#64).toNat none (wide (guestHashSpec mark program payer (a.getD 16 0#64)))))
                   (.svm (a.getD 10 0#64).toNat none (wide (guestHashSpec mark program payer (b.getD 16 0#64))))
      ]

/-- Complete meaning of one run checked by region 25 (`runOne`). -/
structure JoinedRun (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (SparseOk : Heap → SpongeRel → Word → Word → Prop) (tabV0 tabV3 : Word) where
  p : Word
  base : Word
  cu : Word
  cu_le : cu.toNat ≤ 200000
  spl : Bool
  ver : Word
  ver_eq : ver = if spl then 0#64 else 3#64
  base_even : base &&& 1#64 = 0#64
  base_lt : base.toNat < 2 ^ 31
  hdr : List Word
  hdr_eq : hdr = heapWords mem base 31
  ver_hdr : ver = hdr.getD 1 0#64
  tab_eq : base + hdr.getD 25 0#64 = if spl then tabV0 else tabV3
  n : Word
  n_eq : n = hdr.getD 18 0#64
  n_pos : 0 < n.toNat
  dict : Word
  dict_eq : dict = base + hdr.getD 19 0#64
  len : Word
  len_eq : len = BitVec.ofNat 64 (if spl then 8 * (103 + 4 * 1280) + 42 else 8 * (31 + 2 * 1280) + 33)
  stk : Word
  stk_pos : 0 < stk.toNat
  stk_le : stk.toNat ≤ 262144
  stk_aligned : stk &&& 4095#64 = 0#64
  cfg_words : (hdr.drop 37).take 6 =
    [if spl then 0x100000000#64 else 0#64, if spl then 1#64 else 0#64, stk, 32768#64, len, 1#64]
  budget_eq : hdr.getD 24 0#64 = 200000#64
  tape_cells_eq : hdr.getD 45 0#64 = 1#64
  salt_zero : hdr.drop 58 = [0#64, 0#64, 0#64, 0#64]
  regs_eq : (hdr.drop 8).take 10 = [0x400000000#64] ++ List.replicate 8 0#64 ++ [0x200001000#64]
  image : List Word
  image_eq : image = heapWords mem (if spl then 22#64 else 13#64) 7
  image_shape : image.take 4 = [ver, hdr.getD 3 0#64, hdr.getD 2 0#64, hdr.getD 6 0#64]
  roots : List Word
  roots_eq : roots = heapWords mem (base + hdr.getD 4 0#64) 4
  image_roots : (image.drop 4).take 8 = roots
  image_stk : image.getD 12 0#64 = stk
  image_text : image.getD 13 0#64 = hdr.getD 36 0#64
  codeTag : Word
  roTag : Word
  codeTag_eq : codeTag = leavesSpec (hdr.getD 3 0#64) 3 <<< 1
  roTag_eq : roTag = leavesSpec (hdr.getD 6 0#64) 6 + (leavesSpec (hdr.getD 6 0#64) 6 <<< 1)
  tags_eq : (hdr.drop 52).take 2 = [codeTag, roTag]
  progD : Dg
  progD_eq : progD = programRootSpec H codeTag ver (hdr.getD 3 0#64) (hdr.getD 2 0#64) (hdr.getD 6 0#64)
    (hdr.getD 36 0#64) (hdr.getD 37 0#64) roTag (if spl then 1#64 else 0#64) (headDgOf roots) (headDgOf (roots.drop 4))
  sparseRet : Word
  sparseRan : SparseOk mem sponge base sparseRet
  rowsRet : Word
  touches : TouchesOk H mem 0#64 n dict (p + 5#64) ver Dg.zero rowsRet
  root_eq : recAt mem (base + sparseRet) = executionRootSpec H progD (recAt mem rowsRet) stk len cu n
  claimRet : Word
  proj : ProjectOk H Q mem spl p dict n claimRet
  claim : Dg
  claim_eq : claim = recAt mem claimRet

/-- What region 25 (`runOne`) establishes for a stretch of `remaining` runs. -/
def RunsOk (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (SparseOk : Heap → SpongeRel → Word → Word → Prop) (remaining : Word) (acc : Dg) (tabV0 tabV3 ret : Word) : Prop :=
  0 < remaining.toNat →
    ∃ runs : List (JoinedRun H Q mem sponge SparseOk tabV0 tabV3),
      runs.length = remaining.toNat ∧
      ChainIn H Q acc (runs.map (·.claim)) ∧
      chainFrom H acc (runs.map (·.claim)) = recAt mem ret

/-- Exact 11 concrete 25-word Keccak-p12 inputs evaluated by `entry`:
2 from `solanaBlocks`, 2 from `instanceBlocks`, 2 from `program/v2` (counter),
2 from `program/v2` (SPL), and 3 from `chain/v1`. -/
def entryKeccakStates (idWords chWords bookWords counterImg splImg : List Word) (profile : Word) : List (List Word) :=
  let solB := solanaBlocks (d50OfList idWords) (d50OfList chWords)
  let instB := instanceBlocks (headD50 (twoBlocks p12List solB)) bookWords
  let cntParts := ((List.range 4).map fun i => (32, (counterImg.drop (4 * i)).take 4)) ++
    [(8, [counterImg.getD 16 0#64]), (8, [counterImg.getD 17 0#64])]
  let splParts := ((List.range 4).map fun i => (32, (splImg.drop (4 * i)).take 4)) ++
    [(8, [splImg.getD 16 0#64]), (8, [splImg.getD 17 0#64])]
  let chParts := [(50, idWords), (0, []), (0, []),
    packSpec [(50, programNameSpec counterImg), (50, programNameSpec splImg)],
    (32, tokenIdSpec.words), (1, [profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])]
  twoBlocksStates solB ++ twoBlocksStates instB ++
    framedStates "solana-squared.program/v2" cntParts ++
    framedStates "solana-squared.program/v2" splParts ++
    framedStates "solana-squared.chain/v1" chParts

/-- What region 24 (`entry`) establishes: authenticated manifest + shared opcode tables + `1..64` runs. -/
structure EntryOk (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (SparseOk : Heap → SpongeRel → Word → Word → Prop) (pre inst ret : Word → Dg) (retPtr : Word) where
  count : Word
  count_pos : 0 < count.toNat
  count_le : count.toNat < 65
  here : Word × Word × Word
  runsHere : RunsHere p12List (inst 0#64) here
  opening : List Word
  opening_eq : opening = heapWords mem 1#64 7
  bookWords : List Word
  bookWords_eq : bookWords = heapWords mem 8#64 3
  id_g_lt : (opening.getD 6 0#64).toNat < 2 ^ 16
  ch_g_lt : (opening.getD 13 0#64).toNat < 2 ^ 16
  inst_eq : inst 0#64 = instanceOfOpening (opening.take 7) (opening.drop 7) bookWords
  counterImg : List Word
  counterImg_eq : counterImg = heapWords mem 11#64 9
  splImg : List Word
  splImg_eq : splImg = heapWords mem 20#64 9
  profile : Word
  profile_lt : profile.toNat < 4
  features_zero : (mem 29#64).2 = 0#64
  sponge_queried : ∀ s ∈ entryKeccakStates (opening.take 7) (opening.drop 7) bookWords counterImg splImg profile,
    s.length = 25 ∧ sponge (s ++ p12List s)
  tabV0 : Word
  tabV3 : Word
  tabV0_lt : tabV0.toNat < 2 ^ 31 - 256
  tabV3_lt : tabV3.toNat < 2 ^ 31 - 256
  opTab : OpTabBothOk mem tabV0 tabV3
  counter_v3 : counterImg.getD 4 0#64 = 3#64
  spl_v0 : splImg.getD 4 0#64 = 0#64
  spl_id : headDgOf splImg = tokenIdSpec
  counter_apart : headDgOf counterImg ≠ tokenIdSpec ∧ headDgOf counterImg ≠ Dg.zero ∧ headDgOf counterImg ≠ bridgeIdSpec
  chain_match : framedSpec "solana-squared.chain/v1"
    [(50, opening.take 7), (0, []), (0, []),
     packSpec [(50, programNameSpec counterImg), (50, programNameSpec splImg)],
     (32, tokenIdSpec.words), (1, [profile]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])] = opening.drop 7
  runs : List (JoinedRun H Q mem sponge SparseOk tabV0 tabV3)
  runs_len : runs.length = count.toNat
  chain_in : ChainIn H Q (pre 0#64) (runs.map (·.claim))
  chain_eq : chainFrom H (pre 0#64) (runs.map (·.claim)) = recAt mem (mem retPtr).1
  out_count : (mem (mem retPtr).2).1 = count
  out_zero : (mem (mem retPtr).2).2 = 0#64

/-! ## BWP rules for `ifW`, `cellsM`, and the remaining `SbpfEvidence` helpers -/

section Helpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem below_mono {l : List (W .u64)} {a b : Nat} (h : Below l a) (hle : a ≤ b) : Below l b :=
  fun w hw => Nat.lt_of_lt_of_le (h w hw) hle

private theorem vs_getD_z (V : Nat → Word) {l : List (W .u64)} {z : W .u64} (hz : V z.id = 0#64) (i : Nat) :
    V (l.getD i z).id = (vs V l).getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, vs, List.getElem?_map]
  cases l[i]? with
  | none => exact hz
  | some _ => rfl

private theorem idx_lt {l : List (W .u64)} (hl : Below l n) (h0 : 0 < n) (i : Nat) : (idx l i).id < n := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact h0
  | some w => exact hl w (List.mem_of_getElem? h)

private theorem idx_v (l : List (W .u64)) {i : Nat} (hi : i < l.length) :
    V (idx l i).id = (vs V l).getD i 0#64 := by
  unfold idx
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, vs, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some]

private theorem headD_lt' {l : List (W .u64)} (hl : Below l n) (h4 : 4 ≤ l.length) : (headD l).Lt n := by
  match l, h4 with
  | a :: b :: c :: d :: _, _ =>
    exact ⟨hl a (by simp), hl b (by simp), hl c (by simp), hl d (by simp)⟩

private theorem headD_v' {l : List (W .u64)} (h4 : 4 ≤ l.length) : (headD l).v V = headDgOf (vs V l) := by
  match l, h4 with
  | _ :: _ :: _ :: _ :: _, _ => rfl

private theorem drop_lt {l : List (W .u64)} (hl : Below l n) (k : Nat) : Below (l.drop k) n :=
  fun w hw => hl w (List.mem_of_mem_drop hw)

private theorem take_lt {l : List (W .u64)} (hl : Below l n) (k : Nat) : Below (l.take k) n :=
  fun w hw => hl w (List.mem_of_mem_take hw)

private theorem set_lt : ∀ (l : List (W .u64)) (x : W .u64) (i : Nat),
    Below l n → x.id < n → Below (l.set i x) n
  | [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | _ :: tl, x, 0, hl, hx => fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hx
      · exact hl w (List.mem_cons_of_mem _ hw)
  | hd :: tl, x, i + 1, hl, hx => fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hl w List.mem_cons_self
      · exact set_lt tl x i (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hx w hw

theorem bwp_sameL_eq (gT : gVal = true) {xs ys : List (W .u64)} (hx : Below xs n) (hy : Below ys n)
    (hlen : xs.length = ys.length) :
    SemBWP mem sponge CallOk V g gVal n es (MlDsaBook.sameL xs ys)
      (fun _ n' _ => n ≤ n' ∧ vs V xs = vs V ys) := by
  refine (bwp_sameL gT xs ys hx hy).weaken fun _ n' _ _ ⟨hle, hall⟩ => ⟨hle, ?_⟩
  refine List.ext_getElem (by simp [vs, hlen]) fun i h1 h2 => ?_
  have hi1 : i < xs.length := by simpa [vs] using h1
  have hi2 : i < ys.length := by simpa [vs] using h2
  have h := hall i hi1 hi2
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using h

theorem bwp_ifW {cond : W .mask} {tBr fBr : SemM (W .u64)} {Q1 Q2 : W .u64 → Nat → ESt → Prop}
    (hc : cond.id < n)
    (ht : ∀ (g1 : W .mask) (n1 : Nat) (es1 : ESt), n < n1 → g1.id < n1 →
      SemBWP mem sponge CallOk V g1 (gVal && (V cond.id).getLsbD 0) n1 es1 tBr Q1)
    (hf : ∀ (tv : W .u64) (n2 : Nat) (es2 : ESt), Q1 tv n2 es2 →
      ∀ (g2 : W .mask) (n3 : Nat) (es3 : ESt), n2 < n3 → g2.id < n3 →
      SemBWP mem sponge CallOk V g2 (gVal && !((V cond.id).getLsbD 0)) n3 es3 fBr Q2)
    (hQ1 : ∀ tv n2 es2, Q1 tv n2 es2 → n < n2 ∧ tv.id < n2)
    (hQ2 : ∀ fv n4 es4, Q2 fv n4 es4 → n < n4 ∧ fv.id < n4) :
    SemBWP mem sponge CallOk V g gVal n es (ifW cond tBr fBr)
      (fun r n' _ => ∃ tv fv n2 es2 n4 es4,
        n < n' ∧ r.id < n' ∧ n2 ≤ n4 ∧ n4 < n' ∧ Q1 tv n2 es2 ∧ Q2 fv n4 es4 ∧
        V r.id = if (V cond.id).getLsbD 0 then V tv.id else V fv.id) := by
  unfold ifW
  refine (SemBWP.of_semWP (wp_notW hc)).step fun notC n0 es0 hle0 ⟨hn0, hnotC, _, vnotC⟩ => ?_
  refine bwp_withGuard_bind (by omega) fun g1 n1 es1 hn1 hg1 => ?_
  refine (ht g1 n1 es1 (by omega) hg1).weaken fun tv n2 es2 hle2 hq1 => ?_
  have ⟨hn2, htv⟩ := hQ1 tv n2 es2 hq1
  refine bwp_withGuard_bind (by omega) fun g2 n4 es4 hn4 hg2 => ?_
  have hbit : (V notC.id).getLsbD 0 = !((V cond.id).getLsbD 0) := by
    rw [vnotC, BitVec.getLsbD_not]; simp
  rw [hbit]
  refine (hf tv n2 es2 hq1 g2 n4 es4 (by omega) hg2).weaken fun fv n5 es5 hle5 hq2 => ?_
  have ⟨hn5, hfv⟩ := hQ2 fv n5 es5 hq2
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken fun r n6 es6 hle6 ⟨hn6, hr, _, vr⟩ => ?_
  exact ⟨tv, fv, n2, es2, n5, es5, by omega, hr, by omega, hn6, hq1, hq2, vr⟩

theorem bwp_cellsM_val (gT : gVal = true) :
    ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
      SemBWP mem sponge CallOk V g gVal n es (cellsM p k)
        (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 2 * k ∧ vs V o = heapWords mem (V p.id) k)
  | 0, _, _, _, _ => by
    unfold cellsM heapWords
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | k + 1, p, n, es, hp => by
    unfold cellsM heapWords
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro ⟨a, b⟩ n1 _ l1 ⟨_, ha, hb, hr, _⟩
    obtain ⟨va, vb⟩ := hr gT
    dsimp only at ha hb va vb ⊢
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro q n2 _ l2 ⟨_, hq, _, vq⟩
    refine (bwp_cellsM_val gT k hq).step ?_
    intro r n3 _ l3 ⟨_, br, lr, vr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr]; omega, ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · exact br w hw
    · show V a.id :: V b.id :: vs V r = _
      rw [va, vb, vr, vq]; rfl

theorem bwp_bookPermW_logged (hp : MlDsaBook.IsPerm sponge) {l : List (W .u64)}
    (len : l.length = 25) (hl : Below l n) :
    SemBWP mem sponge CallOk V g gVal n es (Book.permW l)
      (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ Below o n') ∧
        vs V o = p12List (vs V l) ∧ sponge (vs V l ++ p12List (vs V l))) := by
  exact (bwp_permW_logged hp hl len).weaken fun o n' _ _ ⟨hlt, bo, lo, vo, hsp⟩ =>
    ⟨Nat.le_of_lt hlt, ⟨lo, bo⟩, vo, hsp⟩

theorem bwp_twoBlocksM_logged (hp : MlDsaBook.IsPerm sponge) {l : List (W .u64)} {zero : W .u64}
    (len : l.length = 34) (hl : Below l n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (twoBlocksM l zero)
      (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ Below o n') ∧
        vs V o = twoBlocks p12List (vs V l) ∧
        ∀ s ∈ twoBlocksStates (vs V l), s.length = 25 ∧ sponge (s ++ p12List s)) := by
  unfold twoBlocksM twoBlocks twoBlocksStates
  have hb0 : Below (l.take 17 ++ List.replicate 8 zero) n := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact hl w (List.mem_of_mem_take hw)
    · rw [(List.mem_replicate.1 hw).2]; exact hz
  refine (bwp_bookPermW_logged hp (by simp [len]) hb0).step fun st n1 _ _ ⟨l1, ⟨lst, bst⟩, vst, hsp1⟩ => ?_
  refine (xorsW_bwp (take_lt bst 17) (drop_lt (below_mono hl l1) 17)).step fun x n2 _ _ ⟨l2, ⟨lx, bx⟩, vx⟩ => ?_
  have hlx : x.length = 17 := by simp [lx, lst, len]
  have hb1 : Below (x ++ st.drop 17) n2 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact bx w hw
    · exact Nat.lt_of_lt_of_le (bst w (List.mem_of_mem_drop hw)) l2
  refine (bwp_bookPermW_logged hp (by simp [hlx, lst]) hb1).weaken fun o n3 _ _ ⟨l3, ⟨lo, bo⟩, vo, hsp2⟩ => ?_
  have hvs0 : vs V (l.take 17 ++ List.replicate 8 zero) = (vs V l).take 17 ++ List.replicate 8 0#64 := by
    simp [vs, List.map_take, z]
  have hvs1 : vs V (x ++ st.drop 17) = absorbed (p12List ((vs V l).take 17 ++ List.replicate 8 0#64)) ((vs V l).drop 17) := by
    rw [vs, List.map_append]
    change x.map (fun w => V w.id) ++ (st.drop 17).map (fun w => V w.id) = _
    rw [vx, List.map_take, List.map_drop, List.map_drop]
    change List.zipWith (· ^^^ ·) ((vs V st).take 17) ((vs V l).drop 17) ++ (vs V st).drop 17 = _
    rw [vst, hvs0]; rfl
  refine ⟨by omega, ⟨lo, bo⟩, by rw [vo, hvs1], fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [← hvs0]; exact ⟨by simp [vs, len], hsp1⟩
  · rw [← hvs1]; exact ⟨by simp [vs, hlx, lst], hsp2⟩

set_option maxHeartbeats 2000000 in
theorem hereM_exact_bwp (hp : MlDsaBook.IsPerm sponge) {p : W .u64} {inst : DW} {zero : W .u64}
    (h1 : p.id < n) (h2 : inst.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (hereM p inst zero)
      (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n') ∧
        RunsHere p12List (inst.v V) (V o.1.id, V o.2.1.id, V o.2.2.id) ∧
        ((heapWords mem (V p.id) 7).getD 6 0#64).toNat < 2 ^ 16 ∧
        ((heapWords mem (V p.id) 7).getD 13 0#64).toNat < 2 ^ 16 ∧
        inst.v V = instanceOfOpening ((heapWords mem (V p.id) 7).take 7) ((heapWords mem (V p.id) 7).drop 7)
          (heapWords mem (V p.id + 7#64) 3) ∧
        (∀ s ∈ twoBlocksStates (solanaBlocks (d50OfList ((heapWords mem (V p.id) 7).take 7))
              (d50OfList ((heapWords mem (V p.id) 7).drop 7))) ++
            twoBlocksStates (instanceBlocks
              (headD50 (twoBlocks p12List (solanaBlocks (d50OfList ((heapWords mem (V p.id) 7).take 7))
                (d50OfList ((heapWords mem (V p.id) 7).drop 7)))))
              (heapWords mem (V p.id + 7#64) 3)),
          s.length = 25 ∧ sponge (s ++ p12List s))) := by
  unfold hereM
  refine (bwp_cellsM_val rfl 10 h1).step fun l n0 _ _ ⟨_, hl, len, vmem⟩ => ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := twenty len
  have hl' : ∀ w ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19], w.id < n0 := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl'
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19⟩ := hl'
  have r : ∀ z : W .u64, List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 6 z = a6 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 7 z = a7 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 8 z = a8 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 9 z = a9 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 13 z = a13 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 19 z = a19 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have t : List.take 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a0, a1, a2, a3, a4, a5, a6] ∧
      List.take 7 (List.drop 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) = [a7, a8, a9, a10, a11, a12, a13] ∧
      List.drop 14 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a14, a15, a16, a17, a18, a19] :=
    ⟨rfl, rfl, rfl⟩
  dsimp only
  rw [(r zero).1, (r zero).2.1, (r zero).2.2.1, (r zero).2.2.2.1, (r zero).2.2.2.2.1, (r zero).2.2.2.2.2, t.1, t.2.1, t.2.2]
  refine (SemBWP.of_semWP (wp_constW 0x10000#64)).step fun small _ _ _ ⟨_, _, _, e0⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, q1⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, q2⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x8000000000000000#64)).step fun top _ _ _ ⟨_, _, _, e1⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x1f00#64)).step fun pad _ _ _ ⟨_, _, _, e2⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x1d#64)).step fun s0 _ _ _ ⟨_, _, _, e3⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x732d616e616c6f73#64)).step fun l1 _ _ _ ⟨_, _, _, e4⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x732e646572617571#64)).step fun l2 _ _ _ ⟨_, _, _, e5⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x616c6f732d706574#64)).step fun s3 _ _ _ ⟨_, _, _, e6⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x00003231762f616e#64)).step fun s4 _ _ _ ⟨_, _, _, e7⟩ => ?_
  refine (spillM_bwp 40 24 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)).step
    fun a _ _ _ ⟨_, ⟨la, ha⟩, va⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3200000000000000#64)).step fun len_ _ _ _ ⟨_, _, _, e8⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt ha (by omega) 6) (by omega)) (by omega))).step fun a6' _ _ _ ⟨_, _, _, e9⟩ => ?_
  refine (spillM_bwp 56 8 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)).step
    fun b _ _ _ ⟨_, ⟨lb, hb⟩, vb⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun u _ _ _ ⟨_, _, _, e10⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun b7 _ _ _ ⟨_, _, _, e11⟩ => ?_
  refine (bwp_twoBlocksM_logged hp (by simp [la, lb]) (by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((((rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (ha _ (List.mem_of_mem_take hw)) (by omega)
      | exact Nat.lt_of_lt_of_le (hb _ hw) (by omega)) (by omega) z).step
    fun d _ _ _ ⟨_, ⟨ld, hd⟩, vd, hspSol⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0xffff#64)).step fun low _ _ _ ⟨_, _, _, e12⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (getD_lt hd (by omega) 6) (by omega)) (by omega))).step fun g6 _ _ _ ⟨_, _, _, e13⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x1f#64)).step fun i0 _ _ _ ⟨_, _, _, e14⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x74736e692d706574#64)).step fun i3 _ _ _ ⟨_, _, _, e15⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3231762f65636e61#64)).step fun i4 _ _ _ ⟨_, _, _, e16⟩ => ?_
  refine (spillM_bwp 56 8 (by omega) (by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (hd _ (List.mem_of_mem_take hw)) (by omega)
    · rw [List.mem_singleton.1 hw]; omega)).step
    fun e _ _ _ ⟨_, ⟨le_, he⟩, ve⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun v _ _ _ ⟨_, _, _, e17⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3000#64)).step fun len' _ _ _ ⟨_, _, _, e18⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun e7' _ _ _ ⟨_, _, _, e19⟩ => ?_
  refine (spillM_bwp 8 56 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)).step
    fun f _ _ _ ⟨_, ⟨lf, hf⟩, vf⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun w _ _ _ ⟨_, _, _, e20⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun f6 _ _ _ ⟨_, _, _, e21⟩ => ?_
  refine (bwp_twoBlocksM_logged hp (by simp [le_, lf, ld]) (by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((((rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (he _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (hf _ hw) (by omega)) (by omega) z).step
    fun o _ _ _ ⟨_, ⟨lo, ho⟩, vo, hspInst⟩ => ?_
  refine (sameD_bwp (headD_lt lo ho) (h2.mono (by omega))).step fun _ _ _ _ ⟨_, same⟩ => ?_
  refine .pure fun _ _ _ => ?_
  rw [e0] at q1 q2
  have h10 : heapWords mem (V p.id) 10 = heapWords mem (V p.id) 7 ++ heapWords mem (V p.id + 7#64) 3 := by
    have hsplit : ∀ (q : Word), heapWords mem q 10 = heapWords mem q 7 ++ heapWords mem (q + 7#64) 3 := fun q => by
      simp only [heapWords, List.cons_append, List.nil_append]
      have hadd : q + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = q + 7#64 := by bv_omega
      rw [hadd]
    exact hsplit (V p.id)
  have hlen7 : (heapWords mem (V p.id) 7).length = 14 := heapWords_length mem (V p.id) 7
  have hopen : heapWords mem (V p.id) 7 =
      [V a0.id, V a1.id, V a2.id, V a3.id, V a4.id, V a5.id, V a6.id,
       V a7.id, V a8.id, V a9.id, V a10.id, V a11.id, V a12.id, V a13.id] := by
    have ht := congrArg (List.take 14) vmem.symm
    rw [h10, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
    exact ht
  have hbook : heapWords mem (V p.id + 7#64) 3 = [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id] := by
    have hd := congrArg (List.drop 14) vmem.symm
    rw [h10, List.drop_append, List.drop_eq_nil_of_le (by omega), hlen7, Nat.sub_self, List.drop_zero, List.nil_append] at hd
    exact hd
  let id : D50 := ⟨V a0.id, V a1.id, V a2.id, V a3.id, V a4.id, V a5.id, V a6.id⟩
  let ch : D50 := ⟨V a7.id, V a8.id, V a9.id, V a10.id, V a11.id, V a12.id, V a13.id⟩
  have hidD : d50OfList ((heapWords mem (V p.id) 7).take 7) = id := by rw [hopen]; rfl
  have hchD : d50OfList ((heapWords mem (V p.id) 7).drop 7) = ch := by rw [hopen]; rfl
  have hsolMap : vs V ([s0, l1, l2, s3, s4] ++ a.take 6 ++ [a6'] ++ b ++ [b7] ++ List.replicate 13 zero ++ [top]) =
      solanaBlocks id ch := by
    simp only [vs, solanaBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.map_take,
      va, vb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, z, getD_v V z]
    rfl
  have hd' : vs V d = twoBlocks p12List (solanaBlocks id ch) := by rw [vd, hsolMap]
  have hdg : (d.take 6 ++ [g6]).map (fun w => V w.id) = (headD50 (twoBlocks p12List (solanaBlocks id ch))).words := by
    rw [List.map_append, List.map_take, List.map_cons, List.map_nil, e13, getD_v V z, e12]
    change (vs V d).take 6 ++ [(vs V d).getD 6 0#64 &&& 0xffff#64] = _
    rw [hd']
    have : (twoBlocks p12List (solanaBlocks id ch)).length = 25 := by rw [← hd', vs, List.length_map, ld]
    generalize twoBlocks p12List (solanaBlocks id ch) = tv at this ⊢
    match tv, this with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  have hg : V g6.id = (headD50 (twoBlocks p12List (solanaBlocks id ch))).g := by
    rw [e13, getD_v V z, e12]; change (vs V d).getD 6 0#64 &&& 0xffff#64 = _; rw [hd']; rfl
  have hinstMap : vs V ([i0, l1, l2, i3, i4] ++ e ++ [e7'] ++ f ++ [f6] ++ List.replicate 13 zero ++ [top]) =
      instanceBlocks (headD50 (twoBlocks p12List (solanaBlocks id ch))) [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id] := by
    simp only [vs, instanceBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, ve, vf, ← hdg,
      e1, e2, e4, e5, e14, e15, e16, e17, e18, e19, e20, e21, z, hg]
    rfl
  have hinstEq : inst.v V = headDg (twoBlocks p12List (instanceBlocks (headD50 (twoBlocks p12List (solanaBlocks id ch)))
      [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id])) := by
    rw [← same rfl, headD_v lo, show o.map (fun w => V w.id) = vs V o from rfl, vo, hinstMap]
  dsimp only
  refine ⟨by omega, ⟨by omega, by omega, by omega⟩,
    ⟨id, ch, [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id], rfl, q1 rfl, q2 rfl, rfl, hinstEq⟩,
    by rw [hopen]; exact q1 rfl, by rw [hopen]; exact q2 rfl,
    by rw [instanceOfOpening, hidD, hchD, hbook]; exact hinstEq, ?_⟩
  rw [hidD, hchD, hbook]
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · rw [← hsolMap] at hs; exact hspSol s hs
  · rw [← hinstMap] at hs; exact hspInst s hs

theorem bwp_written (gT : gVal = true) {dict nW iW : Wire} (hd : dict.id < n) (hn : nW.id < n)
    (hi : iW.id < n) (word : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (written dict nW iW word)
      (fun _ n' _ => n ≤ n' ∧ (V iW.id).toNat < (V nW.id).toNat ∧
        (dictRowAt mem (V dict.id) (V iW.id).toNat).addr = BitVec.ofNat 64 (0x400000000 + 8 * word)) := by
  unfold written k
  refine (SemBWP.of_semWP (wp_requireLtW hi hn)).step ?_
  intro _ n1 _ _ ⟨_, _, hlt⟩
  refine (bwp_dictionary (by omega) (by omega) gT).step ?_
  intro ⟨addr, _, _⟩ n2 _ _ ⟨_, haddr, _, _, vaddr, _, _⟩
  dsimp only at haddr vaddr ⊢
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (0x400000000 + 8 * word)))).step ?_
  intro c n3 _ _ ⟨_, hc, _, vc⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) hc)).weaken ?_
  intro _ n4 _ _ ⟨_, _, heq⟩
  refine ⟨by omega, hlt gT, ?_⟩
  have h1 := heq gT
  rw [vc, vaddr] at h1
  simpa [dictRowAt, BitVec.ofNat_toNat] using h1

theorem bwp_dataHash (hp : MlDsaBook.IsPerm sponge) {owner : DW} {data : Part}
    (ho : owner.Lt n) (hd : Below data.2 n) :
    SemBWP mem sponge CallOk V g gVal n es (dataHash owner data)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = dataHashSpec (owner.v V) (data.1, vs V data.2)) := by
  unfold dataHash dataHashSpec k
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro z n1 _ _ ⟨_, hz, _, vz⟩
  refine (bwp_framed hp "solana-squared.account/v1" [(32, owner.wires), (1, [z]), data] ?_).step ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt ho w hw) (by omega)
    · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact hz
    · exact below_mono hd (by omega)
  intro ws n2 _ _ ⟨_, bws, lws, vws⟩
  refine .pure fun _ _ _ => ⟨by omega, headD_lt' bws (by omega), ?_⟩
  rw [headD_v' (by omega), vws]
  simp only [List.map_cons, List.map_nil, vs, DW.wires, DW.v, Dg.words, vz]

theorem bwp_payerPair (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (gT : gVal = true)
    {payer zero : DW} {lam : Wire} (hpy : payer.Lt n) (hlam : lam.id < n) (hz : zero.Lt n)
    (vz : zero.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g gVal n es (payerPair payer lam zero)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        (V lam.id).toNat < (V lam.id + feeW).toNat ∧ (V lam.id + feeW).toNat < 2 ^ 62 ∧
        o.v V = chain H [leafOf H (payer.v V) (some (wallet (V lam.id + feeW))), leafOf H (payer.v V) (some (wallet (V lam.id)))] ∧
        ∀ tx, (EvItem.write (payer.v V) (some (wallet (V lam.id + feeW))) (wallet (V lam.id))).In H Q tx) := by
  unfold payerPair k
  refine (SemBWP.of_semWP (wp_constW 1#64)).step ?_
  intro one n1 _ _ ⟨_, hone, _, vone⟩
  refine (bwp_dataHash hp (hz.mono (by omega)) (fun _ h => absurd h List.not_mem_nil)).step ?_
  intro empty n2 _ _ ⟨_, hempty, vempty⟩
  have vempty' : empty.v V = emptyData := by
    rw [vempty, vz]; exact dataHash_empty
  refine (SemBWP.of_semWP (wp_constW feeW)).step ?_
  intro fee n3 _ _ ⟨_, hfee, _, vfee⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) hfee)).step ?_
  intro bef n4 _ _ ⟨_, hbef, _, vbef⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hbef)).step ?_
  intro _ n5 _ _ ⟨_, _, hlt1⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 62)))).step ?_
  intro limW n6 _ _ ⟨_, hlim, _, vlim⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hlim)).step ?_
  intro _ n7 _ _ ⟨_, _, hlt2⟩
  refine (walletM_bwp hs (hz.mono (by omega)) (hempty.mono (by omega)) (hpy.mono (by omega))
    (by omega) (by omega) vz vempty' vone).step ?_
  intro wBef n8 _ _ ⟨_, hwBef, hBef⟩
  obtain ⟨vwBef, qBef⟩ := hBef gT
  refine (walletM_bwp hs (hz.mono (by omega)) (hempty.mono (by omega)) (hpy.mono (by omega))
    (by omega) (by omega) vz vempty' vone).step ?_
  intro wAft n9 _ _ ⟨_, hwAft, hAft⟩
  obtain ⟨vwAft, qAft⟩ := hAft gT
  refine (chainM_bwp hs [wBef, wAft] (hz.mono (by omega)) ?_).weaken ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hwBef.mono (by omega)
    · exact hwAft
  intro o n10 _ _ ⟨_, ho, hch⟩
  obtain ⟨vo, qch⟩ := hch gT
  have hb1 : (V lam.id).toNat < (V lam.id + feeW).toNat := by
    have := hlt1 gT; rwa [vbef, vfee] at this
  have hb2 : (V lam.id + feeW).toNat < 2 ^ 62 := by
    have := hlt2 gT; rwa [vbef, vfee, vlim] at this
  have hgoodAft : GoodAcc (wallet (V lam.id)) :=
    .svm (V lam.id).toNat (wide emptyData) (by rw [lim_eq]; omega) (congrArg wide (nar_wide emptyData))
  have hgoodBef : GoodAcc (wallet (V lam.id + feeW)) :=
    .svm (V lam.id + feeW).toNat (wide emptyData) (by rw [lim_eq]; omega) (congrArg wide (nar_wide emptyData))
  rw [vbef, vfee] at vwBef qBef
  simp only [List.map_cons, List.map_nil, vz, vwBef, vwAft] at vo qch
  refine ⟨by omega, ho, hb1, hb2, vo, fun _ => ?_⟩
  refine ⟨qch, hgoodAft, qAft, fun a ha => ?_⟩
  cases ha
  exact ⟨hgoodBef, qBef⟩

theorem bwp_checkAccount (gT : gVal = true) {a : Words} {owner : DW}
    (ha : Below a n) (ho : owner.Lt n) (h0 : 0 < n) (start len flags : Nat)
    (hlen : start + 11 + (len + 7) / 8 < a.length) :
    SemBWP mem sponge CallOk V g gVal n es (checkAccount a start len flags owner)
      (fun _ n' _ => n ≤ n' ∧ AccountChecked (vs V a) start len flags (owner.v V)) := by
  unfold checkAccount k
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 flags))).step ?_
  intro flW n1 _ _ ⟨_, hfl, _, vfl⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt ha h0 start) (by omega)) hfl)).step ?_
  intro _ n2 _ _ ⟨_, _, eFl⟩
  refine (sameD_bwp (headD_lt' (drop_lt (below_mono ha (by omega)) (start + 5)) (by simp; omega))
    (ho.mono (by omega))).step ?_
  intro _ n3 _ _ ⟨_, eOwn⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 62)))).step ?_
  intro limW n4 _ _ ⟨_, hlim, _, vlim⟩
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (idx_lt ha h0 (start + 9)) (by omega)) hlim)).step ?_
  intro _ n5 _ _ ⟨_, _, eLam⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 len))).step ?_
  intro lenW n6 _ _ ⟨_, hlenW, _, vlenW⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt ha h0 (start + 10)) (by omega)) hlenW)).step ?_
  intro _ n7 _ _ ⟨_, _, eLen⟩
  refine (SemBWP.of_semWP (wp_constW 0xffffffffffffffff#64)).step ?_
  intro rentW n8 _ _ ⟨_, hrent, _, vrent⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt ha h0 (start + 11 + (len + 7) / 8)) (by omega)) hrent)).weaken ?_
  intro _ n9 _ _ ⟨_, _, eRent⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have h := eFl gT; rw [idx_v (V := V) a (i := start) (by omega), vfl] at h; exact h
  · have h := eOwn gT; rw [headD_v' (by simp; omega), vs, List.map_drop] at h; exact h
  · have h := eLam gT; rw [idx_v (V := V) a (i := start + 9) (by omega), vlim] at h; exact h
  · have h := eLen gT; rw [idx_v (V := V) a (i := start + 10) (by omega), vlenW] at h; exact h
  · have h := eRent gT; rw [idx_v (V := V) a (i := start + 11 + (len + 7) / 8) (by omega), vrent] at h; exact h

theorem bwp_tokenPair (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (gT : gVal = true)
    {zero mint program : DW} {a b : Words} {asset : Wire} {start : Nat}
    (hz : zero.Lt n) (hm : mint.Lt n) (hpr : program.Lt n) (ha : Below a n) (hb : Below b n)
    (has : asset.id < n) (h0 : 0 < n) (vz : zero.v V = Dg.zero) (hasset : V asset.id ≠ 0#64)
    (hla : start + 32 < a.length) (hlb : start + 19 < b.length) :
    SemBWP mem sponge CallOk V g gVal n es (tokenPair zero mint program a b asset start)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        let key := headDgOf ((vs V a).drop (start + 1))
        let lam := (vs V a).getD (start + 9) 0#64
        let data := ((vs V a).drop (start + 11)).take 21
        let dHash := dataHashSpec (program.v V) (165, data.set 8 0#64)
        let amtA := (vs V a).getD (start + 19) 0#64
        let amtB := (vs V b).getD (start + 19) 0#64
        AccountChecked (vs V a) start 165 0x100ff (program.v V) ∧
        headDgOf data = mint.v V ∧ (data.getD 20 0#64).toNat < 2 ^ 40 ∧
        data.getD 13 0#64 >>> 32 = 1#64 ∧ data.getD 14 0#64 &&& 255#64 = 0#64 ∧
        amtA.toNat < 2 ^ 62 ∧ amtB.toNat < 2 ^ 62 ∧
        o.v V = chain H [leafOf H key (some (tokens lam (V asset.id) amtA dHash)),
                         leafOf H key (some (tokens lam (V asset.id) amtB dHash))] ∧
        ∀ tx, (EvItem.write key (some (tokens lam (V asset.id) amtA dHash))
                                (tokens lam (V asset.id) amtB dHash)).In H Q tx) := by
  unfold tokenPair k
  refine (bwp_checkAccount gT ha hpr h0 start 165 0x100ff (by omega)).step ?_
  intro _ n1 _ _ ⟨_, hchk⟩
  let dataW := (a.drop (start + 11)).take 21
  have hdataLen : dataW.length = 21 := by simp [dataW]; omega
  have hdataLt : Below dataW n1 := take_lt (drop_lt (below_mono ha (by omega)) (start + 11)) 21
  refine (sameD_bwp (headD_lt' hdataLt (by omega)) (hm.mono (by omega))).step ?_
  intro _ n2 _ _ ⟨_, hmintEq⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 40)))).step ?_
  intro c40 n3 _ _ ⟨_, hc40, _, vc40⟩
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 20) (by omega)) hc40)).step ?_
  intro _ n4 _ _ ⟨_, _, hd20⟩
  refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 13) (by omega)))).step ?_
  intro sh13 n5 _ _ ⟨_, hsh13, _, vsh13⟩
  refine (SemBWP.of_semWP (wp_constW 1#64)).step ?_
  intro oneW n6 _ _ ⟨_, honeW, _, voneW⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) honeW)).step ?_
  intro _ n7 _ _ ⟨_, _, hd13⟩
  refine (SemBWP.of_semWP (wp_constW 255#64)).step ?_
  intro m255 n8 _ _ ⟨_, hm255, _, vm255⟩
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 14) (by omega)) hm255)).step ?_
  intro and14 n9 _ _ ⟨_, hand14, _, vand14⟩
  refine (SemBWP.of_semWP (wp_requireEqW hand14 (Nat.lt_of_lt_of_le hz.a (by omega)))).step ?_
  intro _ n10 _ _ ⟨_, _, hd14⟩
  refine (bwp_dataHash hp (hpr.mono (by omega)) (set_lt _ _ 8 (below_mono hdataLt (by omega)) (Nat.lt_of_lt_of_le hz.a (by omega)))).step ?_
  intro dig n11 _ _ ⟨_, hdig, vdig⟩
  dsimp only
  -- `tok a` and `tok b`
  have bwp_tok : ∀ (amtW : Wire) {m : Nat} {es' : ESt}, n11 ≤ m → amtW.id < m →
      SemBWP mem sponge CallOk V g gVal m es'
        (do
          requireLtW amtW (← k (2 ^ 62))
          tokensM zero (headD (a.drop (start + 1))) dig (← k 2) (idx a (start + 9)) asset amtW)
        (fun o m' _ => m ≤ m' ∧ o.Lt m' ∧ (V amtW.id).toNat < 2 ^ 62 ∧
          o.v V = leafOf H ((headD (a.drop (start + 1))).v V)
            (some (tokens (V (idx a (start + 9)).id) (V asset.id) (V amtW.id) (dig.v V))) ∧
          ChainIn H Q Dg.zero (enc (wide ((headD (a.drop (start + 1))).v V))
            (tokens (V (idx a (start + 9)).id) (V asset.id) (V amtW.id) (dig.v V)))) := by
    intro amtW m es' hm hamt
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 62)))).step fun limW m1 _ _ ⟨_, hlimW, _, vlimW⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireLtW (by omega) hlimW)).step fun _ m2 _ _ ⟨_, _, hltW⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 2#64)).step fun twoW m3 _ _ ⟨_, htwoW, _, vtwoW⟩ => ?_
    refine (tokensM_bwp hs (hz.mono (by omega)) (headD_lt' (drop_lt (below_mono ha (by omega)) (start + 1)) (by simp; omega))
      (hdig.mono (by omega)) htwoW (Nat.lt_of_lt_of_le (idx_lt ha h0 (start + 9)) (by omega))
      (by omega) (by omega) vz vtwoW).weaken fun tokW m4 _ _ ⟨_, htokW, hTW⟩ => ?_
    obtain ⟨vTW, qTW⟩ := hTW gT
    exact ⟨by omega, htokW, by have := hltW gT; rwa [vlimW] at this, vTW, qTW⟩
  refine (bwp_tok (idx a (start + 19)) (Nat.le_refl _) (Nat.lt_of_lt_of_le (idx_lt ha h0 (start + 19)) (by omega))).step
    fun tokA n15 _ _ ⟨_, htokA, hamtA, vTA, qTA⟩ => ?_
  refine (bwp_tok (idx b (start + 19)) (by omega) (Nat.lt_of_lt_of_le (idx_lt hb h0 (start + 19)) (by omega))).step
    fun tokB n19 _ _ ⟨_, htokB, hamtB, vTB, qTB⟩ => ?_
  refine (chainM_bwp hs [tokA, tokB] (hz.mono (by omega)) ?_).weaken ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact htokA.mono (by omega)
    · exact htokB
  intro o n20 _ _ ⟨_, ho, hch⟩
  obtain ⟨vo, qch⟩ := hch gT
  have hz0 : V zero.a.id = 0#64 := congrArg Dg.a vz
  have hvsData : vs V dataW = ((vs V a).drop (start + 11)).take 21 := by
    simp [dataW, vs, List.map_take, List.map_drop]
  have hvsKey : (headD (a.drop (start + 1))).v V = headDgOf ((vs V a).drop (start + 1)) := by
    rw [headD_v' (by simp; omega), vs, List.map_drop]; rfl
  have hvsDig : dig.v V = dataHashSpec (program.v V) (165, (((vs V a).drop (start + 11)).take 21).set 8 0#64) := by
    rw [vdig, vs, List.map_set, hz0]
    exact congrArg (fun l => dataHashSpec (program.v V) (165, l.set 8 0#64)) hvsData
  have hlamV : V (idx a (start + 9)).id = (vs V a).getD (start + 9) 0#64 := idx_v a (by omega)
  have hamtAV : V (idx a (start + 19)).id = (vs V a).getD (start + 19) 0#64 := idx_v a (by omega)
  have hamtBV : V (idx b (start + 19)).id = (vs V b).getD (start + 19) 0#64 := idx_v b (by omega)
  have hamtA' : ((vs V a).getD (start + 19) 0#64).toNat < 2 ^ 62 := by rwa [hamtAV] at hamtA
  have hamtB' : ((vs V b).getD (start + 19) 0#64).toNat < 2 ^ 62 := by rwa [hamtBV] at hamtB
  have hgoodA : GoodAcc (tokens ((vs V a).getD (start + 9) 0#64) (V asset.id) ((vs V a).getD (start + 19) 0#64)
      (dataHashSpec (program.v V) (165, (((vs V a).drop (start + 11)).take 21).set 8 0#64))) :=
    .token _ _ _ _ (by rw [lim_eq]; exact hchk.lam_lt) hasset (by rw [lim_eq]; exact hamtA') (congrArg wide (nar_wide _).symm)
  have hgoodB : GoodAcc (tokens ((vs V a).getD (start + 9) 0#64) (V asset.id) ((vs V b).getD (start + 19) 0#64)
      (dataHashSpec (program.v V) (165, (((vs V a).drop (start + 11)).take 21).set 8 0#64))) :=
    .token _ _ _ _ (by rw [lim_eq]; exact hchk.lam_lt) hasset (by rw [lim_eq]; exact hamtB') (congrArg wide (nar_wide _).symm)
  rw [hvsKey, hvsDig, hlamV, hamtAV] at vTA qTA
  rw [hvsKey, hvsDig, hlamV, hamtBV] at vTB qTB
  simp only [List.map_cons, List.map_nil, vz, vTA, vTB] at vo qch
  refine ⟨by omega, ho, hchk, ?_, ?_, ?_, ?_, hamtA', hamtB', vo, fun _ => ?_⟩
  · have h := hmintEq gT; rwa [headD_v' (by omega), hvsData] at h
  · have h := hd20 gT; rwa [idx_v (V := V) dataW (i := 20) (by omega), hvsData, vc40] at h
  · have h := hd13 gT; rw [vsh13, idx_v (V := V) dataW (i := 13) (by omega), hvsData, voneW] at h; exact h
  · have h := hd14 gT; rwa [vand14, idx_v (V := V) dataW (i := 14) (by omega), hvsData, vm255, hz0] at h
  · refine ⟨qch, hgoodB, qTB, fun acc hacc => ?_⟩
    cases hacc
    exact ⟨hgoodA, qTA⟩

theorem bwp_mintPair (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (gT : gVal = true)
    {zero mint program : DW} {a : Words} {asset : Wire}
    (hz : zero.Lt n) (hm : mint.Lt n) (hpr : program.Lt n) (ha : Below a n)
    (has : asset.id < n) (h0 : 0 < n) (vz : zero.v V = Dg.zero) (hasset : V asset.id ≠ 0#64)
    (hla : 56 < a.length) :
    SemBWP mem sponge CallOk V g gVal n es (mintPair zero mint program a asset)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        let lam := (vs V a).getD 43 0#64
        let data := ((vs V a).drop 45).take 11
        let supply := (data.getD 4 0#64 >>> 32) ||| (data.getD 5 0#64 <<< 32)
        let dataZero := (data.set 4 (data.getD 4 0#64 &&& 0xffffffff#64)).set 5 (data.getD 5 0#64 &&& 0xffffffff00000000#64)
        let acc : PanZk.Zkvm.SolanaSquared.Account :=
          .mint lam.toNat (V asset.id) supply.toNat (wide (dataHashSpec (program.v V) (82, dataZero)))
        AccountChecked (vs V a) 34 82 0xff (program.v V) ∧
        supply.toNat < 2 ^ 62 ∧ (data.getD 10 0#64).toNat < 65536 ∧
        o.v V = chain H [leafOf H (mint.v V) (some acc), leafOf H (mint.v V) (some acc)] ∧
        ∀ tx, (EvItem.write (mint.v V) (some acc) acc).In H Q tx) := by
  unfold mintPair k
  refine (bwp_checkAccount gT ha hpr h0 34 82 0xff (by omega)).step ?_
  intro _ n1 _ _ ⟨_, hchk⟩
  let dataW := (a.drop 45).take 11
  have hdataLen : dataW.length = 11 := by simp [dataW]; omega
  have hdataLt : Below dataW n1 := take_lt (drop_lt (below_mono ha (by omega)) 45) 11
  refine (SemBWP.of_semWP (wp_constW 0xffffffff#64)).step ?_
  intro mlo n2 _ _ ⟨_, hmlo, _, vmlo⟩
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 4) (by omega)) hmlo)).step ?_
  intro lW n3 _ _ ⟨_, hlW, _, vlW⟩
  refine (SemBWP.of_semWP (wp_constW 0xffffffff00000000#64)).step ?_
  intro mhi n4 _ _ ⟨_, hmhi, _, vmhi⟩
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 5) (by omega)) hmhi)).step ?_
  intro hW n5 _ _ ⟨_, hhW, _, vhW⟩
  refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 4) (by omega)))).step ?_
  intro sh4 n6 _ _ ⟨_, hsh4, _, vsh4⟩
  refine (SemBWP.of_semWP (wp_shlW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 5) (by omega)))).step ?_
  intro sh5 n7 _ _ ⟨_, hsh5, _, vsh5⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) hsh5)).step ?_
  intro supW n8 _ _ ⟨_, hsupW, _, vsupW⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 62)))).step ?_
  intro limW n9 _ _ ⟨_, hlimW, _, vlimW⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hlimW)).step ?_
  intro _ n10 _ _ ⟨_, _, hsupLt⟩
  refine (SemBWP.of_semWP (wp_constW 65536#64)).step ?_
  intro c65 n11 _ _ ⟨_, hc65, _, vc65⟩
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (idx_lt hdataLt (by omega) 10) (by omega)) hc65)).step ?_
  intro _ n12 _ _ ⟨_, _, hd10⟩
  refine (bwp_dataHash hp (hpr.mono (by omega))
    (set_lt _ _ 5 (set_lt _ _ 4 (below_mono hdataLt (by omega)) (by omega)) (by omega))).step ?_
  intro dig n13 _ _ ⟨_, hdig, vdig⟩
  refine (SemBWP.of_semWP (wp_constW 3#64)).step ?_
  intro three n14 _ _ ⟨_, hthree, _, vthree⟩
  refine (chainM_bwp hs [mint, dig, ⟨three, idx a 43, asset, supW⟩, zero, zero, zero] (hz.mono (by omega)) ?_).step ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm.mono (by omega)
    · exact hdig.mono (by omega)
    · refine ⟨hthree, Nat.lt_of_lt_of_le (idx_lt ha h0 43) (by omega), ?_, ?_⟩ <;> (dsimp only; omega)
    all_goals exact hz.mono (by omega)
  intro leaf n15 _ _ ⟨_, hleaf, hlf⟩
  obtain ⟨vleaf, qleaf⟩ := hlf gT
  refine (chainM_bwp hs [leaf, leaf] (hz.mono (by omega)) ?_).weaken ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hleaf
  intro o n16 _ _ ⟨_, ho, hch⟩
  obtain ⟨vo, qch⟩ := hch gT
  have hvsData : vs V dataW = ((vs V a).drop 45).take 11 := by
    simp [dataW, vs, List.map_take, List.map_drop]
  have hsupV : V supW.id = ((((vs V a).drop 45).take 11).getD 4 0#64 >>> 32) |||
      ((((vs V a).drop 45).take 11).getD 5 0#64 <<< 32) := by
    rw [vsupW, vsh4, vsh5, idx_v (V := V) dataW (i := 4) (by omega), idx_v (V := V) dataW (i := 5) (by omega), hvsData]
    rfl
  have hsupLt' : (V supW.id).toNat < 2 ^ 62 := by
    have := hsupLt gT; rwa [vlimW] at this
  have hlamV : V (idx a 43).id = (vs V a).getD 43 0#64 := idx_v (V := V) a (i := 43) (by omega)
  have hdigV : dig.v V = dataHashSpec (program.v V) (82,
      ((((vs V a).drop 45).take 11).set 4 ((((vs V a).drop 45).take 11).getD 4 0#64 &&& 0xffffffff#64)).set 5
        ((((vs V a).drop 45).take 11).getD 5 0#64 &&& 0xffffffff00000000#64)) := by
    rw [vdig, vs, List.map_set, List.map_set, vlW, vhW, vmlo, vmhi,
      idx_v (V := V) dataW (i := 4) (by omega), idx_v (V := V) dataW (i := 5) (by omega)]
    exact congrArg (fun l => dataHashSpec (program.v V)
      (82, (l.set 4 (l.getD 4 0#64 &&& 0xffffffff#64)).set 5 (l.getD 5 0#64 &&& 0xffffffff00000000#64))) hvsData
  have hleafEq : ∀ (dg : Dg) (sv : Word), dig.v V = dg → V supW.id = sv → sv.toNat < 2 ^ 62 →
      let acc : PanZk.Zkvm.SolanaSquared.Account := .mint ((vs V a).getD 43 0#64).toNat (V asset.id) sv.toNat (wide dg)
      leaf.v V = leafOf H (mint.v V) (some acc) ∧
      ChainIn H Q Dg.zero (enc (wide (mint.v V)) acc) ∧
      GoodAcc acc := by
    intro dg sv hdg hsv hlt
    have w : DW.v V ⟨three, idx a 43, asset, supW⟩ =
        ⟨3#64, w64 ((vs V a).getD 43 0#64).toNat, V asset.id, w64 sv.toNat⟩ := by
      simp only [DW.v, vthree, hlamV, hsv, w64_of]
    have v1 := vleaf; have q1 := qleaf
    simp only [List.map_cons, List.map_nil, vz, w, hdg] at v1 q1
    refine ⟨?_, ?_, .mint _ _ _ _ (by rw [lim_eq]; exact hchk.lam_lt) hasset (by rw [lim_eq]; exact hlt) (congrArg wide (nar_wide dg).symm)⟩
    · simpa only [leafOf, enc, nar_wide, chain] using v1
    · simpa only [enc, nar_wide] using q1
  obtain ⟨hlv, hlq, hgood⟩ := hleafEq _ _ hdigV hsupV (by rwa [← hsupV])
  simp only [List.map_cons, List.map_nil, vz, hlv] at vo qch
  refine ⟨by omega, ho, hchk, by rwa [← hsupV], ?_, vo, fun _ => ?_⟩
  · have h := hd10 gT; rwa [idx_v (V := V) dataW (i := 10) (by omega), hvsData, vc65] at h
  · refine ⟨qch, hgood, hlq, fun x hx => ?_⟩
    cases hx
    exact ⟨hgood, hlq⟩

theorem bwp_guestPair (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (gT : gVal = true)
    {program key payer zero : DW} {lam mark oldW newW : Wire}
    (hpr : program.Lt n) (hk : key.Lt n) (hpy : payer.Lt n) (hz : zero.Lt n)
    (hlam : lam.id < n) (hmark : mark.id < n) (hold : oldW.id < n) (hnew : newW.id < n)
    (vz : zero.v V = Dg.zero) (hlamLt : (V lam.id).toNat < 2 ^ 62) :
    SemBWP mem sponge CallOk V g gVal n es (guestPair program key payer zero lam mark oldW newW)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        let accOld : PanZk.Zkvm.SolanaSquared.Account :=
          .svm (V lam.id).toNat none (wide (guestHashSpec (V mark.id) (program.v V) (payer.v V) (V oldW.id)))
        let accNew : PanZk.Zkvm.SolanaSquared.Account :=
          .svm (V lam.id).toNat none (wide (guestHashSpec (V mark.id) (program.v V) (payer.v V) (V newW.id)))
        o.v V = chain H [leafOf H (key.v V) (some accOld), leafOf H (key.v V) (some accNew)] ∧
        ∀ tx, (EvItem.write (key.v V) (some accOld) accNew).In H Q tx) := by
  have bwp_leaf : ∀ (vW : Wire) {m : Nat} {es' : ESt}, n ≤ m → vW.id < m →
      SemBWP mem sponge CallOk V g gVal m es'
        (do
          let digest ← framed "solana-squared.guest/v1" [(8, [mark]), (32, program.wires), (40, payer.wires ++ [vW])]
          walletM zero (headD digest) key (← k 1) lam)
        (fun o m' _ => m ≤ m' ∧ o.Lt m' ∧
          let acc : PanZk.Zkvm.SolanaSquared.Account :=
            .svm (V lam.id).toNat none (wide (guestHashSpec (V mark.id) (program.v V) (payer.v V) (V vW.id)))
          o.v V = leafOf H (key.v V) (some acc) ∧ ChainIn H Q Dg.zero (enc (wide (key.v V)) acc)) := by
    intro vW m es' hm hvW
    refine (bwp_framed hp "solana-squared.guest/v1" [(8, [mark]), (32, program.wires), (40, payer.wires ++ [vW])] ?_).step ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; omega
      · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt hpr w hw) hm
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact Nat.lt_of_lt_of_le (wires_lt hpy w hw) hm
        · rcases List.mem_singleton.1 hw with rfl; exact hvW
    intro dig m1 _ _ ⟨_, bdig, ldig, vdig⟩
    refine (SemBWP.of_semWP (wp_constW 1#64)).step ?_
    intro one m2 _ _ ⟨_, hone, _, vone⟩
    unfold walletM
    refine (chainM_bwp hs [key, headD dig, ⟨one, lam, zero.a, zero.a⟩, zero, zero, zero]
      (hz.mono (by omega)) ?_).weaken ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hk.mono (by omega)
      · exact headD_lt' (below_mono bdig (by omega)) (by omega)
      · refine ⟨hone, ?_, Nat.lt_of_lt_of_le hz.a (by omega), Nat.lt_of_lt_of_le hz.a (by omega)⟩
        dsimp only; omega
      all_goals exact hz.mono (by omega)
    intro o m3 _ _ ⟨_, ho, hch⟩
    obtain ⟨vo, qch⟩ := hch gT
    have hz0 : V zero.a.id = 0#64 := congrArg Dg.a vz
    have hdigV : (headD dig).v V = guestHashSpec (V mark.id) (program.v V) (payer.v V) (V vW.id) := by
      rw [headD_v' (by omega), vdig]
      simp only [guestHashSpec, List.map_cons, List.map_nil, vs, List.map_append, DW.wires, DW.v, Dg.words]
    have w : DW.v V ⟨one, lam, zero.a, zero.a⟩ = ⟨1#64, w64 (V lam.id).toNat, 0#64, 0#64⟩ := by
      simp only [DW.v, vone, hz0, w64_of]
    simp only [List.map_cons, List.map_nil, vz, hdigV, w] at vo qch
    exact ⟨by omega, ho, by simpa only [leafOf, enc, nar_wide, chain] using vo,
           by simpa only [enc, nar_wide] using qch⟩
  unfold guestPair
  dsimp only
  refine (bwp_leaf oldW (Nat.le_refl _) hold).step ?_
  intro lOld n1 _ _ ⟨_, hlOld, vOld, qOld⟩
  refine (bwp_leaf newW (by omega) (by omega)).step ?_
  intro lNew n2 _ _ ⟨_, hlNew, vNew, qNew⟩
  refine (chainM_bwp hs [lOld, lNew] (hz.mono (by omega)) ?_).weaken ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlOld.mono (by omega)
    · exact hlNew
  intro o n3 _ _ ⟨_, ho, hch⟩
  obtain ⟨vo, qch⟩ := hch gT
  have hgoodOld : GoodAcc (.svm (V lam.id).toNat none (wide (guestHashSpec (V mark.id) (program.v V) (payer.v V) (V oldW.id)))) :=
    .svm _ _ (by rw [lim_eq]; exact hlamLt) (congrArg wide (nar_wide _).symm)
  have hgoodNew : GoodAcc (.svm (V lam.id).toNat none (wide (guestHashSpec (V mark.id) (program.v V) (payer.v V) (V newW.id)))) :=
    .svm _ _ (by rw [lim_eq]; exact hlamLt) (congrArg wide (nar_wide _).symm)
  simp only [List.map_cons, List.map_nil, vz, vOld, vNew] at vo qch
  refine ⟨by omega, ho, vo, fun _ => ⟨qch, hgoodNew, qNew, fun x hx => ?_⟩⟩
  cases hx
  exact ⟨hgoodOld, qOld⟩

theorem bwp_tokenId :
    SemBWP mem sponge CallOk V g gVal n es tokenId
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = tokenIdSpec) := by
  unfold tokenId tokenIdSpec k
  refine (SemBWP.of_semWP (wp_constW _)).step fun a _ _ _ ⟨_, ha', _, ha⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun b _ _ _ ⟨_, hb', _, hb⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun c _ _ _ ⟨_, hc', _, hc⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun d _ _ _ ⟨_, hd', _, hd⟩ => ?_
  refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [DW.v, ha, hb, hc, hd]⟩
  exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hd'⟩

theorem bwp_posted (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (gT : gVal = true)
    (spl : Bool) {keys pairs : List DW} {program life : DW} {ix : Part} {slot : Wire}
    (hkeys : ∀ d ∈ keys, d.Lt n) (hpr : program.Lt n) (hlife : life.Lt n) (hix : Below ix.2 n)
    (hpairs : ∀ d ∈ pairs, d.Lt n) (hslot : slot.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (posted spl keys program life ix pairs slot)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        let tx := postedTxSpec H spl (keys.map (DW.v V)) (program.v V) (life.v V) (ix.1, vs V ix.2)
        let blks := [tx, SolanaSquared.Book.posted] ++
          (pairs.map (DW.v V)).flatMap (fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d]) ++ [evEnd feeW (V slot.id)]
        recAt mem (V o.id) = chain H blks ∧ ChainIn H Q Dg.zero blks) := by
  unfold posted postedTxSpec k
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z n1 _ _ ⟨_, hz, _, vz⟩ => ?_
  have hzD : (zeroD z).Lt n1 := ⟨hz, hz, hz, hz⟩
  have vzD : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (if spl then 0x05020001 else 0x03010001)))).step
    fun headW n2 _ _ ⟨_, hhead, _, vhead⟩ => ?_
  have bwp_tail : ∀ (adv : Part) (n3 : Nat) (es3 : ESt), n2 ≤ n3 → Below adv.2 n3 →
      (adv.1, vs V adv.2) = (if spl then (8, [0x0a00020301040401#64]) else (6, [0x010001020201#64])) →
      SemBWP mem sponge CallOk V g gVal n3 es3
        (do
          let ks := (keys ++ [program, life]).map fun d => (32, d.wires)
          let payload ← SbpfEvidence.sponge 1 ([← literal "SSQPLD01", (4, [headW])] ++ ks ++ [adv, ix])
          let tx ← chainM (zeroD z) ((← hashD (headD payload) (zeroD z)) :: keys)
          let write : DW := ⟨← constW 6#64, z, z, z⟩
          let fee ← constW feeW
          let claim ← chainM (zeroD z)
            ([tx, ⟨← constW 10#64, z, z, z⟩] ++ pairs.flatMap (fun d => [write, d]) ++ [⟨← constW 9#64, fee, slot, z⟩])
          pure (← allocD claim).fromHashPtr)
        (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
          let tx :=
            let head := BitVec.ofNat 64 (if spl then 0x05020001 else 0x03010001)
            let advice := if spl then (8, [0x0a00020301040401#64]) else (6, [0x010001020201#64])
            let ks := (keys.map (DW.v V) ++ [program.v V, life.v V]).map fun d => (32, d.words)
            let payload := spongeSpec 1 ([literalWords "SSQPLD01", (4, [head])] ++ ks ++ [advice, (ix.1, vs V ix.2)])
            chain H (H (headDgOf payload) Dg.zero :: keys.map (DW.v V))
          let blks := [tx, SolanaSquared.Book.posted] ++
            (pairs.map (DW.v V)).flatMap (fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d]) ++ [evEnd feeW (V slot.id)]
          recAt mem (V o.id) = chain H blks ∧ ChainIn H Q Dg.zero blks) := by
    intro adv n3 es3 hn3 badv vadv
    refine (bwp_literal "SSQPLD01").step fun lit n4 _ _ ⟨_, blit, hlit1, hlit2⟩ => ?_
    let parts := ([lit, (4, [headW])] ++ (keys ++ [program, life]).map (fun d => (32, d.wires)) ++ [adv, ix])
    refine (bwp_sponge hp 1 parts ?_).step ?_
    · intro q hq
      simp only [parts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hq
      rcases hq with (((rfl | rfl) | ⟨d, hd, rfl⟩) | (rfl | rfl))
      · exact blit
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; omega
      · rcases hd with hd | rfl | rfl
        · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt (hkeys d hd) w hw) (by omega)
        · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt hpr w hw) (by omega)
        · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt hlife w hw) (by omega)
      · exact below_mono badv (by omega)
      · exact below_mono hix (by omega)
    intro pay n5 _ _ ⟨_, bpay, lpay, vpay⟩
    refine (hashD_bwp hs (headD_lt' bpay (by omega)) (hzD.mono (by omega))).step fun hpay n6 _ _ ⟨_, hhpay, vhpay⟩ => ?_
    obtain ⟨vhpay, _⟩ := vhpay gT
    refine (chainM_bwp hs (hpay :: keys) (hzD.mono (by omega)) ?_).step ?_
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hhpay
      · exact (hkeys d hd).mono (by omega)
    intro txW n7 _ _ ⟨_, htxW, vtxW⟩
    obtain ⟨vtxW, _⟩ := vtxW gT
    refine (SemBWP.of_semWP (wp_constW 6#64)).step fun c6 n8 _ _ ⟨_, hc6, _, vc6⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW feeW)).step fun fee n9 _ _ ⟨_, hfee, _, vfee⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 10#64)).step fun c10 n10 _ _ ⟨_, hc10, _, vc10⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 9#64)).step fun c9 n11 _ _ ⟨_, hc9, _, vc9⟩ => ?_
    let writeD : DW := ⟨c6, z, z, z⟩
    let postD : DW := ⟨c10, z, z, z⟩
    let endD : DW := ⟨c9, fee, slot, z⟩
    refine (chainM_bwp hs ([txW, postD] ++ pairs.flatMap (fun d => [writeD, d]) ++ [endD]) (hzD.mono (by omega)) ?_).step ?_
    · intro d hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hd
      rcases hd with (((rfl | rfl) | ⟨x, hx, (rfl | rfl)⟩) | rfl)
      · exact htxW.mono (by omega)
      · exact ⟨by dsimp only [postD]; omega, by dsimp only [postD]; omega, by dsimp only [postD]; omega, by dsimp only [postD]; omega⟩
      · exact ⟨by dsimp only [writeD]; omega, by dsimp only [writeD]; omega, by dsimp only [writeD]; omega, by dsimp only [writeD]; omega⟩
      · exact (hpairs d hx).mono (by omega)
      · exact ⟨by dsimp only [endD]; omega, by dsimp only [endD]; omega, by dsimp only [endD]; omega, by dsimp only [endD]; omega⟩
    intro claimW n12 _ _ ⟨_, hclaimW, vclaimW⟩
    obtain ⟨vclaimW, qclaimW⟩ := vclaimW gT
    refine (allocD_bwp hclaimW).step fun ptr n13 _ _ ⟨_, hptr, vptr⟩ => ?_
    refine .pure fun _ _ _ => ⟨by omega, hptr, ?_⟩
    have hpartsMap : parts.map (fun p : Part => (p.1, vs V p.2)) =
        [literalWords "SSQPLD01", (4, [BitVec.ofNat 64 (if spl then 0x05020001 else 0x03010001)])] ++
        ((keys.map (DW.v V) ++ [program.v V, life.v V]).map fun d => (32, d.words)) ++
        [(if spl then (8, [0x0a00020301040401#64]) else (6, [0x010001020201#64])), (ix.1, vs V ix.2)] := by
      have hlit : (lit.1, vs V lit.2) = literalWords "SSQPLD01" := Prod.ext hlit1 hlit2
      simp only [parts, List.map_append, List.map_cons, List.map_nil, hlit, vadv]
      simp [vs, vhead, DW.wires, DW.v, Dg.words, List.map_map, Function.comp_def]
    rw [hpartsMap] at vpay
    have htxEq : txW.v V = chain H (H (headDgOf (spongeSpec 1
        ([literalWords "SSQPLD01", (4, [BitVec.ofNat 64 (if spl then 0x05020001 else 0x03010001)])] ++
          ((keys.map (DW.v V) ++ [program.v V, life.v V]).map fun d => (32, d.words)) ++
          [(if spl then (8, [0x0a00020301040401#64]) else (6, [0x010001020201#64])), (ix.1, vs V ix.2)]))) Dg.zero ::
        keys.map (DW.v V)) := by
      rw [vtxW, vzD, List.map_cons, vhpay, headD_v' (by omega), vpay, vzD]
      rfl
    have hflat : ∀ ps : List DW, (ps.flatMap fun d => [writeD, d]).map (DW.v V) =
        (ps.map (DW.v V)).flatMap fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d] := fun ps => by
      induction ps with
      | nil => rfl
      | cons d ds ih =>
        rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, List.map_append, List.map_cons, List.map_cons, List.map_nil, ih]
        simp only [writeD, DW.v, vc6, vz]
    have hblks : ([txW, postD] ++ pairs.flatMap (fun d => [writeD, d]) ++ [endD]).map (DW.v V) =
        [txW.v V, SolanaSquared.Book.posted] ++
        (pairs.map (DW.v V)).flatMap (fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d]) ++ [evEnd feeW (V slot.id)] := by
      simp only [List.map_append, List.map_cons, List.map_nil, hflat pairs, postD, endD, DW.v, vc10, vc9, vfee, vz,
        SolanaSquared.Book.posted, evEnd]
    have hq : ChainIn H Q Dg.zero ([txW.v V, SolanaSquared.Book.posted] ++
        (pairs.map (DW.v V)).flatMap (fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d]) ++ [evEnd feeW (V slot.id)]) := by
      rwa [vzD, hblks] at qclaimW
    rw [htxEq] at hq
    exact ⟨by dsimp only [W.fromHashPtr]; rw [vptr gT, vclaimW, vzD, hblks, htxEq]; rfl, hq⟩
  cases spl
  · refine (SemBWP.of_semWP (wp_constW 0x010001020201#64)).step fun w n3 es3 _ ⟨_, hw, _, vw⟩ => ?_
    rw [sem_pure_bind]
    exact bwp_tail (6, [w]) n3 es3 (by omega) (fun x hx => by rcases List.mem_singleton.1 hx with rfl; exact hw) (by simp [vs, vw])
  · refine (SemBWP.of_semWP (wp_constW 0x0a00020301040401#64)).step fun w n3 es3 _ ⟨_, hw, _, vw⟩ => ?_
    rw [sem_pure_bind]
    exact bwp_tail (8, [w]) n3 es3 (by omega) (fun x hx => by rcases List.mem_singleton.1 hx with rfl; exact hw) (by simp [vs, vw])

theorem bwp_programRoot (hs : IsComp H Q sponge) (gT : gVal = true) {base : Wire} {hdr : Words} {spl : W .mask} {gaps stk text : Wire}
    (hbase : base.id < n) (hhdr : Below hdr n) (hspl : spl.id < n) (hgaps : gaps.id < n) (hstk : stk.id < n) (htext : text.id < n)
    (h0 : 0 < n) (hlen : 54 ≤ hdr.length) :
    SemBWP mem sponge CallOk V g gVal n es (programRoot base hdr spl gaps stk text)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        let b := (V spl.id).getLsbD 0
        let ver := (vs V hdr).getD 1 0#64
        let entryPc := (vs V hdr).getD 2 0#64
        let slots := (vs V hdr).getD 3 0#64
        let roLen := (vs V hdr).getD 6 0#64
        let image := heapWords mem (if b then 22#64 else 13#64) 7
        let roots := heapWords mem (V base.id + (vs V hdr).getD 4 0#64) 4
        let codeTag := leavesSpec slots 3 <<< 1
        let roTag := leavesSpec roLen 6 + (leavesSpec roLen 6 <<< 1)
        image.take 4 = [ver, slots, entryPc, roLen] ∧
        (image.drop 4).take 8 = roots ∧
        image.getD 12 0#64 = V stk.id ∧
        image.getD 13 0#64 = V text.id ∧
        ((vs V hdr).drop 52).take 2 = [codeTag, roTag] ∧
        o.v V = programRootSpec H codeTag ver slots entryPc roLen
          ((vs V hdr).getD 36 0#64) ((vs V hdr).getD 37 0#64) roTag (V gaps.id) (headDgOf roots) (headDgOf (roots.drop 4))) := by
  unfold programRoot programRootSpec k
  refine (SemBWP.of_semWP (wp_constW 22#64)).step fun c22 n1 _ _ ⟨_, hc22, _, vc22⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 13#64)).step fun c13 n2 _ _ ⟨_, hc13, _, vc13⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hc13)).step fun ri n3 _ _ ⟨_, hri, _, vri⟩ => ?_
  refine (bwp_cellsM_val gT 7 hri).step fun image n4 _ _ ⟨_, bimg, limg, vimg⟩ => ?_
  refine (bwp_sameL_eq gT (take_lt bimg 4) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le (idx_lt hhdr h0 _) (by omega))
    (by simp [limg])).step
    fun _ n5 _ _ ⟨_, hsame1⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) (Nat.lt_of_lt_of_le (idx_lt hhdr h0 4) (by omega)))).step
    fun rptr n6 _ _ ⟨_, hrptr, _, vrptr⟩ => ?_
  refine (bwp_cellsM_val gT 4 hrptr).step fun roots n7 _ _ ⟨_, broots, lroots, vroots⟩ => ?_
  refine (bwp_sameL_eq gT (take_lt (drop_lt (below_mono bimg (by omega)) 4) 8) broots (by simp [limg, lroots])).step
    fun _ n8 _ _ ⟨_, hsame2⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bimg (by omega) 12) (by omega)) (by omega))).step
    fun _ n8b _ _ ⟨_, _, hreqStk⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bimg (by omega) 13) (by omega)) (by omega))).step
    fun _ n8c _ _ ⟨_, _, hreqText⟩ => ?_
  refine (bwp_leaves (Nat.lt_of_lt_of_le (idx_lt hhdr h0 3) (by omega)) 3).step fun lc n9 _ _ ⟨_, hlc, vlc⟩ => ?_
  refine (SemBWP.of_semWP (wp_shlW hlc)).step fun ctag n10 _ _ ⟨_, hctag, _, vctag⟩ => ?_
  refine (bwp_leaves (Nat.lt_of_lt_of_le (idx_lt hhdr h0 6) (by omega)) 6).step fun ro n11 _ _ ⟨_, hro, vro⟩ => ?_
  refine (SemBWP.of_semWP (wp_shlW hro)).step fun ro2 n12 _ _ ⟨_, hro2, _, vro2⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) hro2)).step fun rtag n13 _ _ ⟨_, hrtag, _, vrtag⟩ => ?_
  refine (bwp_sameL_eq gT (take_lt (drop_lt (below_mono hhdr (by omega)) 52) 2) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega) (by simp; omega)).step fun _ n14 _ _ ⟨_, hsame3⟩ => ?_
  refine (hashD_bwp hs (headD_lt' (below_mono broots (by omega)) (by omega))
    (headD_lt' (drop_lt (below_mono broots (by omega)) 4) (by simp [lroots]))).step fun top n15 _ _ ⟨_, htop, vtop⟩ => ?_
  obtain ⟨vtop, _⟩ := vtop gT
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step fun rtagSh n16 _ _ ⟨_, hrtagSh, _, vrtagSh⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW hrtagSh (by omega))).step fun rtag2 n16b _ _ ⟨_, hrtag2, _, vrtag2⟩ => ?_
  refine (hashD_bwp hs
    ⟨by dsimp only; omega, Nat.lt_of_lt_of_le (idx_lt hhdr h0 1) (by omega),
     Nat.lt_of_lt_of_le (idx_lt hhdr h0 3) (by omega), Nat.lt_of_lt_of_le (idx_lt hhdr h0 2) (by omega)⟩
    ⟨Nat.lt_of_lt_of_le (idx_lt hhdr h0 6) (by omega), Nat.lt_of_lt_of_le (idx_lt hhdr h0 36) (by omega),
     Nat.lt_of_lt_of_le (idx_lt hhdr h0 37) (by omega), hrtag2⟩).step fun seed n17 _ _ ⟨_, hseed, vseed⟩ => ?_
  obtain ⟨vseed, _⟩ := vseed gT
  refine (hashD_bwp hs hseed (htop.mono (by omega))).weaken fun o n18 _ _ ⟨_, ho, vo⟩ => ?_
  obtain ⟨vo, _⟩ := vo gT
  have hriEq : V ri.id = if (V spl.id).getLsbD 0 then 22#64 else 13#64 := by rw [vri, vc22, vc13]
  have hrptrEq : V rptr.id = V base.id + (vs V hdr).getD 4 0#64 := by rw [vrptr, idx_v (V := V) hdr (i := 4) (by omega)]
  rw [hriEq] at vimg
  rw [hrptrEq] at vroots
  have h1 : (heapWords mem (if (V spl.id).getLsbD 0 then 22#64 else 13#64) 7).take 4 =
      [(vs V hdr).getD 1 0#64, (vs V hdr).getD 3 0#64, (vs V hdr).getD 2 0#64, (vs V hdr).getD 6 0#64] := by
    have := hsame1
    simp only [vs, List.map_take, List.map_cons, List.map_nil] at this
    rw [← vs, vimg, idx_v (V := V) hdr (i := 1) (by omega), idx_v (V := V) hdr (i := 3) (by omega),
      idx_v (V := V) hdr (i := 2) (by omega), idx_v (V := V) hdr (i := 6) (by omega)] at this
    exact this
  have h2 : ((heapWords mem (if (V spl.id).getLsbD 0 then 22#64 else 13#64) 7).drop 4).take 8 =
      heapWords mem (V base.id + (vs V hdr).getD 4 0#64) 4 := by
    have := hsame2
    simp only [vs, List.map_take, List.map_drop] at this
    rw [← vs, ← vs, vimg, vroots] at this
    exact this
  have hstkEq : (heapWords mem (if (V spl.id).getLsbD 0 then 22#64 else 13#64) 7).getD 12 0#64 = V stk.id := by
    have := hreqStk gT
    rw [idx_v (V := V) image (i := 12) (by omega), vimg] at this
    exact this
  have htextEq : (heapWords mem (if (V spl.id).getLsbD 0 then 22#64 else 13#64) 7).getD 13 0#64 = V text.id := by
    have := hreqText gT
    rw [idx_v (V := V) image (i := 13) (by omega), vimg] at this
    exact this
  have hct : V ctag.id = leavesSpec ((vs V hdr).getD 3 0#64) 3 <<< 1 := by
    rw [vctag, vlc, idx_v (V := V) hdr (i := 3) (by omega)]; rfl
  have hrt : V rtag.id = leavesSpec ((vs V hdr).getD 6 0#64) 6 + (leavesSpec ((vs V hdr).getD 6 0#64) 6 <<< 1) := by
    rw [vrtag, vro2, vro, idx_v (V := V) hdr (i := 6) (by omega)]; rfl
  have h3 : ((vs V hdr).drop 52).take 2 = [V ctag.id, V rtag.id] := by
    have := hsame3
    simp only [vs, List.map_take, List.map_drop, List.map_cons, List.map_nil] at this
    exact this
  refine ⟨by omega, ho, h1, h2, hstkEq, htextEq, by rwa [hct, hrt] at h3, ?_⟩
  have hdrop : vs V (roots.drop 4) = (vs V roots).drop 4 := by simp [vs, List.map_drop]
  rw [vo, vseed, vtop, headD_v' (by omega), headD_v' (by simp [lroots]), hdrop, vroots]
  simp only [DW.v, hct, hrt, vrtag2, vrtagSh, idx_v (V := V) hdr (i := 1) (by omega), idx_v (V := V) hdr (i := 2) (by omega),
    idx_v (V := V) hdr (i := 3) (by omega), idx_v (V := V) hdr (i := 6) (by omega),
    idx_v (V := V) hdr (i := 36) (by omega), idx_v (V := V) hdr (i := 37) (by omega)]
  rfl

private theorem dwLt {a b c d : Wire} {n : Nat}
    (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) :
    DW.Lt ⟨a, b, c, d⟩ n := ⟨ha, hb, hc, hd⟩

private theorem dwAt_lt {k n : Nat} (h : k + 3 < n) : (dwAt k).Lt n :=
  ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩

theorem bwp_executionRoot (hs : IsComp H Q sponge) (gT : gVal = true)
    {program words : DW} {stk len cu nW z : Wire}
    (hpr : program.Lt n) (hw : words.Lt n) (hstk : stk.id < n) (hlen : len.id < n) (hcu : cu.id < n)
    (hnW : nW.id < n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (executionRoot program words stk len cu nW z)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        o.v V = executionRootSpec H (program.v V) (words.v V) (V stk.id) (V len.id) (V cu.id) (V nW.id)) := by
  unfold executionRoot executionRootSpec k
  have hzD : (zeroD z).Lt n := ⟨hz, hz, hz, hz⟩
  have vzD : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
  refine (SemBWP.of_semWP (wp_constW 1#64)).step fun one _ _ _ ⟨_, hone, _, vone⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW SbpfZkExec.domSbpfRegs)).step fun dRegs _ _ _ ⟨_, hdRegs, _, vdRegs⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x400000000#64)).step fun r1 _ _ _ ⟨_, hr1, _, vr1⟩ => ?_
  refine (hashD_bwp hs (dwLt (by omega) hr1 (by omega) (by omega)) (hzD.mono (by omega))).step fun h0 _ _ _ ⟨_, hh0, vh0⟩ => ?_
  obtain ⟨vh0, _⟩ := vh0 gT
  refine (SemBWP.of_semWP (wp_constW 0x200001000#64)).step fun r10 _ _ _ ⟨_, hr10, _, vr10⟩ => ?_
  refine (hashD_bwp hs (hh0.mono (by omega)) (dwLt (by omega) (by omega) hr10 (by omega))).step fun h1 _ _ _ ⟨_, hh1, vh1⟩ => ?_
  obtain ⟨vh1, _⟩ := vh1 gT
  refine (SemBWP.of_semWP (wp_constW 32768#64)).step fun cHp _ _ _ ⟨_, hcHp, _, vcHp⟩ => ?_
  refine (hashD_bwp hs (hh1.mono (by omega)) (dwLt (by omega) hcHp (by omega) (by omega))).step fun regs _ _ _ ⟨_, hregs, vregs⟩ => ?_
  obtain ⟨vregs, _⟩ := vregs gT
  refine (SemBWP.of_semWP (wp_constW SbpfChiplets.domSbpfCalls)).step fun dom _ _ _ ⟨_, hdom, _, vdom⟩ => ?_
  refine (hashD_bwp hs (dwLt hdom (by omega) (by omega) (by omega)) (hzD.mono (by omega))).step fun t0 _ _ _ ⟨_, ht0, vt0⟩ => ?_
  obtain ⟨vt0, _⟩ := vt0 gT
  refine (hashD_bwp hs ht0 (dwLt (by omega) (by omega) (by omega) (by omega))).step fun tape _ _ _ ⟨_, htape, vtape⟩ => ?_
  obtain ⟨vtape, _⟩ := vtape gT
  refine (hashD_bwp hs (hpr.mono (by omega)) (hregs.mono (by omega))).step fun pr _ _ _ ⟨_, hprR, vprR⟩ => ?_
  obtain ⟨vprR, _⟩ := vprR gT
  refine (hashD_bwp hs (hw.mono (by omega)) (htape.mono (by omega))).step fun wt _ _ _ ⟨_, hwt, vwt⟩ => ?_
  obtain ⟨vwt, _⟩ := vwt gT
  refine (hashD_bwp hs (hprR.mono (by omega)) hwt).step fun both _ _ _ ⟨_, hboth, vboth⟩ => ?_
  obtain ⟨vboth, _⟩ := vboth gT
  refine (SemBWP.of_semWP (wp_constW SbpfSparse.domSparse)).step fun dSp _ _ _ ⟨_, hdSp, _, vdSp⟩ => ?_
  refine (hashD_bwp hs (hboth.mono (by omega)) (dwLt hdSp (by omega) (by omega) (by omega))).step fun op _ _ _ ⟨_, hop, vop⟩ => ?_
  obtain ⟨vop, _⟩ := vop gT
  refine (hashD_bwp hs hop (hzD.mono (by omega))).weaken fun o _ _ _ ⟨_, ho, vo⟩ => ?_
  obtain ⟨vo, _⟩ := vo gT
  refine ⟨by omega, ho, ?_⟩
  rw [vo, vop, vboth, vprR, vwt, vregs, vh1, vh0, vtape, vt0, vzD]
  simp only [DW.v, vdRegs, vr1, vr10, vcHp, vone, vdom, vdSp, vz]

end Helpers

/-! ## Region 26: `touches` -/

section Regions
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {SparseOk : Heap → SpongeRel → Word → Word → Prop}

def outerContract (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (SparseOk : Heap → SpongeRel → Word → Word → Prop) (r : SRec) : Prop :=
  r.status = 0#64 →
    (r.region = 0#64 → r.arg0 = 23#64 → r.arg1 = 9#64 → r.carry.length = 1 →
      SparseOk mem sponge (r.carry.getD 0 0#64) r.ret) ∧
    (r.region = 26#64 → r.carry.length = 7 →
      TouchesOk H mem r.arg0 r.arg1 (r.carry.getD 0 0#64) (r.carry.getD 1 0#64)
        (r.carry.getD 2 0#64) (dgAt r.carry 3) r.ret) ∧
    (r.region = 27#64 → r.carry.length = 1 →
      Nonempty (ProjectOk H Q mem false r.arg0 r.arg1 (r.carry.getD 0 0#64) r.ret)) ∧
    (r.region = 28#64 → r.carry.length = 1 →
      Nonempty (ProjectOk H Q mem true r.arg0 r.arg1 (r.carry.getD 0 0#64) r.ret)) ∧
    (r.region = 29#64 → r.arg0 = 0#64 → r.carry.length = 1 →
      OpTabBothOk mem r.arg1 (r.carry.getD 0 0#64)) ∧
    (r.region = 25#64 → r.carry.length = 6 →
      RunsOk H Q mem sponge SparseOk r.arg1 (dgAt r.carry 0) (r.carry.getD 4 0#64) (r.carry.getD 5 0#64) r.ret) ∧
    (r.region = 24#64 → r.carry.length = 8 →
      Nonempty (EntryOk H Q mem sponge SparseOk (fun _ => dgAt r.carry 0) (fun _ => dgAt r.carry 4) (fun _ => recAt mem r.ret) r.ret))

set_option maxHeartbeats 800000 in
private theorem touches_tail_bwp (hs : IsComp H Q sponge) {V : Nat → Word} {n0 : Nat} {es : ESt}
    {a0 a1 : Word} {cs : List Word}
    {addrW oldW newW z baW : Wire} {actW : W .mask}
    (hn0 : 10 ≤ n0) (haddr : addrW.id < n0) (hold : oldW.id < n0) (hnew : newW.id < n0)
    (hz : z.id < n0) (hbaW : baW.id < n0) (hactW : actW.id < n0)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hvc : ∀ j < 7, V (2 + j) = cs.getD j 0#64)
    (vz : V z.id = 0#64)
    (hrow : (⟨V addrW.id, V oldW.id, V newW.id⟩ : Touched) = dictRowAt mem (cs.getD 0 0#64) a0.toNat)
    (hbaEq : V baW.id = (inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
        (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).1)
    (hact : (V actW.id).getLsbD 0 =
        (decide (V addrW.id >>> 32 = 4#64) &&
         !(inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
           (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
         decide ((inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
           (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
           if decide (cs.getD 2 0#64 = 0#64) then 109 else 36))) :
    SemBWP mem sponge (outerContract H Q mem sponge SparseOk) V ⟨9⟩ true n0 es
      (do
        let j ← muxW actW baW z
        let (before, after) ← consReadW (← (⟨3⟩ : Wire) +w j).toConsPtr
        requireEqW oldW (← muxW actW before z)
        requireEqW newW (← muxW actW after newW)
        let dig ← hashD (dwAt 5) ⟨addrW, oldW, newW, ⟨0⟩⟩
        let next ← addKW (⟨0⟩ : Wire) 1#64
        sem_if (← next <w (⟨1⟩ : Wire)) then
          callNextW (← constW 26#64) next (⟨1⟩ : Wire) ([⟨2⟩, ⟨3⟩, ⟨4⟩] ++ dig.wires)
        else
          return (← allocD dig).fromHashPtr)
      (fun ret _ _ => TouchesOk H mem a0 a1 (cs.getD 0 0#64) (cs.getD 1 0#64)
        (cs.getD 2 0#64) (dgAt cs 3) (V ret.id)) := by
  refine (SemBWP.of_semWP (wp_muxW hactW hbaW hz)).step fun jW _ _ _ ⟨_, hjW, _, vjW⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) hjW)).step fun ptrW _ _ _ ⟨_, hptrW, _, vptrW⟩ => ?_
  refine (bwp_consReadW (p := ptrW.toConsPtr) hptrW).step fun ⟨befW, aftW⟩ _ _ _ ⟨_, hbefW, haftW, hread, _⟩ => ?_
  dsimp only at hbefW haftW hread ⊢
  obtain ⟨vbefW, vaftW⟩ := hread rfl
  refine (SemBWP.of_semWP (wp_muxW (by omega) hbefW (by omega))).step fun expOld _ _ _ ⟨_, hexpOld, _, vexpOld⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) hexpOld)).step fun _ _ _ _ ⟨_, _, hreqOld⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step fun expNew _ _ _ ⟨_, hexpNew, _, vexpNew⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) hexpNew)).step fun _ _ _ _ ⟨_, _, hreqNew⟩ => ?_
  refine (hashD_bwp hs (dwAt_lt (by omega)) (dwLt (by omega) (by omega) (by omega) (by dsimp only; omega))).step
    fun dig _ _ _ ⟨_, hdig, vdig⟩ => ?_
  obtain ⟨vdig, _⟩ := vdig rfl
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step fun nextW _ _ _ ⟨_, hnextW, _, vnextW⟩ => ?_
  refine (SemBWP.of_semWP (wp_ltW hnextW (by dsimp only; omega))).step fun moreW _ _ _ ⟨_, hmoreW, _, vmoreW⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 26#64)).step fun c26 nC26 _ _ ⟨_, hc26, _, vc26⟩ => ?_
  refine (bwp_ifW (by omega)
    (Q1 := fun tv n2 _ => nC26 < n2 ∧ tv.id < n2 ∧
      ((V moreW.id).getLsbD 0 = true →
        TouchesOk H mem (V nextW.id) (V 1) (V 2) (V 3) (V 4) (dig.v V) (V tv.id)))
    (Q2 := fun fv n4 _ => nC26 < n4 ∧ fv.id < n4 ∧
      ((V moreW.id).getLsbD 0 = false → recAt mem (V fv.id) = dig.v V))
    (fun g1 n1 es1 hn1 hg1 => by
      refine (bwp_callNextW (by omega) (by omega) (by dsimp only; omega) (by
        intro w hw; simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (dsimp only; omega) | exact Nat.lt_of_lt_of_le hdig.a (by omega) | exact Nat.lt_of_lt_of_le hdig.b (by omega) | exact Nat.lt_of_lt_of_le hdig.c (by omega) | exact Nat.lt_of_lt_of_le hdig.d (by omega))).weaken
        fun ret _ _ _ ⟨_, hret, hcall, _⟩ => ⟨by omega, hret, fun hm => by
          have hc := (hcall (by rw [hm]; rfl) rfl).2.1 (by rw [vc26]) (by simp [DW.wires])
          simpa only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, dgAt, DW.v, List.getD_cons_zero, List.getD_cons_succ] using hc⟩)
    (fun _ _ _ _ g2 n3 es3 hn3 hg2 => by
      refine (allocD_bwp (hdig.mono (by omega))).step fun ptr _ _ _ ⟨_, hptr, vptr⟩ => ?_
      exact .pure fun _ _ _ => ⟨by omega, by dsimp only [W.fromHashPtr]; omega, fun hm => vptr (by rw [hm]; rfl)⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1⟩)).weaken ?_
  intro ret _ _ _ ⟨tv, fv, _, _, _, _, _, _, _, _, hq1, hq2, vret⟩
  intro hlt
  have hvdict : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hvdense : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have hvver : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
  have hacc : (dwAt 5).v V = dgAt cs 3 :=
    Dg.ext (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide))
  have hmatch : touchMatches mem (cs.getD 1 0#64) (cs.getD 2 0#64) (dictRowAt mem (cs.getD 0 0#64) a0.toNat) := by
    rw [← hrow]
    unfold touchMatches
    dsimp only
    have hjVal : (V actW.id).getLsbD 0 = true →
        V jW.id = (inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
          (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).1 := by
      intro ht
      simp only [vjW, ht, ↓reduceIte, hbaEq]
    have holdEq := hreqOld rfl
    have hnewEq := hreqNew rfl
    rw [vexpOld, vz] at holdEq
    rw [vexpNew] at hnewEq
    constructor
    · intro ht
      have ht' : (V actW.id).getLsbD 0 = true := by rwa [hact]
      simp only [ht', ↓reduceIte] at holdEq hnewEq
      simp only [vbefW, W.toConsPtr, vptrW, hvdense, hjVal ht'] at holdEq
      simp only [vaftW, W.toConsPtr, vptrW, hvdense, hjVal ht'] at hnewEq
      exact ⟨holdEq, hnewEq⟩
    · intro hf
      have hf' : (V actW.id).getLsbD 0 = false := by rwa [hact]
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at holdEq
      exact holdEq
  have hnextNat : (V nextW.id).toNat = a0.toNat + 1 := by
    simp only [vnextW, h0, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a1.isLt
    omega
  have hdigEq : dig.v V = H (dgAt cs 3) ⟨(dictRowAt mem (cs.getD 0 0#64) a0.toNat).addr,
      (dictRowAt mem (cs.getD 0 0#64) a0.toNat).before,
      (dictRowAt mem (cs.getD 0 0#64) a0.toNat).after, BitVec.ofNat 64 a0.toNat⟩ := by
    rw [vdig, hacc]; simp only [DW.v, h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg (fun t : Touched => H (dgAt cs 3) ⟨t.addr, t.before, t.after, a0⟩) hrow
  have hmoreVal : (V moreW.id).getLsbD 0 = decide (a0.toNat + 1 < a1.toNat) := by
    simp only [vmoreW, h1, maskOf_getLsbD_zero, hnextNat]
  by_cases hlt1 : a0.toNat + 1 < a1.toNat
  · have hm : (V moreW.id).getLsbD 0 = true := by rw [hmoreVal, decide_eq_true hlt1]
    simp only [vret, hm, ↓reduceIte]
    have hrec := hq1.2.2 hm
    rw [h1, hvdict, hvdense, hvver] at hrec
    obtain ⟨hch, hall⟩ := hrec (by omega)
    have hsub : a1.toNat - a0.toNat = (a1.toNat - (a0.toNat + 1)) + 1 := by omega
    rw [hnextNat] at hch hall
    rw [hsub, dictRowsFrom, rowChain]
    refine ⟨?_, fun k hk1 hk2 => ?_⟩
    · rw [hch, hdigEq]; rfl
    · by_cases hk0 : k = a0.toNat
      · subst hk0; exact hmatch
      · exact hall k (by omega) hk2
  · have hm : (V moreW.id).getLsbD 0 = false := by rw [hmoreVal, decide_eq_false hlt1]
    simp only [vret, hm, Bool.false_eq_true, ↓reduceIte]
    have hsub : a1.toNat - a0.toNat = 1 := by omega
    rw [hsub, dictRowsFrom, dictRowsFrom, rowChain, rowChain, hq2.2.2 hm, hdigEq]
    refine ⟨rfl, fun k hk1 hk2 => ?_⟩
    rw [show k = a0.toNat by omega]; exact hmatch

theorem touches_bwp (hs : IsComp H Q sponge) {V : Nat → Word} {es : ESt}
    {a0 a1 : Word} {cs : List Word} (_hcs : cs.length = 7)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hvc : ∀ j < 7, V (2 + j) = cs.getD j 0#64) :
    SemBWP mem sponge (outerContract H Q mem sponge SparseOk) V ⟨9⟩ true 10 es touches
      (fun ret _ _ => TouchesOk H mem a0 a1 (cs.getD 0 0#64) (cs.getD 1 0#64)
        (cs.getD 2 0#64) (dgAt cs 3) (V ret.id)) := by
  unfold touches arg0W arg1W carryInW k atCell
  simp only [sem_pure_bind]
  refine (bwp_dictionary (by dsimp only; omega) (by dsimp only; omega) rfl).step fun ⟨addrW, oldW, newW⟩ _ _ _ ⟨_, haddr, hold, hnew, vaddr, vold, vnew⟩ => ?_
  dsimp only at haddr hold hnew vaddr vold vnew ⊢
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z _ _ _ ⟨_, hz, _, vz⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun hi32 _ _ _ ⟨_, hhi32, _, vhi32⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 4#64)).step fun c4 _ _ _ ⟨_, hc4, _, vc4⟩ => ?_
  refine (SemBWP.of_semWP (wp_eqW (by omega) hc4)).step fun isIn _ _ _ ⟨_, hisIn, _, visIn⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0xffffffff#64)).step fun m32 _ _ _ ⟨_, hm32, _, vm32⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW (by omega) hm32)).step fun lo32 _ _ _ ⟨_, hlo32, _, vlo32⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW hlo32)).step fun posW _ _ _ ⟨_, hposW, _, vposW⟩ => ?_
  refine (bwp_inputIndex hposW [17, 29]).step fun ⟨aIdx, pa⟩ _ _ _ ⟨_, haIdx, hpa, vaIdx⟩ => ?_
  dsimp only at haIdx hpa vaIdx ⊢
  refine (bwp_inputIndex (by omega) [33, 56, 89, 101]).step fun ⟨bIdx, pb⟩ _ _ _ ⟨_, hbIdx, hpb, vbIdx⟩ => ?_
  dsimp only at hbIdx hpb vbIdx ⊢
  refine (SemBWP.of_semWP (wp_isZeroW (by dsimp only; omega))).step fun splW _ _ _ ⟨_, hsplW, _, vsplW⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW hsplW (by omega) (by omega))).step fun padW _ _ _ ⟨_, hpadW, _, vpadW⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step fun baW _ _ _ ⟨_, hbaW, _, vbaW⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 109#64)).step fun c109 _ _ _ ⟨_, hc109, _, vc109⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 36#64)).step fun c36 _ _ _ ⟨_, hc36, _, vc36⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hc36)).step fun limW _ _ _ ⟨_, hlimW, _, vlimW⟩ => ?_
  refine (SemBWP.of_semWP (wp_ltW (by omega) hlimW)).step fun inBdW _ _ _ ⟨_, hinBdW, _, vinBdW⟩ => ?_
  refine (SemBWP.of_semWP (wp_notW (by omega))).step fun npad _ _ _ ⟨_, hnpad, _, vnpad⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW (by omega) hnpad)).step fun act0W _ _ _ ⟨_, hact0W, _, vact0W⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW hact0W (by omega))).step fun actW _ _ _ ⟨_, hactW, _, vactW⟩ => ?_
  have hvdict : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hvver : V 4 = cs.getD 2 0#64 := hvc 2 (by decide)
  have hrow : (⟨V addrW.id, V oldW.id, V newW.id⟩ : Touched) = dictRowAt mem (cs.getD 0 0#64) a0.toNat := by
    simp only [dictRowAt, vaddr, vold, vnew, hvdict, h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hisIn : (V isIn.id).getLsbD 0 = decide (V addrW.id >>> 32 = 4#64) := by
    rw [visIn, vhi32, vc4, maskOf_getLsbD_zero]; rfl
  have hpos : V posW.id = (V addrW.id &&& 0xffffffff#64) >>> 3 := by
    rw [vposW, vlo32, vm32]; rfl
  have hspl : (V splW.id).getLsbD 0 = decide (cs.getD 2 0#64 = 0#64) := by
    rw [vsplW, hvver, maskOf_getLsbD_zero]
  have hpad : (V padW.id).getLsbD 0 = (inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
      (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).2 := by
    rw [vpadW, hspl]
    cases decide (cs.getD 2 0#64 = 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpos]; exact congrArg Prod.snd vaIdx
    · simp only [↓reduceIte]; rw [← hpos]; exact congrArg Prod.snd vbIdx
  have hbaEq : V baW.id = (inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
      (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).1 := by
    rw [vbaW, hspl]
    cases decide (cs.getD 2 0#64 = 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpos]; exact congrArg Prod.fst vaIdx
    · simp only [↓reduceIte]; rw [← hpos]; exact congrArg Prod.fst vbIdx
  have hlimEq : (V limW.id).toNat = if decide (cs.getD 2 0#64 = 0#64) then 109 else 36 := by
    rw [vlimW, hspl, vc109, vc36]
    cases decide (cs.getD 2 0#64 = 0#64) <;> decide
  have hinBd : (V inBdW.id).getLsbD 0 =
      decide ((inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
        (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
        if decide (cs.getD 2 0#64 = 0#64) then 109 else 36) := by
    rw [vinBdW, maskOf_getLsbD_zero, hbaEq, hlimEq]
  have hact : (V actW.id).getLsbD 0 =
      (decide (V addrW.id >>> 32 = 4#64) &&
       !(inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
         (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).2 &&
       decide ((inputIndexSpec ((V addrW.id &&& 0xffffffff#64) >>> 3)
         (if decide (cs.getD 2 0#64 = 0#64) then [33, 56, 89, 101] else [17, 29])).1.toNat <
         if decide (cs.getD 2 0#64 = 0#64) then 109 else 36)) := by
    rw [vactW, BitVec.getLsbD_and, vact0W, BitVec.getLsbD_and, hisIn, vnpad, BitVec.getLsbD_not, hpad, hinBd]; simp
  exact touches_tail_bwp hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hactW
    h0 h1 hvc vz hrow hbaEq hact

/-! ## Regions 27 & 28: `project false` (counter) & `project true` (SPL TransferChecked) -/

theorem project_bwp (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (spl : Bool)
    {V : Nat → Word} {es : ESt} {a0 a1 : Word} {cs : List Word} (_hcs : cs.length = 1)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hvc : ∀ j < 1, V (2 + j) = cs.getD j 0#64) :
    SemBWP mem sponge (outerContract H Q mem sponge SparseOk) V ⟨3⟩ true 4 es (project spl)
      (fun ret _ _ => Nonempty (ProjectOk H Q mem spl a0 a1 (cs.getD 0 0#64) (V ret.id))) := by
  unfold project accounts arg0W arg1W carryInW k atCell
  simp only [sem_pure_bind]
  let pW : Wire := ⟨0⟩; let dictW : Wire := ⟨1⟩; let nW : Wire := ⟨2⟩
  have hpW : pW.id < 4 := by decide
  have hdictW : dictW.id < 4 := by decide
  have hnW : nW.id < 4 := by decide
  have vpW : V pW.id = V 0 := rfl
  have vdictW : V dictW.id = V 1 := rfl
  have vnW : V nW.id = V 2 := rfl
  refine (bwp_cellsM_val rfl 5 hpW).step fun adv _ _ _ ⟨_, badv, ladv, vadv⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 4#64)).step fun c4 _ _ _ ⟨_, hc4, _, vc4⟩ => ?_
  refine (bwp_cellsM_val rfl 2 hc4).step fun pref _ _ _ ⟨_, bpref, lpref, vpref⟩ => ?_
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step fun denseW _ _ _ ⟨_, hdenseW, _, vdenseW⟩ => ?_
  refine (bwp_accountsGo hdenseW (if spl then [1, 20, 34, 57, 76, 90] else [1, 16, 18]) rfl 0
    (if spl then 109 else 36) (Nat.le_refl _)).step fun ⟨aW, bW⟩ _ _ _ ⟨_, baW, bbW, laW, lbW, hab⟩ => ?_
  dsimp only at baW bbW laW lbW hab ⊢
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (if spl then 20 else 11)))).step fun cPr _ _ _ ⟨_, hcPr, _, vcPr⟩ => ?_
  refine (bwp_cellsM_val rfl 2 hcPr).step fun prCells _ _ _ ⟨_, bprC, lprC, vprC⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z _ _ _ ⟨_, hz, _, vz⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 11#64)).step fun c11 _ _ _ ⟨_, hc11, _, vc11⟩ => ?_
  refine (bwp_cellsM_val rfl 2 hc11).step fun cntCells _ _ _ ⟨_, bcntC, lcntC, vcntC⟩ => ?_
  refine bwp_tokenId.step fun tokD _ _ _ ⟨_, htokD, vtokD⟩ => ?_
  refine (bwp_literal "SolanaSquared bridge program v1.").step fun brLit nBr _ _ ⟨_, bbrLit, _, vbrLit⟩ => ?_
  let payerAt := if spl then 90 else 18
  let progD := headD prCells
  let cntD := headD cntCells
  let brD := headD brLit.2
  let payerD := headD (aW.drop (payerAt + 1))
  let srcD := headD (aW.drop 2)
  let lifeD : DW := ⟨idx pref 1, idx pref 2, idx pref 3, idx adv 3⟩
  let keysW : List DW := if spl then [payerD, srcD, headD (aW.drop 58), headD (aW.drop 35)] else [payerD, srcD]
  have hbrLen : 4 ≤ brLit.2.length := by
    have := congrArg List.length vbrLit
    rw [vs, List.length_map] at this
    rw [this]; decide
  have hkeysLt : ∀ d ∈ keysW, d.Lt nBr := by
    cases spl <;> intro d hd <;> simp only [keysW, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hd
    · rcases hd with rfl | rfl
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) _) (by simp [laW, payerAt])
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) 2) (by simp [laW])
    · rcases hd with rfl | rfl | rfl | rfl
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) _) (by simp [laW, payerAt])
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) 2) (by simp [laW])
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) 58) (by simp [laW])
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) 35) (by simp [laW])
  have hfixedLt : ∀ d ∈ [zeroD z, cntD, tokD, brD], d.Lt nBr := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact dwLt (by omega) (by omega) (by omega) (by omega)
    · exact headD_lt' (below_mono bcntC (by omega)) (by omega)
    · exact htokD.mono (by omega)
    · exact headD_lt' bbrLit hbrLen
  refine (bwp_apartKeys rfl [zeroD z, cntD, tokD, brD] keysW [] hfixedLt hkeysLt (fun _ h => absurd h List.not_mem_nil)).step
    fun _ _ _ _ ⟨_, hndKeys, hapartFixed, _⟩ => ?_
  refine (bwp_checkAccount rfl (below_mono baW (by omega)) (dwLt (by omega) (by omega) (by omega) (by omega)) (by omega)
    payerAt 0 0x101ff (by cases spl <;> simp [laW, payerAt])).step fun _ _ _ _ ⟨_, hpayChk⟩ => ?_
  refine (bwp_payerPair hs hp rfl (headD_lt' (drop_lt (below_mono baW (by omega)) (payerAt + 1)) (by cases spl <;> simp [laW, payerAt]))
    (Nat.lt_of_lt_of_le (idx_lt baW (by omega) (payerAt + 9)) (by omega))
    (dwLt (by omega) (by omega) (by omega) (by omega)) (by simp [DW.v, vz, Dg.zero])).step
    fun feePair _ _ _ ⟨_, hfeePair, hfeeLt1, hfeeLt2, vfeePair, qfeePair⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (if spl then 4 else 2)))).step fun cAcc _ _ _ ⟨_, hcAcc, _, vcAcc⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt baW (by omega) 0) (by omega)) hcAcc)).step
    fun _ _ _ _ ⟨_, _, hnumAcc⟩ => ?_
  -- Branch on `spl` for `ix`, `tailWords`, accounts, and `posted`
  have hvp : V pW.id = a0 := by rw [vpW, h0]
  have hvdict : V dictW.id = a1 := by rw [vdictW, h1]
  have hvn : V nW.id = cs.getD 0 0#64 := by rw [vnW, hvc 0 (by decide)]
  have hvdense : V denseW.id = a0 + 5#64 := by rw [vdenseW, hvp]
  have hvprog : progD.v V = headDgAt mem (if spl then 20#64 else 11#64) := by
    rw [headD_v' (by omega), vprC, vcPr]; cases spl <;> rfl
  have hvcnt : cntD.v V = headDgAt mem 11#64 := by
    rw [headD_v' (by omega), vcntC, vc11]; rfl
  have hvbr : brD.v V = bridgeIdSpec := by
    rw [headD_v' hbrLen, vbrLit]; rfl
  have hvlife : lifeD.v V = ⟨(mem 4#64).2, (mem 5#64).1, (mem 5#64).2, (mem (a0 + 1#64)).2⟩ := by
    have h1' : V (idx pref 1).id = (mem 4#64).2 := by
      rw [idx_v (V := V) pref (i := 1) (by omega), vpref, vc4]; rfl
    have h2' : V (idx pref 2).id = (mem 5#64).1 := by
      rw [idx_v (V := V) pref (i := 2) (by omega), vpref, vc4]; rfl
    have h3' : V (idx pref 3).id = (mem 5#64).2 := by
      rw [idx_v (V := V) pref (i := 3) (by omega), vpref, vc4]; rfl
    have h4' : V (idx adv 3).id = (mem (a0 + 1#64)).2 := by
      rw [idx_v (V := V) adv (i := 3) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 1 (by decide)).2
    exact Dg.ext h1' h2' h3' h4'
  have hvslot : V (idx adv 2).id = (mem (a0 + 1#64)).1 := by
    rw [idx_v (V := V) adv (i := 2) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 1 (by decide)).1
  have hvmark : V (idx adv 5).id = (mem (a0 + 2#64)).2 := by
    rw [idx_v (V := V) adv (i := 5) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 2 (by decide)).2
  have hvamt : V (idx adv 6).id = (mem (a0 + 3#64)).1 := by
    rw [idx_v (V := V) adv (i := 6) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 3 (by decide)).1
  have hvdec : V (idx adv 7).id = (mem (a0 + 3#64)).2 := by
    rw [idx_v (V := V) adv (i := 7) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 3 (by decide)).2
  have hvw0 : V (idx adv 8).id = (mem (a0 + 4#64)).1 := by
    rw [idx_v (V := V) adv (i := 8) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 4 (by decide)).1
  have hvw1 : V (idx adv 9).id = (mem (a0 + 4#64)).2 := by
    rw [idx_v (V := V) adv (i := 9) (by omega), vadv, hvp]; exact (heapWords_getD mem a0 5 4 (by decide)).2
  have hvpayer : payerD.v V = headDgOf ((vs V aW).drop (payerAt + 1)) := by
    rw [headD_v' (by cases spl <;> simp [laW, payerAt])]; simp only [vs, List.map_drop]
  have hvsrc : srcD.v V = headDgOf ((vs V aW).drop 2) := by
    rw [headD_v' (by cases spl <;> simp [laW])]; simp only [vs, List.map_drop]
  have hlamPayer : V (idx aW (payerAt + 9)).id = (vs V aW).getD (payerAt + 9) 0#64 :=
    idx_v (V := V) aW (i := payerAt + 9) (by cases spl <;> simp [laW, payerAt])
  cases spl
  · -- `spl = false` (counter)
    simp only [Bool.false_eq_true, ↓reduceIte] at laW lbW hab vcAcc hvprog
    refine (SemBWP.of_semWP (wp_requireLtW (by omega) (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 6) (by omega)))).step
      fun _ _ _ _ ⟨_, _, hamtPos⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 256#64)).step fun c256 _ _ _ ⟨_, hc256, _, vc256⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 6) (by omega)) hc256)).step
      fun _ _ _ _ ⟨_, _, hamtLt⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 1#64)).step fun c1 _ _ _ ⟨_, hc1, _, vc1⟩ => ?_
    refine (bwp_pack [(8, [c1]), (1, [idx adv 6]), (32, progD.wires)] (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact hc1
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact Nat.lt_of_lt_of_le (idx_lt badv (by omega) 6) (by omega)
      · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt (headD_lt' bprC (by omega)) w hw) (by omega))).step
      fun tailW _ _ _ ⟨_, btail, vtail⟩ => ?_
    have htailLen : tailW.2.length = 6 := by
      have := congrArg (fun p => p.2.length) vtail
      simpa [vs, packSpec, packPartsSpec, packWordsSpec, setSpec, setXorSpec, DW.wires] using this
    refine (bwp_sameL_eq rfl (drop_lt (below_mono baW (by omega)) 30) btail (by simp [laW, htailLen])).step fun _ _ _ _ ⟨_, hsameTail⟩ => ?_
    refine (bwp_written rfl (by dsimp only; omega) (by dsimp only; omega) (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 8) (by omega)) 16).step
      fun _ _ _ _ ⟨_, hw0lt, hw0addr⟩ => ?_
    refine (bwp_checkAccount rfl (below_mono baW (by omega)) (headD_lt' (below_mono bprC (by omega)) (by omega))
      (by omega) 1 40 0x100ff (by omega)).step fun _ _ _ _ ⟨_, hcntChk⟩ => ?_
    refine (sameD_bwp (headD_lt' (drop_lt (below_mono baW (by omega)) 12) (by simp [laW]))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 19) (by simp [laW]))).step fun _ _ _ _ ⟨_, hcntOwn⟩ => ?_
    refine (bwp_guestPair hs hp rfl (headD_lt' (below_mono bprC (by omega)) (by omega))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 2) (by simp [laW]))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 19) (by simp [laW]))
      (dwLt (by omega) (by omega) (by omega) (by omega))
      (Nat.lt_of_lt_of_le (idx_lt baW (by omega) 10) (by omega))
      (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 5) (by omega))
      (Nat.lt_of_lt_of_le (idx_lt baW (by omega) 16) (by omega))
      (Nat.lt_of_lt_of_le (idx_lt bbW (by omega) 16) (by omega))
      (by simp [DW.v, vz, Dg.zero])
      (by rw [idx_v (V := V) aW (i := 10) (by omega)]; exact hcntChk.lam_lt)).step fun gPair _ _ _ ⟨_, hgPair, vgPair, qgPair⟩ => ?_
    refine (bwp_posted hs hp rfl false
      (hkeys := fun d hd => by
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact headD_lt' (drop_lt (below_mono baW (by omega)) 19) (by simp [laW])
        · exact headD_lt' (drop_lt (below_mono baW (by omega)) 2) (by simp [laW]))
      (headD_lt' (below_mono bprC (by omega)) (by omega))
      ⟨Nat.lt_of_lt_of_le (idx_lt bpref (by omega) 1) (by omega),
       Nat.lt_of_lt_of_le (idx_lt bpref (by omega) 2) (by omega),
       Nat.lt_of_lt_of_le (idx_lt bpref (by omega) 3) (by omega),
       Nat.lt_of_lt_of_le (idx_lt badv (by omega) 3) (by omega)⟩
      (fun w hw => by rcases List.mem_singleton.1 hw with rfl; exact Nat.lt_of_lt_of_le (idx_lt badv (by omega) 6) (by omega))
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact hfeePair.mono (by omega)
        · exact hgPair)
      (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 2) (by omega))).weaken fun ret _ _ _ ⟨_, _, hclaimEq, hclaimIn⟩ => ?_
    have hvsTail : (vs V aW).drop 30 = (packSpec [(8, [1#64]), (1, [(mem (a0 + 3#64)).1]), (32, (headDgAt mem 11#64).words)]).2 := by
      have h1 := hsameTail
      rw [vs, List.map_drop, ← vs] at h1
      have hv2 : vs V tailW.2 = (packSpec [(8, [V c1.id]), (1, [V (idx adv 6).id]), (32, vs V progD.wires)]).2 := congrArg Prod.snd vtail
      rw [h1, hv2]
      simp [vs, vc1, hvamt, DW.wires, DW.v, Dg.words, ← hvprog]
    have ha10 : V (idx aW 10).id = (vs V aW).getD 10 0#64 := idx_v aW (by omega)
    have ha16 : V (idx aW 16).id = (vs V aW).getD 16 0#64 := idx_v aW (by omega)
    have hb16 : V (idx bW 16).id = (vs V bW).getD 16 0#64 := idx_v bW (by omega)
    let items : List EvItem := [
      .posted,
      .write (payerD.v V) (some (wallet ((vs V aW).getD 27 0#64 + feeW))) (wallet ((vs V aW).getD 27 0#64)),
      .write (srcD.v V) (some (.svm ((vs V aW).getD 10 0#64).toNat none (wide (guestHashSpec (mem (a0 + 2#64)).2 (progD.v V) (payerD.v V) ((vs V aW).getD 16 0#64)))))
                        (.svm ((vs V aW).getD 10 0#64).toNat none (wide (guestHashSpec (mem (a0 + 2#64)).2 (progD.v V) (payerD.v V) ((vs V bW).getD 16 0#64))))
    ]
    have hkeysMap : keysW.map (DW.v V) = [payerD.v V, srcD.v V] := rfl
    have htxEq : postedTxSpec H false (List.map (DW.v V) [headD (List.drop (18 + 1) aW), headD (List.drop 2 aW)])
        (DW.v V (headD prCells)) (DW.v V { a := idx pref 1, b := idx pref 2, c := idx pref 3, d := idx adv 3 }) (1, vs V [idx adv 6]) =
        postedTxSpec H false [payerD.v V, srcD.v V] (progD.v V) (lifeD.v V) (1, [(mem (a0 + 3#64)).1]) := by
      simp [payerD, payerAt, srcD, progD, lifeD, vs, hvamt]
    have hblksEq : [postedTxSpec H false [payerD.v V, srcD.v V] (progD.v V) (lifeD.v V) (1, [(mem (a0 + 3#64)).1]),
        SolanaSquared.Book.posted] ++
        ([feePair, gPair].map (DW.v V)).flatMap (fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d]) ++ [evEnd feeW (V (idx adv 2).id)] =
        evBlocks H (postedTxSpec H false [payerD.v V, srcD.v V] (progD.v V) (lifeD.v V) (1, [(mem (a0 + 3#64)).1]))
          (mem (a0 + 1#64)).1 feeW items := by
      simp only [evBlocks, items, EvItem.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, vfeePair, vgPair, hlamPayer, ha10, ha16, hb16, hvmark, hvslot, List.cons_append, List.nil_append]
      rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hclaimEq hclaimIn
    rw [htxEq, hblksEq] at hclaimEq hclaimIn
    refine ⟨{
      a := vs V aW, b := vs V bW, len_a := by simp [vs, laW], len_b := by simp [vs, lbW]
      mem_ab := fun j hj => by simpa [hvdense] using hab j hj
      program := progD.v V, program_eq := hvprog
      counter_prog := cntD.v V, counter_eq := hvcnt
      slot := (mem (a0 + 1#64)).1, slot_eq := rfl
      nonce := (mem (a0 + 1#64)).2, nonce_eq := rfl
      life := lifeD.v V, life_eq := hvlife
      payer := payerD.v V, payer_eq := hvpayer
      src := srcD.v V, src_eq := hvsrc
      keys := [payerD.v V, srcD.v V], keys_eq := rfl
      keys_nodup := hndKeys
      keys_apart := fun k hk f hf => by
        obtain ⟨kw, hkw, rfl⟩ := List.mem_map.1 (show k ∈ keysW.map (DW.v V) from hk)
        have hzeroV : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
        have hf' : f ∈ ([zeroD z, cntD, tokD, brD]).map (DW.v V) := by
          simpa only [List.map_cons, List.map_nil, hzeroV, hvcnt, vtokD, hvbr] using hf
        obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hf'
        exact hapartFixed kw hkw fw hfw
      payer_chk := by simpa [payerAt, zeroD, DW.v, vz, Dg.zero] using hpayChk
      payer_lam := (vs V aW).getD 27 0#64, payer_lam_eq := rfl
      payer_fee_lt := ⟨by rwa [hlamPayer] at hfeeLt1, by rwa [hlamPayer] at hfeeLt2⟩
      num_accounts := by have := hnumAcc rfl; rwa [idx_v (V := V) aW (i := 0) (by omega), vcAcc] at this
      ix := (1, [(mem (a0 + 3#64)).1])
      tail_eq := by simpa [hvprog] using hvsTail
      tx := postedTxSpec H false [payerD.v V, srcD.v V] (progD.v V) (lifeD.v V) (1, [(mem (a0 + 3#64)).1])
      tx_eq := rfl
      items := items
      items_nodup := by
        change [payerD.v V, srcD.v V].Nodup
        exact hndKeys
      items_in := fun x hx => by
        simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · trivial
        · have hlp : V (idx aW (payerAt + 9)).id = (vs V aW).getD 27 0#64 := hlamPayer
          rw [← hlp]
          exact qfeePair _
        · rw [← ha10, ← ha16, ← hb16, ← hvmark]
          exact qgPair _
      items_posted := List.mem_cons_self
      claim_in := hclaimIn
      claim_eq := hclaimEq
      branch := by
        refine ⟨?_, ?_, rfl, ?_, ?_, hcntChk, ?_, rfl⟩
        · have := hamtPos rfl; rwa [vz, hvamt] at this
        · have := hamtLt rfl; rwa [hvamt, vc256] at this
        · rwa [hvw0, hvn] at hw0lt
        · rwa [hvdict, hvw0] at hw0addr
        · have := hcntOwn rfl; rwa [headD_v' (by simp [laW]), vs, List.map_drop, ← vs] at this
    }⟩
  · -- `spl = true` (SPL Token TransferChecked)
    simp only [↓reduceIte] at laW lbW hab vcAcc hvprog
    refine (SemBWP.of_semWP (wp_constW 256#64)).step fun c256 _ _ _ ⟨_, hc256, _, vc256⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 7) (by omega)) hc256)).step
      fun _ _ _ _ ⟨_, _, hdecLt⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 12#64)).step fun c12 _ _ _ ⟨_, hc12, _, vc12⟩ => ?_
    refine (bwp_pack [(1, [c12]), (8, [idx adv 6]), (1, [idx adv 7])] (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact hc12
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact Nat.lt_of_lt_of_le (idx_lt badv (by omega) 6) (by omega)
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact Nat.lt_of_lt_of_le (idx_lt badv (by omega) 7) (by omega))).step
      fun ixW _ _ _ ⟨_, bix, vix⟩ => ?_
    have hixLen : ixW.1 = 10 := by
      have := congrArg Prod.fst vix
      simpa [packSpec, packPartsSpec] using this
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 ixW.1))).step fun cIxLen _ _ _ ⟨_, hcIxLen, _, vcIxLen⟩ => ?_
    refine (bwp_pack [(8, [cIxLen]), ixW, (32, progD.wires)] (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; exact hcIxLen
      · exact below_mono bix (by omega)
      · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt (headD_lt' bprC (by omega)) w hw) (by omega))).step
      fun tailW _ _ _ ⟨_, btail, vtail⟩ => ?_
    have htailLen : tailW.2.length = 7 := by
      have := congrArg (fun p => p.2.length) vtail
      have hixL2 : (vs V ixW.2).length = 2 := by
        have := congrArg (fun p => p.2.length) vix
        simpa [vs, packSpec, packPartsSpec, packWordsSpec, setSpec, setXorSpec] using this
      match h2 : vs V ixW.2, hixL2 with
      | [x0, x1], _ =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, hixLen, h2] at this
        simpa [vs, packSpec, packPartsSpec, packWordsSpec, setSpec, setXorSpec, DW.wires] using this
    refine (bwp_sameL_eq rfl (drop_lt (below_mono baW (by omega)) 102) btail (by simp [laW, htailLen])).step fun _ _ _ _ ⟨_, hsameTail⟩ => ?_
    refine (bwp_written rfl (by dsimp only; omega) (by dsimp only; omega) (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 8) (by omega)) 20).step
      fun _ _ _ _ ⟨_, hw0lt, hw0addr⟩ => ?_
    refine (bwp_written rfl (by dsimp only; omega) (by dsimp only; omega) (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 9) (by omega)) (76 + 2 * 1280)).step
      fun _ _ _ _ ⟨_, hw1lt, hw1addr⟩ => ?_
    let mintD := headD (aW.drop 35)
    let dstD := headD (aW.drop 58)
    refine (SemBWP.of_semWP (wp_constW 2#64)).step fun c2 _ _ _ ⟨_, hc2, _, vc2⟩ => ?_
    refine (chainM_bwp hs [mintD, ⟨c2, z, z, z⟩] (dwLt (by omega) (by omega) (by omega) (by omega)) (by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact headD_lt' (drop_lt (below_mono baW (by omega)) 35) (by simp [laW])
      · exact dwLt hc2 (by omega) (by omega) (by omega))).step fun entD _ _ _ ⟨_, hentD, ventD⟩ => ?_
    obtain ⟨ventD, _⟩ := ventD rfl
    refine (SemBWP.of_semWP (wp_requireLtW (by omega) hentD.a)).step fun _ _ _ _ ⟨_, _, hentPos⟩ => ?_
    refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le hentD.a (by omega)))).step fun entHi _ _ _ ⟨_, hentHi, _, ventHi⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 0x351d#64)).step fun c351d _ _ _ ⟨_, hc351d, _, vc351d⟩ => ?_
    refine (SemBWP.of_semWP (wp_eqW (by omega) hc351d)).step fun badL1 _ _ _ ⟨_, hbadL1, _, vbadL1⟩ => ?_
    refine (SemBWP.of_semWP (wp_trapWhenW hbadL1)).step fun _ _ _ _ ⟨_, _, hnotL1⟩ => ?_
    refine (sameD_bwp (headD_lt' (drop_lt (below_mono baW (by omega)) 16) (by simp [laW]))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 91) (by simp [laW]))).step fun _ _ _ _ ⟨_, hsrcOwn⟩ => ?_
    have hentPos' : 0 < (V entD.a.id).toNat := by have := hentPos rfl; rwa [vz] at this
    have hentNe0 : V entD.a.id ≠ 0#64 := fun hz0 => by rw [hz0] at hentPos'; simp at hentPos'
    refine (bwp_tokenPair hs hp rfl (start := 1) (dwLt (by omega) (by omega) (by omega) (by omega))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 35) (by simp [laW]))
      (headD_lt' (below_mono bprC (by omega)) (by omega))
      (below_mono baW (by omega)) (below_mono bbW (by omega)) (Nat.lt_of_lt_of_le hentD.a (by omega)) (by omega)
      (by simp [DW.v, vz, Dg.zero]) hentNe0 (by omega) (by omega)).step
      fun sPair _ _ _ ⟨_, hsPair, hsChk, hsMint, hs20, hs13, hs14, hsA, hsB, vsPair, qsPair⟩ => ?_
    refine (bwp_tokenPair hs hp rfl (start := 57) (dwLt (by omega) (by omega) (by omega) (by omega))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 35) (by simp [laW]))
      (headD_lt' (below_mono bprC (by omega)) (by omega))
      (below_mono baW (by omega)) (below_mono bbW (by omega)) (Nat.lt_of_lt_of_le hentD.a (by omega)) (by omega)
      (by simp [DW.v, vz, Dg.zero]) hentNe0 (by omega) (by omega)).step
      fun dPair _ _ _ ⟨_, hdPair, hdChk, hdMint, hd20, hd13, hd14, hdA, hdB, vdPair, qdPair⟩ => ?_
    refine (bwp_mintPair hs hp rfl (dwLt (by omega) (by omega) (by omega) (by omega))
      (headD_lt' (drop_lt (below_mono baW (by omega)) 35) (by simp [laW]))
      (headD_lt' (below_mono bprC (by omega)) (by omega))
      (below_mono baW (by omega)) (Nat.lt_of_lt_of_le hentD.a (by omega)) (by omega)
      (by simp [DW.v, vz, Dg.zero]) hentNe0 (by omega)).step
      fun mPair _ _ _ ⟨_, hmPair, hmChk, hmSup, hm10, vmPair, qmPair⟩ => ?_
    refine (bwp_posted hs hp rfl true
      (hkeys := fun d hd => by
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact headD_lt' (drop_lt (below_mono baW (by omega)) 91) (by simp [laW])
        · exact headD_lt' (drop_lt (below_mono baW (by omega)) 2) (by simp [laW])
        · exact headD_lt' (drop_lt (below_mono baW (by omega)) 58) (by simp [laW])
        · exact headD_lt' (drop_lt (below_mono baW (by omega)) 35) (by simp [laW]))
      (headD_lt' (below_mono bprC (by omega)) (by omega))
      ⟨Nat.lt_of_lt_of_le (idx_lt bpref (by omega) 1) (by omega),
       Nat.lt_of_lt_of_le (idx_lt bpref (by omega) 2) (by omega),
       Nat.lt_of_lt_of_le (idx_lt bpref (by omega) 3) (by omega),
       Nat.lt_of_lt_of_le (idx_lt badv (by omega) 3) (by omega)⟩
      (below_mono bix (by omega))
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact hfeePair.mono (by omega)
        · exact hsPair.mono (by omega)
        · exact hdPair.mono (by omega)
        · exact hmPair)
      (Nat.lt_of_lt_of_le (idx_lt badv (by omega) 2) (by omega))).weaken fun ret _ _ _ ⟨_, _, hclaimEq, hclaimIn⟩ => ?_
    have hvmint : mintD.v V = headDgOf ((vs V aW).drop 35) := by
      rw [headD_v' (by simp [laW])]; simp only [vs, List.map_drop]
    have hvdst : dstD.v V = headDgOf ((vs V aW).drop 58) := by
      rw [headD_v' (by simp [laW])]; simp only [vs, List.map_drop]
    have hixEq : (ixW.1, vs V ixW.2) = packSpec [(1, [12#64]), (8, [(mem (a0 + 3#64)).1]), (1, [(mem (a0 + 3#64)).2])] := by
      rw [vix]; simp [vs, vc12, hvamt, hvdec]
    have hvsTail : (vs V aW).drop 102 = (packSpec [(8, [BitVec.ofNat 64 ixW.1]), (ixW.1, vs V ixW.2), (32, (headDgAt mem 20#64).words)]).2 := by
      have h1 := hsameTail
      rw [vs, List.map_drop, ← vs] at h1
      have hv2 : vs V tailW.2 = (packSpec [(8, [V cIxLen.id]), (ixW.1, vs V ixW.2), (32, vs V progD.wires)]).2 := congrArg Prod.snd vtail
      rw [h1, hv2]
      simp [vs, vcIxLen, DW.wires, DW.v, Dg.words, ← hvprog]
    have hentEq : entD.v V = chain H [mintD.v V, ⟨2#64, 0#64, 0#64, 0#64⟩] := by
      simp only [List.map_cons, List.map_nil, DW.v, vz, vc2] at ventD
      exact ventD
    have hentAEq : V entD.a.id = (chain H [headDgOf ((vs V aW).drop 35), ⟨2#64, 0#64, 0#64, 0#64⟩]).a := by
      have := congrArg Dg.a hentEq; rwa [hvmint] at this
    have hnotL1' : (V entD.a.id) >>> 48 ≠ 0x351d#64 := by
      have h := hnotL1 rfl
      rw [vbadL1, ventHi, vc351d, maskOf_getLsbD_zero] at h
      exact of_decide_eq_false (by simpa using h)
    let sData := ((vs V aW).drop 12).take 21
    let dData := ((vs V aW).drop 68).take 21
    let mData := ((vs V aW).drop 45).take 11
    let mSupply := (mData.getD 4 0#64 >>> 32) ||| (mData.getD 5 0#64 <<< 32)
    let mDataZero := (mData.set 4 (mData.getD 4 0#64 &&& 0xffffffff#64)).set 5 (mData.getD 5 0#64 &&& 0xffffffff00000000#64)
    let items : List EvItem := [
      .posted,
      .write (payerD.v V) (some (wallet ((vs V aW).getD 99 0#64 + feeW))) (wallet ((vs V aW).getD 99 0#64)),
      .write (srcD.v V) (some (tokens ((vs V aW).getD 10 0#64) (V entD.a.id) ((vs V aW).getD 20 0#64) (dataHashSpec (progD.v V) (165, sData.set 8 0#64))))
                        (tokens ((vs V aW).getD 10 0#64) (V entD.a.id) ((vs V bW).getD 20 0#64) (dataHashSpec (progD.v V) (165, sData.set 8 0#64))),
      .write (dstD.v V) (some (tokens ((vs V aW).getD 66 0#64) (V entD.a.id) ((vs V aW).getD 76 0#64) (dataHashSpec (progD.v V) (165, dData.set 8 0#64))))
                        (tokens ((vs V aW).getD 66 0#64) (V entD.a.id) ((vs V bW).getD 76 0#64) (dataHashSpec (progD.v V) (165, dData.set 8 0#64))),
      .write (mintD.v V) (some (.mint ((vs V aW).getD 43 0#64).toNat (V entD.a.id) mSupply.toNat (wide (dataHashSpec (progD.v V) (82, mDataZero)))))
                         (.mint ((vs V aW).getD 43 0#64).toNat (V entD.a.id) mSupply.toNat (wide (dataHashSpec (progD.v V) (82, mDataZero))))
    ]
    have hkeysMap : keysW.map (DW.v V) = [payerD.v V, srcD.v V, dstD.v V, mintD.v V] := rfl
    have hblksEq : [postedTxSpec H true (keysW.map (DW.v V)) (progD.v V) (lifeD.v V) (ixW.1, vs V ixW.2),
        SolanaSquared.Book.posted] ++
        ([feePair, sPair, dPair, mPair].map (DW.v V)).flatMap (fun d => [⟨6#64, 0#64, 0#64, 0#64⟩, d]) ++ [evEnd feeW (V (idx adv 2).id)] =
        evBlocks H (postedTxSpec H true [payerD.v V, srcD.v V, dstD.v V, mintD.v V] (progD.v V) (lifeD.v V) (ixW.1, vs V ixW.2))
          (mem (a0 + 1#64)).1 feeW items := by
      have hlp : V (idx aW (payerAt + 9)).id = (vs V aW).getD 99 0#64 := hlamPayer
      have hpayD : headD (aW.drop (payerAt + 1)) = payerD := rfl
      have hprogD : headD prCells = progD := rfl
      have hmintD : headD (aW.drop 35) = mintD := rfl
      simp only [Nat.reduceAdd] at vsPair vdPair
      simp only [evBlocks, items, EvItem.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, hkeysMap, vfeePair, hpayD, vsPair, vdPair, vmPair, hprogD, hmintD,
        hlp, hvsrc, hvdst, hvmint, hvslot, sData, dData, mData, mSupply, mDataZero, List.cons_append, List.nil_append]
    rw [hblksEq] at hclaimEq hclaimIn
    refine ⟨{
      a := vs V aW, b := vs V bW, len_a := by simp [vs, laW], len_b := by simp [vs, lbW]
      mem_ab := fun j hj => by simpa [hvdense] using hab j hj
      program := progD.v V, program_eq := hvprog
      counter_prog := cntD.v V, counter_eq := hvcnt
      slot := (mem (a0 + 1#64)).1, slot_eq := rfl
      nonce := (mem (a0 + 1#64)).2, nonce_eq := rfl
      life := lifeD.v V, life_eq := hvlife
      payer := payerD.v V, payer_eq := hvpayer
      src := srcD.v V, src_eq := hvsrc
      keys := [payerD.v V, srcD.v V, dstD.v V, mintD.v V], keys_eq := by simp only [↓reduceIte, hvdst, hvmint]
      keys_nodup := hndKeys
      keys_apart := fun k hk f hf => by
        obtain ⟨kw, hkw, rfl⟩ := List.mem_map.1 (show k ∈ keysW.map (DW.v V) from hk)
        have hzeroV : (zeroD z).v V = Dg.zero := by simp [zeroD, DW.v, vz, Dg.zero]
        have hf' : f ∈ ([zeroD z, cntD, tokD, brD]).map (DW.v V) := by
          simpa only [List.map_cons, List.map_nil, hzeroV, hvcnt, vtokD, hvbr] using hf
        obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hf'
        exact hapartFixed kw hkw fw hfw
      payer_chk := by simpa [payerAt, zeroD, DW.v, vz, Dg.zero] using hpayChk
      payer_lam := (vs V aW).getD 99 0#64, payer_lam_eq := rfl
      payer_fee_lt := ⟨by rwa [hlamPayer] at hfeeLt1, by rwa [hlamPayer] at hfeeLt2⟩
      num_accounts := by have := hnumAcc rfl; rwa [idx_v (V := V) aW (i := 0) (by omega), vcAcc] at this
      ix := (ixW.1, vs V ixW.2)
      tail_eq := by simpa [hvprog] using hvsTail
      tx := postedTxSpec H true [payerD.v V, srcD.v V, dstD.v V, mintD.v V] (progD.v V) (lifeD.v V) (ixW.1, vs V ixW.2)
      tx_eq := rfl
      items := items
      items_nodup := by
        change [payerD.v V, srcD.v V, dstD.v V, mintD.v V].Nodup
        exact hndKeys
      items_in := fun x hx => by
        simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · trivial
        · have hlp : V (idx aW (payerAt + 9)).id = (vs V aW).getD 99 0#64 := hlamPayer
          rw [← hlp]
          exact qfeePair _
        · rw [hvsrc]
          exact qsPair _
        · rw [hvdst]
          exact qdPair _
        · exact qmPair _
      items_posted := List.mem_cons_self
      claim_in := hclaimIn
      claim_eq := hclaimEq
      branch := by
        refine ⟨?_, hixEq, ?_, ?_, ?_, ?_, by rwa [← hentAEq], by rwa [← hentAEq], ?_,
          hsChk, by rwa [← hvmint], hs20, hs13, hs14, hsA, hsB,
          hdChk, by rwa [← hvmint], hd20, hd13, hd14, hdA, hdB,
          hmChk, hmSup, hm10, ?_⟩
        · have := hdecLt rfl; rwa [hvdec, vc256] at this
        · rwa [hvw0, hvn] at hw0lt
        · rwa [hvdict, hvw0] at hw0addr
        · rwa [hvw1, hvn] at hw1lt
        · rwa [hvdict, hvw1] at hw1addr
        · have := hsrcOwn rfl; rwa [headD_v' (by simp [laW]), vs, List.map_drop, ← vs] at this
        · simp only [items, hentAEq, hvdst, hvmint, sData, dData, mData, mSupply, mDataZero]
    }⟩

/-! ## Region 25: `runOne` -/

set_option maxHeartbeats 800000 in
private theorem runOne_tail_bwp (hs : IsComp H Q sponge) {V : Nat → Word} {n : Nat} {es : ESt}
    {a0 a1 : Word} {cs : List Word}
    {baseW nextW cuW z one dictW lenW : Wire} {splW : W .mask} {hdr : Words} {progD : DW}
    (hn : 9 ≤ n)
    (hbaseW : baseW.id < n) (hnextW : nextW.id < n) (hcuW : cuW.id < n)
    (hz : z.id < n) (hone : one.id < n) (hsplW : splW.id < n)
    (hdictW : dictW.id < n) (hlenW : lenW.id < n)
    (bhdr : Below hdr n) (lhdr : hdr.length = 62) (hprogD : progD.Lt n)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hvc : ∀ j < 6, V (2 + j) = cs.getD j 0#64)
    (vbase : V baseW.id = (mem a0).1) (_vnext : V nextW.id = (mem a0).2)
    (vz : V z.id = 0#64) (vone : V one.id = 1#64)
    (hcuLe : (V cuW.id).toNat ≤ 200000)
    (hverEq : (vs V hdr).getD 1 0#64 = if (V splW.id).getLsbD 0 then 0#64 else 3#64)
    (hbaseEven : (V baseW.id &&& 1#64) = 0#64)
    (hbaseLt : (V baseW.id).toNat < 2 ^ 31)
    (vhdr : vs V hdr = heapWords mem (V baseW.id) 31)
    (htabEq : V baseW.id + (vs V hdr).getD 25 0#64 = if (V splW.id).getLsbD 0 then cs.getD 4 0#64 else cs.getD 5 0#64)
    (hnPos : 0 < ((vs V hdr).getD 18 0#64).toNat)
    (vdict : V dictW.id = V baseW.id + (vs V hdr).getD 19 0#64)
    (vlen : V lenW.id = BitVec.ofNat 64 (if (V splW.id).getLsbD 0 then 8 * (103 + 4 * 1280) + 42 else 8 * (31 + 2 * 1280) + 33))
    (hstkPos : 0 < ((vs V hdr).getD 39 0#64).toNat)
    (hstkLe : ((vs V hdr).getD 39 0#64).toNat ≤ 262144)
    (hstkAlign : ((vs V hdr).getD 39 0#64 &&& 4095#64) = 0#64)
    (hcfgW : ((vs V hdr).drop 37).take 6 =
      [if (V splW.id).getLsbD 0 then 0x100000000#64 else 0#64,
       if (V splW.id).getLsbD 0 then 1#64 else 0#64, (vs V hdr).getD 39 0#64, 32768#64, V lenW.id, 1#64])
    (hbudEq : (vs V hdr).getD 24 0#64 = 200000#64)
    (htapeEq : (vs V hdr).getD 45 0#64 = 1#64)
    (hsaltZero : (vs V hdr).drop 58 = [0#64, 0#64, 0#64, 0#64])
    (hregsEq : ((vs V hdr).drop 8).take 10 = [0x400000000#64] ++ List.replicate 8 0#64 ++ [0x200001000#64])
    (hImgShape : (heapWords mem (if (V splW.id).getLsbD 0 then 22#64 else 13#64) 7).take 4 =
      [(vs V hdr).getD 1 0#64, (vs V hdr).getD 3 0#64, (vs V hdr).getD 2 0#64, (vs V hdr).getD 6 0#64])
    (hImgRoots : ((heapWords mem (if (V splW.id).getLsbD 0 then 22#64 else 13#64) 7).drop 4).take 8 =
      heapWords mem (V baseW.id + (vs V hdr).getD 4 0#64) 4)
    (hImgStk : (heapWords mem (if (V splW.id).getLsbD 0 then 22#64 else 13#64) 7).getD 12 0#64 = (vs V hdr).getD 39 0#64)
    (hImgText : (heapWords mem (if (V splW.id).getLsbD 0 then 22#64 else 13#64) 7).getD 13 0#64 = (vs V hdr).getD 36 0#64)
    (hTagsEq : ((vs V hdr).drop 52).take 2 =
      [leavesSpec ((vs V hdr).getD 3 0#64) 3 <<< 1,
       leavesSpec ((vs V hdr).getD 6 0#64) 6 + (leavesSpec ((vs V hdr).getD 6 0#64) 6 <<< 1)])
    (vprogD : progD.v V = programRootSpec H (leavesSpec ((vs V hdr).getD 3 0#64) 3 <<< 1)
      ((vs V hdr).getD 1 0#64) ((vs V hdr).getD 3 0#64) ((vs V hdr).getD 2 0#64) ((vs V hdr).getD 6 0#64)
      ((vs V hdr).getD 36 0#64) ((vs V hdr).getD 37 0#64)
      (leavesSpec ((vs V hdr).getD 6 0#64) 6 + (leavesSpec ((vs V hdr).getD 6 0#64) 6 <<< 1))
      (if (V splW.id).getLsbD 0 then 1#64 else 0#64)
      (headDgOf (heapWords mem (V baseW.id + (vs V hdr).getD 4 0#64) 4))
      (headDgOf ((heapWords mem (V baseW.id + (vs V hdr).getD 4 0#64) 4).drop 4))) :
    SemBWP mem sponge (outerContract H Q mem sponge SparseOk) V ⟨8⟩ true n es (do
      let sp ← callW z (← constW (BitVec.ofNat 64 SbpfSparse.rOpen))
        (← constW (BitVec.ofNat 64 SbpfChiplets.rDecode)) [baseW]
      let spD ← readD (← baseW +w sp)
      let rows ← callW (← constW 26#64) z (idx hdr 18)
        ([dictW, ← addKW ⟨0⟩ 5#64, idx hdr 1] ++ (zeroD z).wires)
      let exD ← executionRoot progD (← readD rows) (idx hdr 39) lenW cuW (idx hdr 18) z
      sameD spD exD
      let shape ← muxW splW (← constW 28#64) (← constW 27#64)
      let claim ← callW shape ⟨0⟩ dictW [idx hdr 18]
      let after ← hashD (dwAt 2) (← readD claim)
      let left ← (⟨1⟩ : Wire) -w one
      sem_if (← neZeroW left) then
        callNextW (← constW 25#64) nextW left (after.wires ++ [⟨6⟩, ⟨7⟩])
      else do
        requireEqW nextW z
        return (← allocD after).fromHashPtr)
      (fun ret _ _ => RunsOk H Q mem sponge SparseOk a1 (dgAt cs 0) (cs.getD 4 0#64) (cs.getD 5 0#64) (V ret.id)) := by
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 SbpfSparse.rOpen))).step fun cOpen _ _ _ ⟨_, hcOpen, _, vcOpen⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 SbpfChiplets.rDecode))).step fun cDec _ _ _ ⟨_, hcDec, _, vcDec⟩ => ?_
  refine (bwp_callW (by omega) (by omega) hcDec (fun w hw => by rcases List.mem_singleton.1 hw with rfl; omega)).step
    fun spRet _ _ _ ⟨_, hspRet, hspCall, _⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) hspRet)).step fun spPtr _ _ _ ⟨_, hspPtr, _, vspPtr⟩ => ?_
  refine (readD_bwp hspPtr).step fun spD _ _ _ ⟨_, hspD, vspD⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 26#64)).step fun c26 _ _ _ ⟨_, hc26, _, vc26⟩ => ?_
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step fun p5W _ _ _ ⟨_, hp5W, _, vp5W⟩ => ?_
  refine (bwp_callW (by omega) (by omega) (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 18) (by omega)) (by
    intro w hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, zeroD, DW.wires] at hw
    rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> first | omega | exact Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 1) (by omega))).step
    fun rowsRet _ _ _ ⟨_, hrowsRet, hrowsCall, _⟩ => ?_
  refine (readD_bwp hrowsRet).step fun rowsD _ _ _ ⟨_, hrowsD, vrowsD⟩ => ?_
  refine (bwp_executionRoot hs rfl (hprogD.mono (by omega)) hrowsD (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 39) (by omega))
    (by omega) (by omega) (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 18) (by omega)) (by omega) vz).step
    fun exD _ _ _ ⟨_, hexD, vexD⟩ => ?_
  refine (sameD_bwp (hspD.mono (by omega)) hexD).step fun _ _ _ _ ⟨_, hrootSame⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 28#64)).step fun c28 _ _ _ ⟨_, hc28, _, vc28⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 27#64)).step fun c27 _ _ _ ⟨_, hc27, _, vc27⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hc27)).step fun shW _ _ _ ⟨_, hshW, _, vshW⟩ => ?_
  refine (bwp_callW hshW (by dsimp only; omega) (by omega) (fun w hw => by
    rcases List.mem_singleton.1 hw with rfl; exact Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 18) (by omega))).step
    fun clRet _ _ _ ⟨_, hclRet, hclCall, _⟩ => ?_
  refine (readD_bwp hclRet).step fun clD _ _ _ ⟨_, hclD, vclD⟩ => ?_
  refine (hashD_bwp hs (dwAt_lt (by omega)) hclD).step fun aftD _ _ _ ⟨_, haftD, vaftD⟩ => ?_
  obtain ⟨vaftD, qaftD⟩ := vaftD rfl
  refine (SemBWP.of_semWP (wp_subW (by dsimp only; omega) (by omega))).step fun leftW _ _ _ ⟨_, hleftW, _, vleftW⟩ => ?_
  refine (SemBWP.of_semWP (wp_neZeroW hleftW)).step fun hasLeft _ _ _ ⟨_, hhasLeft, _, vhasLeft⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 25#64)).step fun c25 nC25 _ _ ⟨_, hc25, _, vc25⟩ => ?_
  refine (bwp_ifW (by omega)
    (Q1 := fun tv n2 _ => nC25 < n2 ∧ tv.id < n2 ∧
      ((V hasLeft.id).getLsbD 0 = true →
        RunsOk H Q mem sponge SparseOk (V leftW.id) (aftD.v V) (cs.getD 4 0#64) (cs.getD 5 0#64) (V tv.id)))
    (Q2 := fun fv n4 _ => nC25 < n4 ∧ fv.id < n4 ∧
      ((V hasLeft.id).getLsbD 0 = false → recAt mem (V fv.id) = aftD.v V))
    (fun g1 n1 es1 hn1 hg1 => by
      refine (bwp_callNextW (by omega) (by omega) (by omega) (by
        intro w hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, DW.wires] at hw
        rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> first | ((try dsimp only); omega) | exact Nat.lt_of_lt_of_le haftD.a (by omega) | exact Nat.lt_of_lt_of_le haftD.b (by omega) | exact Nat.lt_of_lt_of_le haftD.c (by omega) | exact Nat.lt_of_lt_of_le haftD.d (by omega))).weaken
        fun ret _ _ _ ⟨_, hret, hcall, _⟩ => ⟨by omega, hret, fun hl => by
          have hc := (hcall (by rw [hl]; rfl) rfl).2.2.2.2.2.1 (by rw [vc25]) (by simp [DW.wires])
          simpa only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            DW.wires, dgAt, DW.v, List.getD_cons_zero, List.getD_cons_succ, hvc 4 (by decide), hvc 5 (by decide)] using hc⟩)
    (fun _ _ _ hq1 g2 n3 es3 hn3 hg2 => by
      have ⟨hn2, _⟩ := hq1
      refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step fun _ n3' _ hle3 ⟨_, _, _⟩ => ?_
      refine (allocD_bwp (haftD.mono (by omega))).step fun ptr n4 _ hle4 ⟨_, hptr, vptr⟩ => ?_
      exact .pure fun _ _ _ => ⟨by omega, by dsimp only [W.fromHashPtr]; omega, fun hl => vptr (by rw [hl]; rfl)⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1⟩)).weaken ?_
  intro ret _ _ _ ⟨tv, fv, _, _, _, _, _, _, _, _, hq1, hq2, vret⟩
  intro hremPos
  have hacc : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  let splB : Bool := (V splW.id).getLsbD 0
  have hspCall' : SparseOk mem sponge (V baseW.id) (V spRet.id) := by
    have := (hspCall rfl rfl).1 (by rw [vz]) (by rw [vcOpen]; rfl) (by rw [vcDec]; rfl) rfl
    simpa only [List.map_cons, List.map_nil, List.getD_cons_zero] using this
  have hrowsCall' : TouchesOk H mem 0#64 ((vs V hdr).getD 18 0#64) (V dictW.id) (a0 + 5#64)
      ((vs V hdr).getD 1 0#64) Dg.zero (V rowsRet.id) := by
    have := (hrowsCall rfl rfl).2.1 (by rw [vc26]) (by simp [zeroD, DW.wires])
    simp only [List.map_append, List.map_cons, List.map_nil, zeroD, DW.wires, dgAt, vz, vp5W, h0,
      idx_v (V := V) hdr (i := 18) (by omega), idx_v (V := V) hdr (i := 1) (by omega)] at this
    exact this
  have hclCallNE : Nonempty (ProjectOk H Q mem splB a0 (V dictW.id) ((vs V hdr).getD 18 0#64) (V clRet.id)) := by
    have hc := hclCall rfl rfl
    have hsh : V shW.id = if splB then 28#64 else 27#64 := by rw [vshW, vc28, vc27]
    cases hsb : splB
    · have h27 := hc.2.2.1 (by rw [hsh, hsb]; rfl) rfl
      simpa only [List.map_cons, List.map_nil, List.getD_cons_zero, h0, idx_v (V := V) hdr (i := 18) (by omega)] using h27
    · have h28 := hc.2.2.2.1 (by rw [hsh, hsb]; rfl) rfl
      simpa only [List.map_cons, List.map_nil, List.getD_cons_zero, h0, idx_v (V := V) hdr (i := 18) (by omega)] using h28
  obtain ⟨hclCall'⟩ := hclCallNE
  let run : JoinedRun H Q mem sponge SparseOk (cs.getD 4 0#64) (cs.getD 5 0#64) := {
    p := a0, base := V baseW.id, cu := V cuW.id, cu_le := hcuLe
    spl := splB, ver := (vs V hdr).getD 1 0#64, ver_hdr := rfl, ver_eq := hverEq
    base_even := hbaseEven, base_lt := hbaseLt
    hdr := vs V hdr, hdr_eq := vhdr, tab_eq := htabEq
    n := (vs V hdr).getD 18 0#64, n_eq := rfl, n_pos := hnPos
    dict := V dictW.id, dict_eq := vdict
    len := V lenW.id, len_eq := vlen
    stk := (vs V hdr).getD 39 0#64, stk_pos := hstkPos, stk_le := hstkLe, stk_aligned := hstkAlign
    cfg_words := hcfgW, budget_eq := hbudEq, tape_cells_eq := htapeEq, salt_zero := hsaltZero, regs_eq := hregsEq
    image := heapWords mem (if splB then 22#64 else 13#64) 7, image_eq := rfl, image_shape := hImgShape
    roots := heapWords mem (V baseW.id + (vs V hdr).getD 4 0#64) 4, roots_eq := rfl, image_roots := hImgRoots
    image_stk := hImgStk
    image_text := hImgText
    codeTag := leavesSpec ((vs V hdr).getD 3 0#64) 3 <<< 1
    roTag := leavesSpec ((vs V hdr).getD 6 0#64) 6 + (leavesSpec ((vs V hdr).getD 6 0#64) 6 <<< 1)
    codeTag_eq := rfl, roTag_eq := rfl, tags_eq := hTagsEq
    progD := progD.v V, progD_eq := vprogD
    sparseRet := V spRet.id, sparseRan := hspCall'
    rowsRet := V rowsRet.id, touches := hrowsCall'
    root_eq := by
      have := hrootSame rfl
      rw [vspD rfl, vspPtr, vexD, vrowsD rfl, idx_v (V := V) hdr (i := 39) (by omega),
        idx_v (V := V) hdr (i := 18) (by omega)] at this
      exact this
    claimRet := V clRet.id, proj := hclCall'
    claim := recAt mem (V clRet.id), claim_eq := rfl
  }
  have haftEq : aftD.v V = H (dgAt cs 0) run.claim := by rw [vaftD, hacc, vclD rfl]
  have hqaft : Q (dgAt cs 0) run.claim := by rwa [hacc, vclD rfl] at qaftD
  have hleftNat : (V leftW.id).toNat = a1.toNat - 1 := by
    rw [vleftW, h1, vone, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := a1.isLt; omega
  have hhasVal : (V hasLeft.id).getLsbD 0 = decide (V leftW.id ≠ 0#64) := by rw [vhasLeft, maskOf_getLsbD_zero]
  by_cases h1eq : a1.toNat = 1
  · have hzl : V leftW.id = 0#64 := BitVec.eq_of_toNat_eq (by rw [hleftNat, h1eq]; rfl)
    have hf : (V hasLeft.id).getLsbD 0 = false := by rw [hhasVal, hzl]; decide
    simp only [vret, hf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨[run], by simp [h1eq], ⟨hqaft, trivial⟩, ?_⟩
    rw [hq2.2.2 hf, haftEq]; rfl
  · have hnz : V leftW.id ≠ 0#64 := fun hz0 => h1eq (by rw [hz0] at hleftNat; simp at hleftNat; omega)
    have ht : (V hasLeft.id).getLsbD 0 = true := by rw [hhasVal, decide_eq_true hnz]
    simp only [vret, ht, ↓reduceIte]
    have hrec := hq1.2.2 ht
    rw [haftEq] at hrec
    obtain ⟨rest, hlenR, hchR, heqR⟩ := hrec (by omega)
    exact ⟨run :: rest, by simp [hlenR]; omega, ⟨hqaft, hchR⟩, heqR⟩

set_option maxHeartbeats 800000 in
theorem runOne_bwp (hs : IsComp H Q sponge) {V : Nat → Word} {es : ESt}
    {a0 a1 : Word} {cs : List Word} (_hcs : cs.length = 6)
    (h0 : V 0 = a0) (h1 : V 1 = a1) (hvc : ∀ j < 6, V (2 + j) = cs.getD j 0#64) :
    SemBWP mem sponge (outerContract H Q mem sponge SparseOk) V ⟨8⟩ true 9 es runOne
      (fun ret _ _ => RunsOk H Q mem sponge SparseOk a1 (dgAt cs 0) (cs.getD 4 0#64) (cs.getD 5 0#64) (V ret.id)) := by
  unfold runOne arg0W arg1W carryInW k atCell
  simp only [sem_pure_bind]
  let pW : Wire := ⟨0⟩; let remW : Wire := ⟨1⟩; let tv0W : Wire := ⟨6⟩; let tv3W : Wire := ⟨7⟩
  have hpW : pW.id < 9 := by decide
  have vpW : V pW.id = V 0 := rfl
  have vtv0 : V tv0W.id = V 6 := rfl
  have vtv3 : V tv3W.id = V 7 := rfl
  refine (bwp_consReadW (p := pW.toConsPtr) hpW).step fun ⟨baseW, nextW⟩ _ _ _ ⟨_, hbaseW, hnextW, hread0, _⟩ => ?_
  dsimp only at hbaseW hnextW hread0 ⊢
  obtain ⟨vbase, vnext⟩ := hread0 rfl
  refine (SemBWP.of_semWP (wp_addKW (Nat.lt_of_lt_of_le hpW (by omega)))).step fun p2W _ _ _ ⟨_, hp2W, _, vp2W⟩ => ?_
  refine (bwp_consReadW (p := p2W.toConsPtr) hp2W).step fun ⟨cuW, _⟩ _ _ _ ⟨_, hcuW, _, hread2, _⟩ => ?_
  dsimp only at hcuW hread2 ⊢
  obtain ⟨vcu, _⟩ := hread2 rfl
  refine (SemBWP.of_semWP (wp_constW 200001#64)).step fun cCuMax _ _ _ ⟨_, hcCuMax, _, vcCuMax⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hcCuMax)).step fun _ _ _ _ ⟨_, _, hreqCuMax⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z _ _ _ ⟨_, hz, _, vz⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 1#64)).step fun one _ _ _ ⟨_, hone, _, vone⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW (by omega) hone)).step fun bEven _ _ _ ⟨_, hbEven, _, vbEven⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW hbEven (by omega))).step fun _ _ _ _ ⟨_, _, hreqEven⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 31)))).step fun c31 _ _ _ ⟨_, hc31, _, vc31⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hc31)).step fun _ _ _ _ ⟨_, _, hreqB31⟩ => ?_
  refine (bwp_cellsM_val rfl 31 (by omega)).step fun hdr _ _ _ ⟨_, bhdr, lhdr, vhdr⟩ => ?_
  refine (SemBWP.of_semWP (wp_isZeroW (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 1) (by omega)))).step
    fun splW _ _ _ ⟨_, hsplW, _, vsplW⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 3#64)).step fun c3 _ _ _ ⟨_, hc3, _, vc3⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hc3)).step fun expVer _ _ _ ⟨_, hexpVer, _, vexpVer⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 1) (by omega)) hexpVer)).step
    fun _ _ _ _ ⟨_, _, hreqVer⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by dsimp only; omega) (by dsimp only; omega))).step fun wantTab _ _ _ ⟨_, hwantTab, _, vwantTab⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 25) (by omega)))).step
    fun gotTab _ _ _ ⟨_, hgotTab, _, vgotTab⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW hgotTab (by omega))).step fun _ _ _ _ ⟨_, _, hreqTab⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 18) (by omega)))).step
    fun _ _ _ _ ⟨_, _, hreqNPos⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 19) (by omega)))).step
    fun dictW _ _ _ ⟨_, hdictW, _, vdictW⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (8 * (103 + 4 * 1280) + 42)))).step fun cLenS _ _ _ ⟨_, hcLenS, _, vcLenS⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (8 * (31 + 2 * 1280) + 33)))).step fun cLenC _ _ _ ⟨_, hcLenC, _, vcLenC⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hcLenC)).step fun lenW _ _ _ ⟨_, hlenW, _, vlenW⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x100000000#64)).step fun cRoBase _ _ _ ⟨_, hcRoBase, _, vcRoBase⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) hcRoBase (by omega))).step fun roVW _ _ _ ⟨_, hroVW, _, vroVW⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step fun gapsW _ _ _ ⟨_, hgapsW, _, vgapsW⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 39) (by omega)))).step
    fun _ _ _ _ ⟨_, _, hreqStkPos⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 262145#64)).step fun cStkMax _ _ _ ⟨_, hcStkMax, _, vcStkMax⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 39) (by omega)) hcStkMax)).step
    fun _ _ _ _ ⟨_, _, hreqStkMax⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 4095#64)).step fun c4095 _ _ _ ⟨_, hc4095, _, vc4095⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 39) (by omega)) hc4095)).step
    fun stkMod _ _ _ ⟨_, hstkMod, _, vstkMod⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW hstkMod (by omega))).step fun _ _ _ _ ⟨_, _, hreqStkAlign⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 32768#64)).step fun cHp _ _ _ ⟨_, hcHp, _, vcHp⟩ => ?_
  refine (bwp_sameL_eq rfl (take_lt (drop_lt (below_mono bhdr (by omega)) 37) 6) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | exact Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 39) (by omega)) (by simp [lhdr])).step fun _ _ _ _ ⟨_, hcfgEq⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 200000#64)).step fun cBud _ _ _ ⟨_, hcBud, _, vcBud⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 24) (by omega)) hcBud)).step
    fun _ _ _ _ ⟨_, _, hreqBud⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 45) (by omega)) (by omega))).step
    fun _ _ _ _ ⟨_, _, hreqTape⟩ => ?_
  refine (bwp_sameL_eq rfl (drop_lt (below_mono bhdr (by omega)) 58) (by
    intro w hw; simp only [zeroD, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega) (by simp [lhdr, zeroD, DW.wires])).step fun _ _ _ _ ⟨_, hsaltEq⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x400000000#64)).step fun cR1 _ _ _ ⟨_, hcR1, _, vcR1⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x200001000#64)).step fun cR10 _ _ _ ⟨_, hcR10, _, vcR10⟩ => ?_
  refine (bwp_sameL_eq rfl (take_lt (drop_lt (below_mono bhdr (by omega)) 8) 10) (by
    intro w hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (rfl | ⟨_, rfl⟩) | rfl <;> omega) (by simp [lhdr])).step fun _ _ _ _ ⟨_, hregsEq⟩ => ?_
  refine (bwp_programRoot hs rfl (by omega) (below_mono bhdr (by omega)) (by omega) (by omega)
      (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 39) (by omega))
      (Nat.lt_of_lt_of_le (idx_lt bhdr (by omega) 36) (by omega)) (by omega) (by omega)).step
    fun progD _ _ _ ⟨_, hprogD, hImgShape, hImgRoots, hImgStk, hImgText, hTagsEq, vprogD⟩ => ?_
  have hvtv0 : V tv0W.id = cs.getD 4 0#64 := by rw [vtv0, hvc 4 (by decide)]
  have hvtv3 : V tv3W.id = cs.getD 5 0#64 := by rw [vtv3, hvc 5 (by decide)]
  exact runOne_tail_bwp hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (below_mono bhdr (by omega)) lhdr hprogD h0 h1 hvc
    (by rwa [W.toConsPtr, vpW, h0] at vbase) (by rwa [W.toConsPtr, vpW, h0] at vnext) vz vone
    (by have := hreqCuMax rfl; rw [vcCuMax] at this
        have : (200001#64 : Word).toNat = 200001 := by decide
        omega)
    (by have := hreqVer rfl; rw [idx_v (V := V) hdr (i := 1) (by omega), vexpVer, vz, vc3] at this; exact this)
    (by have := hreqEven rfl; rwa [vbEven, vone, vz] at this)
    (by have := hreqB31 rfl; rwa [vc31] at this)
    vhdr
    (by have := hreqTab rfl; rw [vgotTab, idx_v (V := V) hdr (i := 25) (by omega), vwantTab, hvtv0, hvtv3] at this; exact this)
    (by have := hreqNPos rfl; rwa [vz, idx_v (V := V) hdr (i := 18) (by omega)] at this)
    (by rw [vdictW, idx_v (V := V) hdr (i := 19) (by omega)])
    (by rw [vlenW, vcLenS, vcLenC]; cases (V splW.id).getLsbD 0 <;> rfl)
    (by have := hreqStkPos rfl; rwa [vz, idx_v (V := V) hdr (i := 39) (by omega)] at this)
    (by have := hreqStkMax rfl; rw [idx_v (V := V) hdr (i := 39) (by omega), vcStkMax] at this
        have : (262145#64 : Word).toNat = 262145 := by decide
        omega)
    (by have := hreqStkAlign rfl; rwa [vstkMod, idx_v (V := V) hdr (i := 39) (by omega), vc4095, vz] at this)
    (by have := hcfgEq
        simp only [vs, List.map_take, List.map_drop, List.map_cons, List.map_nil, vroVW, vcRoBase, vgapsW,
          idx_v (V := V) hdr (i := 39) (by omega), vz, vcHp, vone] at this
        exact this)
    (by have := hreqBud rfl; rwa [idx_v (V := V) hdr (i := 24) (by omega), vcBud] at this)
    (by have := hreqTape rfl; rwa [idx_v (V := V) hdr (i := 45) (by omega), vone] at this)
    (by have := hsaltEq; simp only [vs, List.map_drop, zeroD, DW.wires, List.map_cons, List.map_nil, vz] at this; exact this)
    (by have := hregsEq
        simp only [vs, List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
          vcR1, vz, vcR10] at this
        exact this)
    hImgShape hImgRoots
    (by rw [idx_v (V := V) hdr (i := 39) (by omega)] at hImgStk; exact hImgStk)
    (by rw [idx_v (V := V) hdr (i := 36) (by omega)] at hImgText; exact hImgText)
    hTagsEq (by rw [vprogD, vgapsW, vone, vz])

/-! ## Region 24: `entry` -/

theorem entry_bwp (_hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) {V : Nat → Word} {es : ESt}
    {_a0 _a1 : Word} {cs : List Word} (_hcs : cs.length = 8)
    (hvc : ∀ j < 8, V (2 + j) = cs.getD j 0#64) :
    SemBWP mem sponge (outerContract H Q mem sponge SparseOk) V ⟨10⟩ true 11 es entry
      (fun ret _ _ => Nonempty (EntryOk H Q mem sponge SparseOk
        (fun _ => dgAt cs 0) (fun _ => dgAt cs 4) (fun _ => recAt mem (V ret.id)) (V ret.id))) := by
  unfold entry programName k
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z _ _ _ ⟨_, hz, _, vz⟩ => ?_
  refine (bwp_consReadW (p := z.toConsPtr) hz).step fun ⟨countW, firstW⟩ _ _ _ ⟨_, hcntW, hfstW, hrd0, _⟩ => ?_
  dsimp only at hcntW hfstW hrd0 ⊢
  obtain ⟨vcnt, vfst⟩ := hrd0 rfl
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hcntW)).step fun _ _ _ _ ⟨_, _, hcntPos⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 65#64)).step fun c65 _ _ _ ⟨_, hc65, _, vc65⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hc65)).step fun _ _ _ _ ⟨_, _, hcntLt⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 1#64)).step fun opW _ _ _ ⟨_, hopW, _, vopW⟩ => ?_
  refine (hereM_exact_bwp hp hopW (dwAt_lt (by omega)) (by omega) vz).step
    fun hereW _ _ _ ⟨_, _, hRunsHere, hIdGLt, hChGLt, hInstExact, hSpHere⟩ => ?_
  refine (bwp_cellsM_val rfl 7 (by omega)).step fun opCells _ _ _ ⟨_, bopC, lopC, vopC⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 11#64)).step fun c11 _ _ _ ⟨_, hc11, _, vc11⟩ => ?_
  refine (bwp_cellsM_val rfl 9 hc11).step fun cntImg _ _ _ ⟨_, bcntI, lcntI, vcntI⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 20#64)).step fun c20 _ _ _ ⟨_, hc20, _, vc20⟩ => ?_
  refine (bwp_cellsM_val rfl 9 hc20).step fun splImg _ _ _ ⟨_, bsplI, lsplI, vsplI⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 29#64)).step fun c29p _ _ _ ⟨_, hc29p, _, vc29p⟩ => ?_
  refine (bwp_consReadW (p := c29p.toConsPtr) hc29p).step fun ⟨profW, featW⟩ _ _ _ ⟨_, hprofW, hfeatW, hrd29, _⟩ => ?_
  dsimp only at hprofW hfeatW hrd29 ⊢
  obtain ⟨vprof, vfeat⟩ := hrd29 rfl
  refine (SemBWP.of_semWP (wp_constW 4#64)).step fun c4 _ _ _ ⟨_, hc4, _, vc4⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hc4)).step fun _ _ _ _ ⟨_, _, hprofLt⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, hfeatZero⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 30#64)).step fun c30 _ _ _ ⟨_, hc30, _, vc30⟩ => ?_
  refine (bwp_consReadW (p := c30.toConsPtr) hc30).step fun ⟨tv0W, tv3W⟩ _ _ _ ⟨_, htv0W, htv3W, hrd30, _⟩ => ?_
  dsimp only at htv0W htv3W hrd30 ⊢
  obtain ⟨vtv0, vtv3⟩ := hrd30 rfl
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 31 - 256)))).step fun cLim1 _ _ _ ⟨_, hcLim1, _, vcLim1⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hcLim1)).step fun _ _ _ _ ⟨_, _, htv0Lt⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (2 ^ 31 - 256)))).step fun cLim2 _ _ _ ⟨_, hcLim2, _, vcLim2⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hcLim2)).step fun _ _ _ _ ⟨_, _, htv3Lt⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 29#64)).step fun c29 _ _ _ ⟨_, hc29, _, vc29⟩ => ?_
  refine (bwp_callW hc29 (by omega) (by omega) (fun w hw => by rcases List.mem_singleton.1 hw with rfl; omega)).step
    fun _ _ _ _ ⟨_, _, hOpTabCall, _⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 3#64)).step fun c3 _ _ _ ⟨_, hc3, _, vc3⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bcntI (by omega) 4) (by omega)) hc3)).step
    fun _ _ _ _ ⟨_, _, hCntV3⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (idx_lt bsplI (by omega) 4) (by omega)) (by omega))).step
    fun _ _ _ _ ⟨_, _, hSplV0⟩ => ?_
  refine bwp_tokenId.step fun tokD _ _ _ ⟨_, htokD, vtokD⟩ => ?_
  refine (sameD_bwp (headD_lt' (below_mono bsplI (by omega)) (by omega)) htokD).step fun _ _ _ _ ⟨_, hSplId⟩ => ?_
  refine (apartM_bwp (headD_lt' (below_mono bcntI (by omega)) (by omega)) (htokD.mono (by omega))).step fun _ _ _ _ ⟨_, hAp1⟩ => ?_
  refine (apartM_bwp (headD_lt' (below_mono bcntI (by omega)) (by omega)) (dwLt (by omega) (by omega) (by omega) (by omega))).step
    fun _ _ _ _ ⟨_, hAp2⟩ => ?_
  refine (bwp_literal "SolanaSquared bridge program v1.").step fun brLit _ _ _ ⟨_, bbrLit, _, vbrLit⟩ => ?_
  have hbrLen : 4 ≤ brLit.2.length := by
    have := congrArg List.length vbrLit
    rw [vs, List.length_map] at this
    rw [this]; decide
  refine (apartM_bwp (headD_lt' (below_mono bcntI (by omega)) (by omega)) (headD_lt' bbrLit hbrLen)).step
    fun _ _ _ _ ⟨_, hAp3⟩ => ?_
  refine (bwp_framed_logged hp "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (cntImg.drop (4 * i)).take 4)) ++ [(8, [idx cntImg 16]), (8, [idx cntImg 17])]) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq; exact take_lt (drop_lt (below_mono bcntI (by omega)) _) 4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · intro w hw; rcases List.mem_singleton.1 hw with rfl
          exact Nat.lt_of_lt_of_le (idx_lt bcntI (by omega) 16) (by omega)
        · intro w hw; rcases List.mem_singleton.1 hw with rfl
          exact Nat.lt_of_lt_of_le (idx_lt bcntI (by omega) 17) (by omega))).step
    fun pCnt _ _ _ ⟨_, bpCnt, _, vpCnt, hSpCnt⟩ => ?_
  refine (bwp_framed_logged hp "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (splImg.drop (4 * i)).take 4)) ++ [(8, [idx splImg 16]), (8, [idx splImg 17])]) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq; exact take_lt (drop_lt (below_mono bsplI (by omega)) _) 4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · intro w hw; rcases List.mem_singleton.1 hw with rfl
          exact Nat.lt_of_lt_of_le (idx_lt bsplI (by omega) 16) (by omega)
        · intro w hw; rcases List.mem_singleton.1 hw with rfl
          exact Nat.lt_of_lt_of_le (idx_lt bsplI (by omega) 17) (by omega))).step
    fun pSpl _ _ _ ⟨_, bpSpl, _, vpSpl, hSpSpl⟩ => ?_
  refine (bwp_pack [(50, pCnt), (50, pSpl)] (by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact below_mono bpCnt (by omega)
    · exact bpSpl)).step fun progs _ _ _ ⟨_, bprogs, vprogs⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0xa0f#64)).step fun r0 _ _ _ ⟨_, hr0, _, vr0⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3ff0000000000000#64)).step fun r1 _ _ _ ⟨_, hr1, _, vr1⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 50#64)).step fun r2 _ _ _ ⟨_, hr2, _, vr2⟩ => ?_
  refine (bwp_framed_logged hp "solana-squared.chain/v1"
    [(50, opCells.take 7), (0, []), (0, []), progs, (32, tokD.wires), (1, [profW]), (17, [r0, r1, r2])] (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact take_lt (below_mono bopC (by omega)) 7
      · exact fun _ h => absurd h List.not_mem_nil
      · exact fun _ h => absurd h List.not_mem_nil
      · exact below_mono bprogs (by omega)
      · exact fun w hw => Nat.lt_of_lt_of_le (wires_lt (htokD.mono (by omega)) w hw) (by omega)
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; omega
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> omega)).step fun chName _ _ _ ⟨_, bchName, lchName, vchName, hSpCh⟩ => ?_
  refine (bwp_sameL_eq rfl bchName (drop_lt (below_mono bopC (by omega)) 7) (by simp [lchName, lopC])).step fun _ _ _ _ ⟨_, hchSame⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 25#64)).step fun c25 _ _ _ ⟨_, hc25, _, vc25⟩ => ?_
  refine (bwp_callW hc25 (by omega) (by omega) (by
    intro w hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, dwAt, DW.wires] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> (try dsimp only) <;> omega)).step fun postW _ _ _ ⟨_, hpostW, hRunsCall, _⟩ => ?_
  refine (bwp_consAllocW (by omega) (by omega)).step fun outW _ _ _ ⟨_, houtW, voutW, _⟩ => ?_
  refine (bwp_consAllocW (by omega) houtW).step fun retW _ _ _ ⟨_, hretW, vretW, _⟩ => ?_
  refine .pure fun _ _ _ => ?_
  have hpre : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hinst : (dwAt 6).v V = dgAt cs 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  rw [hinst] at hRunsHere hInstExact
  rw [vopW] at vopC hIdGLt hChGLt hInstExact hSpHere
  rw [vc11] at vcntI
  rw [vc20] at vsplI
  have hcntPos' : 0 < (V countW.id).toNat := by have := hcntPos rfl; rwa [vz] at this
  have hcntLt' : (V countW.id).toNat < 65 := by have := hcntLt rfl; rwa [vc65] at this
  have hOpTab : OpTabBothOk mem (V tv0W.id) (V tv3W.id) := by
    have := (hOpTabCall rfl rfl).2.2.2.2.1 (by rw [vc29]) vz rfl
    simpa only [List.map_cons, List.map_nil, List.getD_cons_zero] using this
  have hRuns : RunsOk H Q mem sponge SparseOk (V countW.id) (dgAt cs 0) (V tv0W.id) (V tv3W.id) (V postW.id) := by
    have := (hRunsCall rfl rfl).2.2.2.2.2.1 (by rw [vc25]) (by simp [dwAt, DW.wires])
    simpa only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      dwAt, DW.wires, dgAt, List.getD_cons_zero, List.getD_cons_succ, hvc 0 (by decide), hvc 1 (by decide),
      hvc 2 (by decide), hvc 3 (by decide)] using this
  obtain ⟨runs, hrunsLen, hrunsIn, hrunsEq⟩ := hRuns hcntPos'
  have hCntPartsEq :
      ((((List.range 4).map fun i => (32, (cntImg.drop (4 * i)).take 4)) ++
        [(8, [idx cntImg 16]), (8, [idx cntImg 17])]).map fun (p : Part) => (p.1, vs V p.2)) =
      (((List.range 4).map fun i => (32, ((heapWords mem 11#64 9).drop (4 * i)).take 4)) ++
        [(8, [(heapWords mem 11#64 9).getD 16 0#64]), (8, [(heapWords mem 11#64 9).getD 17 0#64])]) := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left; intro i _
      show (32, vs V ((cntImg.drop (4 * i)).take 4)) = (32, ((heapWords mem 11#64 9).drop (4 * i)).take 4)
      rw [vs, List.map_take, List.map_drop, ← vs, vcntI]
    · show [(8, [V (idx cntImg 16).id]), (8, [V (idx cntImg 17).id])] =
        [(8, [(heapWords mem 11#64 9).getD 16 0#64]), (8, [(heapWords mem 11#64 9).getD 17 0#64])]
      rw [idx_v (V := V) cntImg (i := 16) (by omega), idx_v (V := V) cntImg (i := 17) (by omega), vcntI]
  have hSplPartsEq :
      ((((List.range 4).map fun i => (32, (splImg.drop (4 * i)).take 4)) ++
        [(8, [idx splImg 16]), (8, [idx splImg 17])]).map fun (p : Part) => (p.1, vs V p.2)) =
      (((List.range 4).map fun i => (32, ((heapWords mem 20#64 9).drop (4 * i)).take 4)) ++
        [(8, [(heapWords mem 20#64 9).getD 16 0#64]), (8, [(heapWords mem 20#64 9).getD 17 0#64])]) := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left; intro i _
      show (32, vs V ((splImg.drop (4 * i)).take 4)) = (32, ((heapWords mem 20#64 9).drop (4 * i)).take 4)
      rw [vs, List.map_take, List.map_drop, ← vs, vsplI]
    · show [(8, [V (idx splImg 16).id]), (8, [V (idx splImg 17).id])] =
        [(8, [(heapWords mem 20#64 9).getD 16 0#64]), (8, [(heapWords mem 20#64 9).getD 17 0#64])]
      rw [idx_v (V := V) splImg (i := 16) (by omega), idx_v (V := V) splImg (i := 17) (by omega), vsplI]
  have hpCntEq : vs V pCnt = programNameSpec (heapWords mem 11#64 9) := by
    rw [vpCnt, hCntPartsEq]; rfl
  have hpSplEq : vs V pSpl = programNameSpec (heapWords mem 20#64 9) := by
    rw [vpSpl, hSplPartsEq]; rfl
  have hprogsEq : (progs.1, vs V progs.2) =
      packSpec [(50, programNameSpec (heapWords mem 11#64 9)), (50, programNameSpec (heapWords mem 20#64 9))] := by
    rw [vprogs]; simp [hpCntEq, hpSplEq]
  have hChPartsEq :
      ([(50, opCells.take 7), (0, []), (0, []), progs, (32, tokD.wires), (1, [profW]), (17, [r0, r1, r2])].map
        fun p => (p.1, vs V p.2)) =
      [(50, (heapWords mem 1#64 7).take 7), (0, []), (0, []),
       packSpec [(50, programNameSpec (heapWords mem 11#64 9)), (50, programNameSpec (heapWords mem 20#64 9))],
       (32, tokenIdSpec.words), (1, [V profW.id]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])] := by
    have htak : vs V (opCells.take 7) = (heapWords mem 1#64 7).take 7 := by
      rw [vs, List.map_take, ← vs, vopC]
    have htokW : vs V tokD.wires = tokenIdSpec.words := by
      simp [vs, DW.wires, ← vtokD, DW.v, Dg.words]
    have hrW : vs V [r0, r1, r2] = [0xa0f#64, 0x3ff0000000000000#64, 50#64] := by
      simp [vs, vr0, vr1, vr2]
    have hnil : vs V [] = [] := rfl
    have hprofW' : vs V [profW] = [V profW.id] := rfl
    simp only [List.map_cons, List.map_nil, htak, hnil, hprogsEq, htokW, hprofW', hrW]
  have hchainEq : framedSpec "solana-squared.chain/v1"
      [(50, (heapWords mem 1#64 7).take 7), (0, []), (0, []),
       packSpec [(50, programNameSpec (heapWords mem 11#64 9)), (50, programNameSpec (heapWords mem 20#64 9))],
       (32, tokenIdSpec.words), (1, [V profW.id]), (17, [0xa0f#64, 0x3ff0000000000000#64, 50#64])] =
      (heapWords mem 1#64 7).drop 7 := by
    have h1 := hchSame
    rw [vchName, vs, List.map_drop, ← vs, vopC] at h1
    rw [← h1, hChPartsEq]
  rw [hCntPartsEq] at hSpCnt
  rw [hSplPartsEq] at hSpSpl
  rw [hChPartsEq] at hSpCh
  have hretCell := vretW rfl
  have houtCell := voutW rfl
  refine ⟨{
    count := V countW.id, count_pos := hcntPos', count_le := hcntLt'
    here := (V hereW.1.id, V hereW.2.1.id, V hereW.2.2.id), runsHere := hRunsHere
    opening := heapWords mem 1#64 7, opening_eq := rfl
    bookWords := heapWords mem 8#64 3, bookWords_eq := rfl
    id_g_lt := hIdGLt, ch_g_lt := hChGLt
    inst_eq := by simpa only [show (1#64 : Word) + 7#64 = 8#64 by decide] using hInstExact
    counterImg := heapWords mem 11#64 9, counterImg_eq := rfl
    splImg := heapWords mem 20#64 9, splImg_eq := rfl
    profile := V profW.id, profile_lt := by have := hprofLt rfl; rwa [vc4] at this
    features_zero := by have := hfeatZero rfl; rw [vfeat, W.toConsPtr, vc29p, vz] at this; exact this
    sponge_queried := fun s hs => by
      unfold entryKeccakStates at hs
      simp only [List.mem_append] at hs
      rcases hs with (((hs | hs) | hs) | hs) | hs
      · exact hSpHere s (List.mem_append_left _ hs)
      · exact hSpHere s (List.mem_append_right _ (by simpa only [show (1#64 : Word) + 7#64 = 8#64 by decide] using hs))
      · exact hSpCnt s hs
      · exact hSpSpl s hs
      · exact hSpCh s hs
    tabV0 := V tv0W.id, tabV3 := V tv3W.id
    tabV0_lt := by have := htv0Lt rfl; rwa [vcLim1] at this
    tabV3_lt := by have := htv3Lt rfl; rwa [vcLim2] at this
    opTab := hOpTab
    counter_v3 := by have := hCntV3 rfl; rw [idx_v (V := V) cntImg (i := 4) (by omega), vcntI, vc3] at this; exact this
    spl_v0 := by have := hSplV0 rfl; rw [idx_v (V := V) splImg (i := 4) (by omega), vsplI, vz] at this; exact this
    spl_id := by have := hSplId rfl; rw [headD_v' (by omega), vsplI, vtokD] at this; exact this
    counter_apart := ⟨by have := hAp1 rfl; rwa [headD_v' (by omega), vcntI, vtokD] at this,
      by have := hAp2 rfl; rw [headD_v' (by omega), vcntI] at this; simpa [zeroD, DW.v, vz, Dg.zero] using this,
      by have := hAp3 rfl; rwa [headD_v' (by omega), vcntI, headD_v' hbrLen, vbrLit] at this⟩
    chain_match := hchainEq
    runs := runs, runs_len := hrunsLen, chain_in := hrunsIn
    chain_eq := by rw [W.fromConsPtr, hretCell]; exact hrunsEq
    out_count := by rw [W.fromConsPtr, hretCell, W.fromConsPtr, houtCell]
    out_zero := by rw [W.fromConsPtr, hretCell, W.fromConsPtr, houtCell]; exact vz
  }⟩

end Regions

#assert_std_axioms
  isHash_of_isComp dataHash_empty bwp_ifW bwp_cellsM_val bwp_bookPermW_logged bwp_twoBlocksM_logged
  hereM_exact_bwp bwp_written bwp_dataHash
  bwp_payerPair bwp_checkAccount bwp_tokenPair bwp_mintPair bwp_guestPair bwp_posted
  bwp_programRoot bwp_executionRoot touches_bwp project_bwp runOne_bwp entry_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceBook
import PanZk.Zkvm.SolanaSquaredBook.ClosedRules
import PanZk.Zkvm.MlDsaBook.Rules
import PanZk.Zkvm.SbpfSparseSound.Tree
import Dsig.Tactics.StdAxioms

/-!
# Pure specifications and `SemBWP` rules for `SolanaSquaredSbpfEvidenceBook`

Every helper in `SolanaSquaredSbpfEvidenceBook` (`pack`, `sponge`, `framed`, `inputIndex`,
`dictionary`, `written`, `accounts`, `checkAccount`, `dataHash`, `payerPair`, `tokenPair`,
`mintPair`, `guestPair`, `apartKeys`, `posted`, `leaves`, `programRoot`, `executionRoot`)
has a pure functional model over `Word` / `List Word` / `Dg` and a `SemBWP` lemma equating
the circuit's output wires to that model.
-/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open Dsig.Compiler.SlabKeccak (keccakP12 keccakF)
open PanZk.Zkvm.MlDsaBook (vs bwp_permW bwp_keccakW bwp_xorL bwp_sameL below_nil)
open PanZk.Zkvm.SbpfSparseSound (depthOf)

set_option autoImplicit false

/-! ## Permutation adapter between `MlDsaBook.IsPerm` and `Book.IsPerm` -/

def p12List (a : List Word) : List Word :=
  (List.range 25).map (keccakP12 fun j => a.getD j 0#64)

def k24List (a : List Word) : List Word :=
  (List.range 25).map (keccakF fun j => a.getD j 0#64)

theorem p12List_length (a : List Word) : (p12List a).length = 25 := by simp [p12List]
theorem k24List_length (a : List Word) : (k24List a).length = 25 := by simp [k24List]

theorem bookIsPerm_of_mlDsa {sponge : SpongeRel} (hp : MlDsaBook.IsPerm sponge) :
    Book.IsPerm p12List sponge := by
  intro a b ha hb hsp
  have hget := hp a b ha hb hsp
  refine List.ext_getElem (by rw [hb, p12List_length]) fun i hi _ => ?_
  have hi25 : i < 25 := by omega
  have h1 : b.getD i 0#64 = b[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [← h1, hget i hi25]
  simp [p12List]

/-! ## Pure functional specs -/

def setXorSpec (i : Nat) (x : Word) : List Word → List Word
  | [] => []
  | w :: ws =>
    match i with
    | 0 => (w ^^^ x) :: ws
    | i + 1 => w :: setXorSpec i x ws

def setSpec (i : Nat) (x : Word) : List Word → List Word
  | [] => []
  | w :: ws =>
    match i with
    | 0 => x :: ws
    | i + 1 => w :: setSpec i x ws

def packWordsSpec : Nat → List Word → List Word → List Word
  | _, [], acc => acc
  | atByte, x :: xs, acc =>
    let i := atByte / 8
    let shift := (atByte % 8) * 8
    let lo := if shift == 0 then x else x <<< shift
    let hi := if shift == 0 then 0#64 else x >>> (64 - shift)
    packWordsSpec (atByte + 8) xs (setSpec (i + 1) hi (setXorSpec i lo acc))

def packPartsSpec : Nat → List (Nat × List Word) → List Word → Nat × List Word
  | len, [], acc => (len, acc.take ((len + 7) / 8))
  | len, (n, xs) :: ps, acc =>
    packPartsSpec (len + n) ps (packWordsSpec len xs acc)

def packSpec (parts : List (Nat × List Word)) : Nat × List Word :=
  let size := parts.foldl (fun n p => n + p.1) 0
  packPartsSpec 0 parts (List.replicate ((size + 7) / 8 + 1) 0#64)

def mkBlockSpec (words : List Word) (off : Nat) (last : Bool) : Nat → Nat → List Word
  | _, 0 => []
  | j, n + 1 =>
    let x := words.getD (off + j) 0#64
    let w := if j == 16 && last then x ^^^ 0x8000000000000000#64 else x
    w :: mkBlockSpec words off last (j + 1) n

def xorListSpec : List Word → List Word → List Word
  | [], ys => ys
  | _ :: _, [] => []
  | x :: xs, y :: ys => (x ^^^ y) :: xorListSpec xs ys

def absorbSpec (domain len : Nat) (words : List Word) : Nat → Nat → List Word → List Word
  | _, 0, st => st
  | i, n + 1, st =>
    let block := mkBlockSpec words (17 * i) ((i + 1) * 136 ≥ len) 0 17
    let mixed := xorListSpec block st
    let st' := if domain == 1 then k24List mixed else p12List mixed
    absorbSpec domain len words (i + 1) n st'

def spongeSpec (domain : Nat) (parts : List (Nat × List Word)) : List Word :=
  let (len, packed) := packSpec (parts ++ [(1, [BitVec.ofNat 64 domain])])
  let st := absorbSpec domain len packed 0 ((len + 135) / 136) (List.replicate 25 0#64)
  st.take 6 ++ [st.getD 6 0#64 &&& BitVec.ofNat 64 65535]

def framePartsSpec : List (Nat × List Word) → List (Nat × List Word)
  | [] => []
  | p :: ps => (8, [BitVec.ofNat 64 p.1]) :: p :: framePartsSpec ps

def framedSpec (label : String) (parts : List (Nat × List Word)) : List Word :=
  spongeSpec 31 (framePartsSpec (literalWords label :: parts))

def headDgOf (l : List Word) : Dg :=
  ⟨l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64⟩

def dataHashSpec (owner : Dg) (data : Nat × List Word) : Dg :=
  headDgOf (framedSpec "solana-squared.account/v1" [(32, owner.words), (1, [0#64]), data])

def guestHashSpec (mark : Word) (program payer : Dg) (v : Word) : Dg :=
  headDgOf (framedSpec "solana-squared.guest/v1" [(8, [mark]), (32, program.words), (40, payer.words ++ [v])])

def programNameSpec (image : List Word) : List Word :=
  framedSpec "solana-squared.program/v2"
    (((List.range 4).map fun i => (32, (image.drop (4 * i)).take 4)) ++
      [(8, [image.getD 16 0#64]), (8, [image.getD 17 0#64])])

/-- Exact list of 25-word Keccak-p12 inputs evaluated by `absorbSpec` (when `domain ≠ 1`). -/
def absorbStates (domain len : Nat) (words : List Word) : Nat → Nat → List Word → List (List Word)
  | _, 0, _ => []
  | i, n + 1, st =>
    let block := mkBlockSpec words (17 * i) ((i + 1) * 136 ≥ len) 0 17
    let mixed := xorListSpec block st
    let st' := if domain == 1 then k24List mixed else p12List mixed
    mixed :: absorbStates domain len words (i + 1) n st'

/-- Exact list of 25-word Keccak-p12 inputs evaluated by `spongeSpec`. -/
def spongeStates (domain : Nat) (parts : List (Nat × List Word)) : List (List Word) :=
  let (len, packed) := packSpec (parts ++ [(1, [BitVec.ofNat 64 domain])])
  absorbStates domain len packed 0 ((len + 135) / 136) (List.replicate 25 0#64)

/-- Exact list of 25-word Keccak-p12 inputs evaluated by `framedSpec`. -/
def framedStates (label : String) (parts : List (Nat × List Word)) : List (List Word) :=
  spongeStates 31 (framePartsSpec (literalWords label :: parts))

/-- Exact pair of 25-word Keccak-p12 inputs evaluated by `twoBlocks p12List l`. -/
def twoBlocksStates (l : List Word) : List (List Word) :=
  let b0 := l.take 17 ++ List.replicate 8 0#64
  [b0, absorbed (p12List b0) (l.drop 17)]

/-- First 7 words of a list packaged as a `D50`. -/
def d50OfList (l : List Word) : D50 :=
  ⟨l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, l.getD 5 0#64, l.getD 6 0#64⟩

/-- Instance digest computed by `hereM` from `(idWords, chWords, bookWords)`. -/
def instanceOfOpening (idWords chWords bookWords : List Word) : Dg :=
  headDg (twoBlocks p12List (instanceBlocks
    (headD50 (twoBlocks p12List (solanaBlocks (d50OfList idWords) (d50OfList chWords))))
    bookWords))

def inputIndexGoSpec (pos : Word) : Nat → List Nat → Word → Bool → Word × Bool
  | _, [], off, pad => (pos - off, pad)
  | j, whereAt :: rest, off, pad =>
    let lo := BitVec.ofNat 64 (whereAt + 1280 * j)
    let hi := BitVec.ofNat 64 (whereAt + 1280 * (j + 1))
    let after := decide (hi.toNat ≤ pos.toNat)
    let inGap := decide (lo.toNat ≤ pos.toNat) && decide (pos.toNat < hi.toNat)
    let pad' := pad || inGap
    let off' := if after then BitVec.ofNat 64 (1280 * (j + 1)) else off
    inputIndexGoSpec pos (j + 1) rest off' pad'

def inputIndexSpec (pos : Word) (gaps : List Nat) : Word × Bool :=
  inputIndexGoSpec pos 0 gaps 0#64 false

def smearSpec : List UInt8 → Word → Word
  | [], v => v
  | s :: ss, v => smearSpec ss (v ||| (v >>> s.toNat))

def leavesSpec (n : Word) (shift : UInt8) : Word :=
  let v0 := (if n = 0#64 then 0#64 else n - 1#64) >>> shift.toNat
  smearSpec [1, 2, 4, 8, 16, 32] v0 + 1#64

/-! ## Arithmetic fact for `leavesSpec` -/

private theorem smear_pow2 (x : Word) (hx : x.toNat < 2 ^ 32) :
    (smearSpec [1, 2, 4, 8, 16, 32] x + 1#64).toNat = 2 ^ depthOf (x.toNat + 1) := by
  -- For `x < 2^32`, bit-smearing fills all bits below the highest set bit, so `smear x + 1 = 2 ^ depthOf (x + 1)`.
  have hsm : ∀ (v : Nat), v < 2 ^ 32 →
      let v1 := v ||| (v >>> 1)
      let v2 := v1 ||| (v1 >>> 2)
      let v3 := v2 ||| (v2 >>> 4)
      let v4 := v3 ||| (v3 >>> 8)
      let v5 := v4 ||| (v4 >>> 16)
      v5 + 1 = 2 ^ depthOf (v + 1) := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; decide
    · -- Let `k = v.log2`, so `2^k ≤ v < 2^(k+1)` and `k < 32`.
      let k := v.log2
      have hk_lo : 2 ^ k ≤ v := Nat.log2_self_le hv0
      have hk_hi : v < 2 ^ (k + 1) := Nat.lt_log2_self
      have hk32 : k < 32 := Nat.lt_of_not_le fun hge => by
        have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
        omega
      have hdep : depthOf (v + 1) = k + 1 := by
        unfold depthOf
        have hgt : ¬ (v + 1 ≤ 1) := by omega
        simp [hgt, k]
      rw [hdep]
      -- Show every bit `i < k + 1` of `v5` is `true`, and every bit `i ≥ k + 1` is `false`, so `v5 = 2^(k+1) - 1`.
      have htop : ∀ w, w < 2 ^ (k + 1) → ∀ s, (w ||| (w >>> s)) < 2 ^ (k + 1) := by
        intro w hw s
        exact Nat.or_lt_two_pow hw (Nat.lt_of_le_of_lt (Nat.shiftRight_le w s) hw)
      have hv5_lt : (((((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) |||
          ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) |||
          (((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) ||| ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) >>> 8) |||
          ((((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) ||| ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) |||
          (((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) ||| ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) >>> 8) >>> 16) < 2 ^ (k + 1) :=
        htop _ (htop _ (htop _ (htop _ (htop _ hk_hi 1) 2) 4) 8) 16
      have hbit_k : v.testBit k = true := by
        have hdiv : v / 2 ^ k = 1 :=
          Nat.le_antisymm
            (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (show v < 2 ^ k * 2 by rw [← Nat.pow_succ]; exact hk_hi)))
            (Nat.div_pos hk_lo (Nat.two_pow_pos k))
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
      have hstep : ∀ (w s d : Nat), s ≤ d → (∀ i, i ≤ k → k - i < d → w.testBit i = true) →
          ∀ i, i ≤ k → k - i < d + s → (w ||| (w >>> s)).testBit i = true := by
        intro w s d hsd hw i hik hi
        rw [Nat.testBit_or, Nat.testBit_shiftRight]
        by_cases h1 : k - i < d
        · rw [hw i hik h1, Bool.true_or]
        · have : s + i ≤ k ∧ k - (s + i) < d := by omega
          rw [hw (s + i) this.1 this.2, Bool.or_true]
      have b0 : ∀ i, i ≤ k → k - i < 1 → v.testBit i = true := by
        intro i hik hi
        rw [show i = k by omega]
        exact hbit_k
      have b1 := hstep _ 1 1 (by decide) b0
      have b2 := hstep _ 2 2 (by decide) b1
      have b3 := hstep _ 4 4 (by decide) b2
      have b4 := hstep _ 8 8 (by decide) b3
      have b5 := hstep _ 16 16 (by decide) b4
      let v5 := (((((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) |||
          ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) |||
          (((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) ||| ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) >>> 8) |||
          ((((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) ||| ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) |||
          (((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) ||| ((v ||| v >>> 1) ||| (v ||| v >>> 1) >>> 2) >>> 4) >>> 8) >>> 16)
      have hv5_eq : v5 = 2 ^ (k + 1) - 1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_two_pow_sub_one]
        by_cases hi : i < k + 1
        · rw [decide_eq_true hi]; exact b5 i (by omega) (by omega)
        · rw [decide_eq_false hi]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv5_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      omega
  have h32 : (smearSpec [1, 2, 4, 8, 16, 32] x).toNat =
      (((((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) |||
        ((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) >>> 4) |||
        (((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) |||
        ((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) >>> 4) >>> 8) |||
        ((((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) |||
        ((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) >>> 4) |||
        (((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) |||
        ((x.toNat ||| x.toNat >>> 1) ||| (x.toNat ||| x.toNat >>> 1) >>> 2) >>> 4) >>> 8) >>> 16) := by
    have hlt32 : ∀ w : Nat, w < 2 ^ 32 → w >>> 32 = 0 := fun w hw => by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hw
    have hstep32 : ∀ w : Nat, w < 2 ^ 32 → ∀ s, (w ||| w >>> s) < 2 ^ 32 := fun w hw s =>
      Nat.or_lt_two_pow hw (Nat.lt_of_le_of_lt (Nat.shiftRight_le w s) hw)
    have hlt5 := hstep32 _ (hstep32 _ (hstep32 _ (hstep32 _ (hstep32 _ hx 1) 2) 4) 8) 16
    simp only [smearSpec, BitVec.toNat_or, BitVec.toNat_ushiftRight,
      show (1 : UInt8).toNat = 1 by decide, show (2 : UInt8).toNat = 2 by decide,
      show (4 : UInt8).toNat = 4 by decide, show (8 : UInt8).toNat = 8 by decide,
      show (16 : UInt8).toNat = 16 by decide, show (32 : UInt8).toNat = 32 by decide]
    rw [hlt32 _ hlt5, Nat.or_zero]
  have hres := hsm x.toNat hx
  rw [BitVec.toNat_add, h32, BitVec.toNat_ofNat]
  have hlt264 : 2 ^ depthOf (x.toNat + 1) < 2 ^ 64 := by
    have : depthOf (x.toNat + 1) ≤ 32 := PanZk.Zkvm.SbpfSparseSound.depthOf_le (by omega)
    have : 2 ^ depthOf (x.toNat + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) this
    omega
  rw [show 1 % 2 ^ 64 = 1 by decide, hres]
  exact Nat.mod_eq_of_lt hlt264

theorem leavesSpec_code {n : Word} (hn : n.toNat < 2 ^ 31) :
    leavesSpec n 3 = BitVec.ofNat 64 (2 ^ depthOf ((n.toNat + 7) / 8)) := by
  apply BitVec.eq_of_toNat_eq
  unfold leavesSpec
  by_cases h0 : n = 0#64
  · subst h0; decide
  · have hpos : 0 < n.toNat := Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
    simp only [h0, ↓reduceIte]
    have hsub : (n - 1#64).toNat = n.toNat - 1 := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hshr : ((n - 1#64) >>> (3 : UInt8).toNat).toNat = (n.toNat - 1) / 8 := by
      rw [show (3 : UInt8).toNat = 3 by decide, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]
    have hlt : ((n - 1#64) >>> (3 : UInt8).toNat).toNat < 2 ^ 32 := by omega
    rw [smear_pow2 _ hlt, hshr, show (n.toNat - 1) / 8 + 1 = (n.toNat + 7) / 8 by omega]
    have hle : depthOf ((n.toNat + 7) / 8) ≤ 32 := PanZk.Zkvm.SbpfSparseSound.depthOf_le (by omega)
    have : 2 ^ depthOf ((n.toNat + 7) / 8) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hle
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem leavesSpec_ro {n : Word} (hn : n.toNat < 2 ^ 31) :
    leavesSpec n 6 = BitVec.ofNat 64 (2 ^ depthOf ((n.toNat + 63) / 64)) := by
  apply BitVec.eq_of_toNat_eq
  unfold leavesSpec
  by_cases h0 : n = 0#64
  · subst h0; decide
  · have hpos : 0 < n.toNat := Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
    simp only [h0, ↓reduceIte]
    have hsub : (n - 1#64).toNat = n.toNat - 1 := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hshr : ((n - 1#64) >>> (6 : UInt8).toNat).toNat = (n.toNat - 1) / 64 := by
      rw [show (6 : UInt8).toNat = 6 by decide, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]
    have hlt : ((n - 1#64) >>> (6 : UInt8).toNat).toNat < 2 ^ 32 := by omega
    rw [smear_pow2 _ hlt, hshr, show (n.toNat - 1) / 64 + 1 = (n.toNat + 63) / 64 by omega]
    have hle : depthOf ((n.toNat + 63) / 64) ≤ 32 := PanZk.Zkvm.SbpfSparseSound.depthOf_le (by omega)
    have : 2 ^ depthOf ((n.toNat + 63) / 64) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hle
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## `SemBWP` lemmas for the pure-recursive circuit builders -/

section BWP
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem below_mono {l : List (W .u64)} {a b : Nat} (h : Below l a) (hle : a ≤ b) : Below l b :=
  fun w hw => Nat.lt_of_lt_of_le (h w hw) hle

private theorem vs_getD (V : Nat → Word) {l : List (W .u64)} {z : W .u64} (hz : V z.id = 0#64) (i : Nat) :
    V (l.getD i z).id = (vs V l).getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, vs, List.getElem?_map]
  cases l[i]? with
  | none => exact hz
  | some _ => rfl

theorem bwp_constList : ∀ (cs : List Word) {n : Nat} {es : ESt},
    SemBWP mem sponge CallOk V g gVal n es (constList cs)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ vs V o = cs)
  | [], _, _ => by unfold constList; exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl⟩
  | c :: cs, n, es => by
    unfold constList
    refine (SemBWP.of_semWP (wp_constW c)).step ?_
    intro w n1 _ _ ⟨l1, wlt, _, hw⟩
    refine (bwp_constList cs).step ?_
    intro r n2 _ _ ⟨l2, br, vr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact br x hx
    · show V w.id :: vs V r = c :: cs; rw [hw, vr]

theorem bwp_literal (s : String) :
    SemBWP mem sponge CallOk V g gVal n es (literal s)
      (fun o n' _ => n ≤ n' ∧ Below o.2 n' ∧ o.1 = (literalWords s).1 ∧ vs V o.2 = (literalWords s).2) := by
  unfold literal
  refine (bwp_constList (literalWords s).2).step ?_
  intro o n' _ _ ⟨le, bo, vo⟩
  exact .pure fun _ _ _ => ⟨le, bo, rfl, vo⟩

theorem bwp_setXorW (x : Wire) : ∀ (i : Nat) (ws : Words) {n : Nat} {es : ESt}, x.id < n → Below ws n →
    SemBWP mem sponge CallOk V g gVal n es (setXorW i x ws)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ vs V o = setXorSpec i (V x.id) (vs V ws))
  | _, [], _, _, _, _ => by unfold setXorW setXorSpec; exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl⟩
  | 0, w :: ws, n, es, hx, hws => by
    unfold setXorW setXorSpec
    refine (SemBWP.of_semWP (wp_xorW (hws w List.mem_cons_self) hx)).step ?_
    intro y n1 _ _ ⟨l1, ylt, _, hy⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [vs, hy]⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ylt
    · exact Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) (by omega)
  | i + 1, w :: ws, n, es, hx, hws => by
    unfold setXorW setXorSpec
    refine (bwp_setXorW x i ws hx (fun u hu => hws u (List.mem_cons_of_mem _ hu))).step ?_
    intro r n1 _ _ ⟨l1, br, vr⟩
    refine .pure fun _ _ _ => ⟨l1, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Nat.lt_of_lt_of_le (hws u List.mem_cons_self) l1
      · exact br u hu
    · show V w.id :: vs V r = V w.id :: setXorSpec i (V x.id) (vs V ws); rw [vr]

private theorem setW_below {i : Nat} {x : Wire} {ws : Words} (hx : x.id < n) (hws : Below ws n) :
    Below (setW i x ws) n := by
  induction ws generalizing i with
  | nil => simp [setW]; exact below_nil
  | cons w ws ih =>
    cases i with
    | zero =>
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hx
      · exact hws u (List.mem_cons_of_mem _ hu)
    | succ i =>
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hws u List.mem_cons_self
      · exact ih (fun y hy => hws y (List.mem_cons_of_mem _ hy)) u hu

private theorem vs_setW (V : Nat → Word) : ∀ (i : Nat) (x : Wire) (ws : Words),
    vs V (setW i x ws) = setSpec i (V x.id) (vs V ws)
  | _, _, [] => by simp [setW, setSpec, vs]
  | 0, _, _ :: _ => rfl
  | i + 1, x, w :: ws => by
    show V w.id :: vs V (setW i x ws) = V w.id :: setSpec i (V x.id) (vs V ws)
    rw [vs_setW V i x ws]

theorem bwp_packWords {z : Wire} (hzV : V z.id = 0#64) :
    ∀ (atByte : Nat) (xs acc : Words) {n : Nat} {es : ESt},
      z.id < n → Below xs n → Below acc n →
      SemBWP mem sponge CallOk V g gVal n es (packWords z atByte xs acc)
        (fun o n' _ => n ≤ n' ∧ Below o n' ∧ vs V o = packWordsSpec atByte (vs V xs) (vs V acc))
  | _, [], acc, _, _, _, _, hacc => by
    unfold packWords packWordsSpec; exact .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, rfl⟩
  | atByte, x :: xs, acc, n, es, hz, hxs, hacc => by
    unfold packWords packWordsSpec
    dsimp only
    have hx : x.id < n := hxs x List.mem_cons_self
    have hxs' : Below xs n := fun u hu => hxs u (List.mem_cons_of_mem _ hu)
    by_cases hsh : (atByte % 8) * 8 = 0
    · simp only [hsh, beq_self_eq_true, ↓reduceIte, sem_pure_bind]
      refine (bwp_setXorW x (atByte / 8) acc hx hacc).step ?_
      intro acc1 n1 _ _ ⟨l1, ba1, va1⟩
      refine (bwp_packWords hzV (atByte + 8) xs (setW (atByte / 8 + 1) z acc1)
        (by omega) (below_mono hxs' l1) (setW_below (by omega) ba1)).weaken ?_
      intro o n2 _ _ ⟨l2, bo, vo⟩
      refine ⟨by omega, bo, ?_⟩
      rw [vo, vs_setW, hzV, va1]
      simp [vs, hsh]
    · have hshF : ((atByte % 8) * 8 == 0) = false := beq_false_of_ne hsh
      have hsh_lt : (atByte % 8) * 8 < 256 := by omega
      have hsh2_lt : 64 - (atByte % 8) * 8 < 256 := by omega
      simp only [hshF, Bool.false_eq_true, ↓reduceIte]
      refine (SemBWP.of_semWP (wp_shlW hx)).step ?_
      intro lo n1 _ _ ⟨l1, hlo, _, vlo⟩
      refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le hx (by omega)))).step ?_
      intro hi n2 _ _ ⟨l2, hhi, _, vhi⟩
      refine (bwp_setXorW lo (atByte / 8) acc (by omega) (below_mono hacc (by omega))).step ?_
      intro acc1 n3 _ _ ⟨l3, ba1, va1⟩
      refine (bwp_packWords hzV (atByte + 8) xs (setW (atByte / 8 + 1) hi acc1)
        (by omega) (below_mono hxs' (by omega)) (setW_below (by omega) ba1)).weaken ?_
      intro o n4 _ _ ⟨l4, bo, vo⟩
      refine ⟨by omega, bo, ?_⟩
      have hu1 : (UInt8.ofNat ((atByte % 8) * 8)).toNat = (atByte % 8) * 8 := by
        simp; omega
      have hu2 : (UInt8.ofNat (64 - (atByte % 8) * 8)).toNat = 64 - (atByte % 8) * 8 := by
        simp; omega
      rw [vo, vs_setW, vhi, va1, vlo, hu1, hu2]
      simp [vs, hshF]

theorem bwp_packParts {z : Wire} (hzV : V z.id = 0#64) :
    ∀ (len : Nat) (parts : List Part) (acc : Words) {n : Nat} {es : ESt},
      z.id < n → (∀ p ∈ parts, Below p.2 n) → Below acc n →
      SemBWP mem sponge CallOk V g gVal n es (packParts z len parts acc)
        (fun o n' _ => n ≤ n' ∧ Below o.2 n' ∧
          (o.1, vs V o.2) = packPartsSpec len (parts.map fun p => (p.1, vs V p.2)) (vs V acc))
  | len, [], acc, _, _, _, _, hacc => by
    unfold packParts packPartsSpec
    refine .pure fun _ _ _ => ⟨Nat.le_refl _, fun w hw => hacc w (List.mem_of_mem_take hw), ?_⟩
    simp [vs, List.map_take]
  | len, (sz, xs) :: ps, acc, n, es, hz, hps, hacc => by
    unfold packParts packPartsSpec
    refine (bwp_packWords hzV len xs acc hz (hps (sz, xs) List.mem_cons_self) hacc).step ?_
    intro acc1 n1 _ _ ⟨l1, ba1, va1⟩
    refine (bwp_packParts hzV (len + sz) ps acc1 (by omega)
      (fun p hp => below_mono (hps p (List.mem_cons_of_mem _ hp)) l1) ba1).weaken ?_
    intro o n2 _ _ ⟨l2, bo, vo⟩
    refine ⟨by omega, bo, ?_⟩
    simpa [va1] using vo

theorem bwp_pack (parts : List Part) (hp : ∀ p ∈ parts, Below p.2 n) :
    SemBWP mem sponge CallOk V g gVal n es (pack parts)
      (fun o n' _ => n ≤ n' ∧ Below o.2 n' ∧
        (o.1, vs V o.2) = packSpec (parts.map fun p => (p.1, vs V p.2))) := by
  unfold pack packSpec k
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro z n1 _ _ ⟨l1, hz, _, vz⟩
  have hfold : ∀ acc, (parts.map fun p => (p.1, vs V p.2)).foldl (fun a p => a + p.1) acc =
      parts.foldl (fun a p => a + p.1) acc := by
    clear hp
    induction parts with
    | nil => intro _; rfl
    | cons p ps ih => intro acc; exact ih (acc + p.1)
  rw [hfold 0]
  refine (bwp_packParts vz 0 parts (List.replicate ((parts.foldl (fun acc p => acc + p.1) 0 + 7) / 8 + 1) z)
    hz (fun p m => below_mono (hp p m) (by omega))
    (fun w hw => by rw [(List.mem_replicate.1 hw).2]; exact hz)).weaken ?_
  intro o n2 _ _ ⟨l2, bo, vo⟩
  refine ⟨by omega, bo, ?_⟩
  simpa [vs, List.map_replicate, vz] using vo

theorem bwp_mkBlock {z : Wire} (hzV : V z.id = 0#64) (words : Words) (off : Nat) (last : Bool) :
    ∀ (j m : Nat) {n : Nat} {es : ESt}, z.id < n → Below words n →
      SemBWP mem sponge CallOk V g gVal n es (mkBlock z words off last j m)
        (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = m ∧ vs V o = mkBlockSpec (vs V words) off last j m)
  | _, 0, _, _, _, _ => by unfold mkBlock mkBlockSpec; exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl, rfl⟩
  | j, m + 1, n, es, hz, hw => by
    unfold mkBlock mkBlockSpec
    have hx : (words.getD (off + j) z).id < n := by
      rw [List.getD_eq_getElem?_getD]
      cases h : words[off + j]? with
      | none => exact hz
      | some w => exact hw w (List.mem_of_getElem? h)
    by_cases hcond : (j == 16 && last) = true
    · simp only [hcond, ↓reduceIte]
      refine (SemBWP.of_semWP (wp_constW 0x8000000000000000#64)).step ?_
      intro c n1 _ _ ⟨l1, hc, _, vc⟩
      refine (SemBWP.of_semWP (wp_xorW (by omega) hc)).step ?_
      intro w n2 _ _ ⟨l2, hwl, _, vw⟩
      refine (bwp_mkBlock hzV words off last (j + 1) m (by omega) (below_mono hw (by omega))).step ?_
      intro r n3 _ _ ⟨l3, br, lr, vr⟩
      refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr], ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        · exact br u hu
      · show V w.id :: vs V r = _
        rw [vw, vc, vs_getD V hzV, vr]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, sem_pure_bind]
      refine (bwp_mkBlock hzV words off last (j + 1) m hz hw).step ?_
      intro r n1 _ _ ⟨l1, br, lr, vr⟩
      refine .pure fun _ _ _ => ⟨l1, ?_, by simp [lr], ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact Nat.lt_of_lt_of_le hx l1
        · exact br u hu
      · show V (words.getD (off + j) z).id :: vs V r = _
        rw [vs_getD V hzV, vr]

private theorem xorListSpec_getD : ∀ (xs ys : List Word) (i : Nat),
    xs.length ≤ ys.length → (xorListSpec xs ys).getD i 0#64 = xs.getD i 0#64 ^^^ ys.getD i 0#64
  | [], ys, i, _ => by simp [xorListSpec]
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, 0, _ => rfl
  | x :: xs, y :: ys, i + 1, h => xorListSpec_getD xs ys i (by simpa using h)

private theorem xorListSpec_len : ∀ (xs ys : List Word),
    xs.length ≤ ys.length → (xorListSpec xs ys).length = ys.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by simp [xorListSpec, xorListSpec_len xs ys (by simpa using h)]

theorem bwp_absorbBlocks (hp : MlDsaBook.IsPerm sponge) {z : Wire} (hzV : V z.id = 0#64)
    (domain len : Nat) (words : Words) :
    ∀ (i m : Nat) (st : Words) {n : Nat} {es : ESt}, z.id < n → Below words n → Below st n → st.length = 25 →
      SemBWP mem sponge CallOk V g gVal n es (absorbBlocks domain len z words i m st)
        (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 25 ∧
          vs V o = absorbSpec domain len (vs V words) i m (vs V st))
  | _, 0, st, _, _, _, _, hst, hlen => by
    unfold absorbBlocks absorbSpec; exact .pure fun _ _ _ => ⟨Nat.le_refl _, hst, hlen, rfl⟩
  | i, m + 1, st, n, es, hz, hw, hst, hlen => by
    unfold absorbBlocks absorbSpec
    refine (bwp_mkBlock hzV words (17 * i) ((i + 1) * 136 ≥ len) 0 17 hz hw).step ?_
    intro blk n1 _ _ ⟨l1, bblk, lblk, vblk⟩
    refine (bwp_xorL blk st bblk (below_mono hst l1) (by omega)).step ?_
    intro mix n2 _ _ ⟨l2, bmix, lmix, vmix⟩
    have hmix_eq : vs V mix = xorListSpec (vs V blk) (vs V st) := by
      refine List.ext_getElem (by rw [vs, List.length_map, lmix, xorListSpec_len _ _ (by simp [vs, lblk, hlen]), vs, List.length_map]) fun k hk _ => ?_
      have h1 : (vs V mix).getD k 0#64 = (vs V mix)[k] := by simp [List.getD_eq_getElem?_getD, hk]
      have h2 : (xorListSpec (vs V blk) (vs V st)).getD k 0#64 = (xorListSpec (vs V blk) (vs V st))[k] := by
        have hk' : k < (xorListSpec (vs V blk) (vs V st)).length := by
          rw [xorListSpec_len _ _ (by simp [vs, lblk, hlen]), vs, List.length_map]; rw [vs, List.length_map, lmix] at hk; exact hk
        simp [List.getD_eq_getElem?_getD, hk']
      rw [← h1, ← h2, vmix k, xorListSpec_getD _ _ k (by simp [vs, lblk, hlen])]
    by_cases hd : domain = 1
    · subst hd
      simp only [beq_self_eq_true, ↓reduceIte]
      refine (bwp_keccakW hp bmix).step ?_
      intro st' n3 _ _ ⟨l3, bst', lst', vst'⟩
      have hst'_eq : vs V st' = k24List (vs V mix) := by
        refine List.ext_getElem (by simp [vs, lst', k24List_length]) fun k hk _ => ?_
        have hk25 : k < 25 := by simp [vs, lst'] at hk; exact hk
        have h1 : (vs V st').getD k 0#64 = (vs V st')[k] := by simp [List.getD_eq_getElem?_getD, hk]
        rw [← h1, vst' k hk25]; simp [k24List]
      refine (bwp_absorbBlocks hp hzV 1 len words (i + 1) m st' (by omega)
        (below_mono hw (by omega)) bst' lst').weaken ?_
      intro o n4 _ _ ⟨l4, bo, lo, vo⟩
      exact ⟨by omega, bo, lo, by rw [vo, hst'_eq, hmix_eq, vblk]⟩
    · have hdF : (domain == 1) = false := beq_false_of_ne hd
      simp only [hdF, Bool.false_eq_true, ↓reduceIte]
      refine (bwp_permW hp bmix (by omega)).step ?_
      intro st' n3 _ _ ⟨l3, bst', lst', vst'⟩
      have hst'_eq : vs V st' = p12List (vs V mix) := by
        refine List.ext_getElem (by simp [vs, lst', p12List_length]) fun k hk _ => ?_
        have hk25 : k < 25 := by simp [vs, lst'] at hk; exact hk
        have h1 : (vs V st').getD k 0#64 = (vs V st')[k] := by simp [List.getD_eq_getElem?_getD, hk]
        rw [← h1, vst' k hk25]; simp [p12List]
      refine (bwp_absorbBlocks hp hzV domain len words (i + 1) m st' (by omega)
        (below_mono hw (by omega)) bst' lst').weaken ?_
      intro o n4 _ _ ⟨l4, bo, lo, vo⟩
      exact ⟨by omega, bo, lo, by rw [vo, hst'_eq, hmix_eq, vblk]⟩

theorem bwp_sponge (hp : MlDsaBook.IsPerm sponge) (domain : Nat) (parts : List Part)
    (hparts : ∀ p ∈ parts, Below p.2 n) :
    SemBWP mem sponge CallOk V g gVal n es (SbpfEvidence.sponge domain parts)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 7 ∧
        vs V o = spongeSpec domain (parts.map fun p => (p.1, vs V p.2))) := by
  unfold SbpfEvidence.sponge spongeSpec k
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 domain))).step ?_
  intro domW n1 _ _ ⟨l1, hdom, _, vdom⟩
  refine (bwp_pack (parts ++ [(1, [domW])]) ?_).step ?_
  · intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact below_mono (hparts p hp') (by omega)
    · rcases List.mem_singleton.1 hp' with rfl
      intro w hw; rcases List.mem_singleton.1 hw with rfl; exact hdom
  intro ⟨len, packed⟩ n2 _ _ ⟨l2, bpack, vpack⟩
  dsimp only at bpack vpack
  have hmap : (parts ++ [(1, [domW])]).map (fun p : Part => (p.1, vs V p.2)) =
      (parts.map fun p : Part => (p.1, vs V p.2)) ++ [(1, [BitVec.ofNat 64 domain])] := by
    simp [vs, vdom]
  rw [hmap] at vpack
  have hlenEq : len = (packSpec ((parts.map fun p : Part => (p.1, vs V p.2)) ++ [(1, [BitVec.ofNat 64 domain])])).1 :=
    congrArg Prod.fst vpack
  have hpackEq : vs V packed = (packSpec ((parts.map fun p : Part => (p.1, vs V p.2)) ++ [(1, [BitVec.ofNat 64 domain])])).2 :=
    congrArg Prod.snd vpack
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro z n3 _ _ ⟨l3, hz, _, vz⟩
  refine (bwp_absorbBlocks hp vz domain len packed 0 ((len + 135) / 136) (List.replicate 25 z)
    hz (below_mono bpack (by omega))
    (fun w hw => by rw [(List.mem_replicate.1 hw).2]; exact hz) (by simp)).step ?_
  intro st n4 _ _ ⟨l4, bst, lst, vst⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 65535))).step ?_
  intro mask n5 _ _ ⟨l5, hmask, _, vmask⟩
  have h6 : (st.getD 6 z).id < n5 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : st[6]? with
    | none => dsimp only [Option.getD]; omega
    | some w => exact Nat.lt_of_lt_of_le (bst w (List.mem_of_getElem? h)) (by omega)
  refine (SemBWP.of_semWP (wp_andW h6 hmask)).step ?_
  intro lastW n6 _ _ ⟨l6, hlast, _, vlast⟩
  refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lst], ?_⟩
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (bst w (List.mem_of_mem_take hw)) (by omega)
    · rcases List.mem_singleton.1 hw with rfl; exact hlast
  · have hvs : vs V (st.take 6 ++ [lastW]) = (vs V st).take 6 ++ [(vs V st).getD 6 0#64 &&& 65535#64] := by
      simp only [vs, List.map_append, List.map_take, List.map_cons, List.map_nil, vlast, vmask, vs_getD V vz]
    rw [hvs, vst, hlenEq, hpackEq]
    simp only [vs, List.map_replicate, vz]

theorem bwp_frameParts : ∀ (parts : List Part) {n : Nat} {es : ESt}, (∀ p ∈ parts, Below p.2 n) →
    SemBWP mem sponge CallOk V g gVal n es (frameParts parts)
      (fun o n' _ => n ≤ n' ∧ (∀ p ∈ o, Below p.2 n') ∧
        o.map (fun p => (p.1, vs V p.2)) = framePartsSpec (parts.map fun p => (p.1, vs V p.2)))
  | [], _, _, _ => by unfold frameParts framePartsSpec; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | p :: ps, n, es, hps => by
    unfold frameParts framePartsSpec k
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 p.1))).step ?_
    intro lw n1 _ _ ⟨l1, hlw, _, vlw⟩
    refine (bwp_frameParts ps (fun q hq => below_mono (hps q (List.mem_cons_of_mem _ hq)) (by omega))).step ?_
    intro r n2 _ _ ⟨l2, br, vr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · intro w hw; rcases List.mem_singleton.1 hw with rfl; omega
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact below_mono (hps q List.mem_cons_self) (by omega)
        · exact br q hq
    · show (8, [V lw.id]) :: (p.1, vs V p.2) :: r.map (fun x : Part => (x.1, vs V x.2)) = _
      rw [vlw, vr]; rfl

theorem bwp_framed (hp : MlDsaBook.IsPerm sponge) (label : String) (parts : List Part)
    (hparts : ∀ p ∈ parts, Below p.2 n) :
    SemBWP mem sponge CallOk V g gVal n es (framed label parts)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 7 ∧
        vs V o = framedSpec label (parts.map fun p => (p.1, vs V p.2))) := by
  unfold framed framedSpec
  refine (bwp_literal label).step ?_
  intro lit n1 _ _ ⟨l1, blit, hlit1, hlit2⟩
  refine (bwp_frameParts (lit :: parts) ?_).step ?_
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact blit
    · exact below_mono (hparts q hq) l1
  intro msg n2 _ _ ⟨l2, bmsg, vmsg⟩
  refine (bwp_sponge hp 31 msg bmsg).weaken ?_
  intro o n3 _ _ ⟨l3, bo, lo, vo⟩
  refine ⟨by omega, bo, lo, ?_⟩
  rw [vo, vmsg]
  have hlit : (lit.1, vs V lit.2) = literalWords label := Prod.ext hlit1 hlit2
  simp [hlit]

private theorem agree_at_rules {V : Nat → Word} {es es' : ESt} {k : Nat}
    (h : es.Extends es') (ha : Agree V es') (hk : k < es.vals.length) :
    es.v k = V k := by
  obtain ⟨x, e⟩ := h
  have := ha k (by rw [e, List.length_append]; omega)
  rw [this]; unfold ESt.v
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem bwp_permW_logged (hp : MlDsaBook.IsPerm sponge) {st : List (W .u64)}
    (hs : Below st n) (len : st.length = 25) :
    SemBWP mem sponge CallOk V g gVal n es (MlDsaBook.permW st)
      (fun o n' _ => n < n' ∧ Below o n' ∧ o.length = 25 ∧
        vs V o = p12List (vs V st) ∧ sponge (vs V st ++ p12List (vs V st))) := ⟨by
  intro hlen _ _ hAg _ hLog
  dsimp only [runSem, MlDsaBook.permW] at hAg hLog ⊢
  let es' := estep es (.hashAl (st.map W.id) 25)
  change Agree V es' at hAg
  change ∀ qr ∈ es'.log, _ at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.hashAl (st.map W.id) 25) rfl).2
  have hlen' : es'.vals.length = n + 25 := by
    rw [(estep_vals_len_and_extends es (.hashAl (st.map W.id) 25) rfl).1, hlen]; rfl
  have hins : (st.map W.id).map es.v = vs V st := by
    rw [List.map_map]
    exact List.map_congr_left fun w hw => agree_at_rules hext hAg (by rw [hlen]; exact hs w hw)
  have hq : (Query.hash ((st.map W.id).map es.v) 25, es.reply) ∈ es'.log :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨rl, hsp⟩ := (hLog _ hq).1
  rw [hins] at hsp
  have hrep : es.reply = p12List (vs V st) :=
    bookIsPerm_of_mlDsa hp (vs V st) es.reply (by simp [vs, len]) rl hsp
  have hget : ∀ k, k < 25 → V (n + k) = es.reply.getD k 0#64 := fun k hk => by
    rw [hAg (n + k) (by omega)]
    simp only [es', estep, hashAlOp, ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    simp [hk]
  refine ⟨by show n < n + 25; omega, ?_, ?_, ?_, hrep ▸ hsp⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have := List.mem_range.1 hi
    show n + i < n + 25; omega
  · show ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).length = 25
    simp
  · rw [← hrep]
    change vs V ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)) = es.reply
    refine List.ext_getElem (by simp [vs, rl]) fun i hi _ => ?_
    have hi25 : i < 25 := by simp [vs] at hi; exact hi
    simp only [vs, List.getElem_map, List.getElem_range]
    rw [hget i hi25]
    simp [List.getD_eq_getElem?_getD, hi25, rl]⟩

theorem bwp_absorbBlocks_logged (hp : MlDsaBook.IsPerm sponge) {z : Wire} (hzV : V z.id = 0#64)
    (domain len : Nat) (hdom : domain ≠ 1) (words : Words) :
    ∀ (i m : Nat) (st : Words) {n : Nat} {es : ESt}, z.id < n → Below words n → Below st n → st.length = 25 →
      SemBWP mem sponge CallOk V g gVal n es (absorbBlocks domain len z words i m st)
        (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 25 ∧
          vs V o = absorbSpec domain len (vs V words) i m (vs V st) ∧
          ∀ s ∈ absorbStates domain len (vs V words) i m (vs V st),
            s.length = 25 ∧ sponge (s ++ p12List s))
  | _, 0, st, _, _, _, _, hst, hlen => by
    unfold absorbBlocks absorbSpec absorbStates
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hst, hlen, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | i, m + 1, st, n, es, hz, hw, hst, hlen => by
    unfold absorbBlocks absorbSpec absorbStates
    have hdF : (domain == 1) = false := beq_false_of_ne hdom
    simp only [hdF, Bool.false_eq_true, ↓reduceIte]
    refine (bwp_mkBlock hzV words (17 * i) ((i + 1) * 136 ≥ len) 0 17 hz hw).step ?_
    intro blk n1 _ _ ⟨l1, bblk, lblk, vblk⟩
    refine (bwp_xorL blk st bblk (below_mono hst l1) (by omega)).step ?_
    intro mix n2 _ _ ⟨l2, bmix, lmix, vmix⟩
    have hmix_eq : vs V mix = xorListSpec (vs V blk) (vs V st) := by
      refine List.ext_getElem (by rw [vs, List.length_map, lmix, xorListSpec_len _ _ (by simp [vs, lblk, hlen]), vs, List.length_map]) fun k hk _ => ?_
      have h1 : (vs V mix).getD k 0#64 = (vs V mix)[k] := by simp [List.getD_eq_getElem?_getD, hk]
      have h2 : (xorListSpec (vs V blk) (vs V st)).getD k 0#64 = (xorListSpec (vs V blk) (vs V st))[k] := by
        have hk' : k < (xorListSpec (vs V blk) (vs V st)).length := by
          rw [xorListSpec_len _ _ (by simp [vs, lblk, hlen]), vs, List.length_map]; rw [vs, List.length_map, lmix] at hk; exact hk
        simp [List.getD_eq_getElem?_getD, hk']
      rw [← h1, ← h2, vmix k, xorListSpec_getD _ _ k (by simp [vs, lblk, hlen])]
    refine (bwp_permW_logged hp bmix (by omega)).step ?_
    intro st' n3 _ _ ⟨l3, bst', lst', vst', hsp⟩
    refine (bwp_absorbBlocks_logged hp hzV domain len hdom words (i + 1) m st' (by omega)
      (below_mono hw (by omega)) bst' lst').weaken ?_
    intro o n4 _ _ ⟨l4, bo, lo, vo, hqs⟩
    refine ⟨by omega, bo, lo, by rw [vo, vst', hmix_eq, vblk], fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [← vblk, ← hmix_eq]; exact ⟨by simp [vs, lmix, hlen], hsp⟩
    · rw [← vblk, ← hmix_eq, ← vst'] at hs; exact hqs s hs

theorem bwp_sponge_logged (hp : MlDsaBook.IsPerm sponge) (domain : Nat) (hdom : domain ≠ 1) (parts : List Part)
    (hparts : ∀ p ∈ parts, Below p.2 n) :
    SemBWP mem sponge CallOk V g gVal n es (SbpfEvidence.sponge domain parts)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 7 ∧
        vs V o = spongeSpec domain (parts.map fun p => (p.1, vs V p.2)) ∧
        ∀ s ∈ spongeStates domain (parts.map fun p => (p.1, vs V p.2)),
          s.length = 25 ∧ sponge (s ++ p12List s)) := by
  unfold SbpfEvidence.sponge spongeSpec spongeStates k
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 domain))).step ?_
  intro domW n1 _ _ ⟨l1, hdomW, _, vdom⟩
  refine (bwp_pack (parts ++ [(1, [domW])]) ?_).step ?_
  · intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact below_mono (hparts p hp') (by omega)
    · rcases List.mem_singleton.1 hp' with rfl
      intro w hw; rcases List.mem_singleton.1 hw with rfl; exact hdomW
  intro ⟨len, packed⟩ n2 _ _ ⟨l2, bpack, vpack⟩
  dsimp only at bpack vpack
  have hmap : (parts ++ [(1, [domW])]).map (fun p : Part => (p.1, vs V p.2)) =
      (parts.map fun p : Part => (p.1, vs V p.2)) ++ [(1, [BitVec.ofNat 64 domain])] := by
    simp [vs, vdom]
  rw [hmap] at vpack
  have hlenEq : len = (packSpec ((parts.map fun p : Part => (p.1, vs V p.2)) ++ [(1, [BitVec.ofNat 64 domain])])).1 :=
    congrArg Prod.fst vpack
  have hpackEq : vs V packed = (packSpec ((parts.map fun p : Part => (p.1, vs V p.2)) ++ [(1, [BitVec.ofNat 64 domain])])).2 :=
    congrArg Prod.snd vpack
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro z n3 _ _ ⟨l3, hz, _, vz⟩
  refine (bwp_absorbBlocks_logged hp vz domain len hdom packed 0 ((len + 135) / 136) (List.replicate 25 z)
    hz (below_mono bpack (by omega))
    (fun w hw => by rw [(List.mem_replicate.1 hw).2]; exact hz) (by simp)).step ?_
  intro st n4 _ _ ⟨l4, bst, lst, vst, hqs⟩
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 65535))).step ?_
  intro mask n5 _ _ ⟨l5, hmask, _, vmask⟩
  have h6 : (st.getD 6 z).id < n5 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : st[6]? with
    | none => dsimp only [Option.getD]; omega
    | some w => exact Nat.lt_of_lt_of_le (bst w (List.mem_of_getElem? h)) (by omega)
  refine (SemBWP.of_semWP (wp_andW h6 hmask)).step ?_
  intro lastW n6 _ _ ⟨l6, hlast, _, vlast⟩
  refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lst], ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (bst w (List.mem_of_mem_take hw)) (by omega)
    · rcases List.mem_singleton.1 hw with rfl; exact hlast
  · have hvs : vs V (st.take 6 ++ [lastW]) = (vs V st).take 6 ++ [(vs V st).getD 6 0#64 &&& 65535#64] := by
      simp only [vs, List.map_append, List.map_take, List.map_cons, List.map_nil, vlast, vmask, vs_getD V vz]
    rw [hvs, vst, hlenEq, hpackEq]
    simp only [vs, List.map_replicate, vz]
  · rw [← vpack]
    simpa only [vs, List.map_replicate, vz] using hqs

theorem bwp_framed_logged (hp : MlDsaBook.IsPerm sponge) (label : String) (parts : List Part)
    (hparts : ∀ p ∈ parts, Below p.2 n) :
    SemBWP mem sponge CallOk V g gVal n es (framed label parts)
      (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 7 ∧
        vs V o = framedSpec label (parts.map fun p => (p.1, vs V p.2)) ∧
        ∀ s ∈ framedStates label (parts.map fun p => (p.1, vs V p.2)),
          s.length = 25 ∧ sponge (s ++ p12List s)) := by
  unfold framed framedSpec framedStates
  refine (bwp_literal label).step ?_
  intro lit n1 _ _ ⟨l1, blit, hlit1, hlit2⟩
  refine (bwp_frameParts (lit :: parts) ?_).step ?_
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact blit
    · exact below_mono (hparts q hq) l1
  intro msg n2 _ _ ⟨l2, bmsg, vmsg⟩
  refine (bwp_sponge_logged hp 31 (by decide) msg bmsg).weaken ?_
  intro o n3 _ _ ⟨l3, bo, lo, vo, hqs⟩
  refine ⟨by omega, bo, lo, ?_, ?_⟩
  · rw [vo, vmsg]
    have hlit : (lit.1, vs V lit.2) = literalWords label := Prod.ext hlit1 hlit2
    simp [hlit]
  · rw [vmsg] at hqs
    have hlit : (lit.1, vs V lit.2) = literalWords label := Prod.ext hlit1 hlit2
    simpa [hlit] using hqs

theorem bwp_inputIndexGo {pos : Wire} (hpos : pos.id < n) :
    ∀ (j : Nat) (gaps : List Nat) (off : Wire) (pad : W .mask) {n' : Nat} {es' : ESt},
      n ≤ n' → off.id < n' → pad.id < n' →
      SemBWP mem sponge CallOk V g gVal n' es' (inputIndexGo pos j gaps off pad)
        (fun o n2 _ => n' ≤ n2 ∧ o.1.id < n2 ∧ o.2.id < n2 ∧
          (V o.1.id, (V o.2.id).getLsbD 0) = inputIndexGoSpec (V pos.id) j gaps (V off.id) ((V pad.id).getLsbD 0))
  | _, [], off, pad, n', es', le, hoff, hpad => by
    unfold inputIndexGo inputIndexGoSpec
    refine (SemBWP.of_semWP (wp_subW (by omega) hoff)).step ?_
    intro d n1 _ _ ⟨l1, hd, _, vd⟩
    exact .pure fun _ _ _ => ⟨by omega, hd, by dsimp only; omega, by simp [vd]⟩
  | j, whereAt :: rest, off, pad, n', es', le, hoff, hpad => by
    unfold inputIndexGo inputIndexGoSpec k
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (whereAt + 1280 * j)))).step ?_
    intro lo n1 _ _ ⟨l1, hlo, _, vlo⟩
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (whereAt + 1280 * (j + 1))))).step ?_
    intro hi n2 _ _ ⟨l2, hhi, _, vhi⟩
    refine (SemBWP.of_semWP (wp_leW hhi (by omega))).step ?_
    intro after n3 _ _ ⟨l3, haft, _, vaft⟩
    refine (SemBWP.of_semWP (wp_leW (by omega) (by omega))).step ?_
    intro g1 n4 _ _ ⟨l4, hg1, _, vg1⟩
    refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
    intro g2 n5 _ _ ⟨l5, hg2, _, vg2⟩
    refine (SemBWP.of_semWP (wp_andW (by omega) hg2)).step ?_
    intro g12 n6 _ _ ⟨l6, hg12, _, vg12⟩
    refine (SemBWP.of_semWP (wp_orW (by omega) hg12)).step ?_
    intro pad' n7 _ _ ⟨l7, hpad', _, vpad'⟩
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (1280 * (j + 1))))).step ?_
    intro c1280 n8 _ _ ⟨l8, hc, _, vc⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) hc (by omega))).step ?_
    intro off' n9 _ _ ⟨l9, hoff', _, voff'⟩
    refine (bwp_inputIndexGo hpos (j + 1) rest off' pad' (by omega) hoff' (by omega)).weaken ?_
    intro o n10 _ _ ⟨l10, ho1, ho2, vo⟩
    refine ⟨by omega, ho1, ho2, ?_⟩
    rw [vo, voff', vc, vaft, vhi, vpad', vg12, vg1, vg2, vlo, vhi]
    simp only [maskOf_getLsbD_zero, BitVec.getLsbD_or, BitVec.getLsbD_and]

theorem bwp_inputIndex {pos : Wire} (hpos : pos.id < n) (gaps : List Nat) :
    SemBWP mem sponge CallOk V g gVal n es (inputIndex pos gaps)
      (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
        (V o.1.id, (V o.2.id).getLsbD 0) = inputIndexSpec (V pos.id) gaps) := by
  unfold inputIndex inputIndexSpec k
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro z n1 _ _ ⟨l1, hz, _, vz⟩
  refine (SemBWP.of_semWP (wp_neZeroW hz)).step ?_
  intro nz n2 _ _ ⟨l2, hnz, _, vnz⟩
  refine (bwp_inputIndexGo hpos 0 gaps z nz (by omega) (by omega) hnz).weaken ?_
  intro o n3 _ _ ⟨l3, ho1, ho2, vo⟩
  refine ⟨by omega, ho1, ho2, ?_⟩
  rw [vo, vnz, vz]; simp [maskOf]

theorem bwp_smear : ∀ (ss : List UInt8) (v : Wire) {n : Nat} {es : ESt}, v.id < n →
    SemBWP mem sponge CallOk V g gVal n es (smear ss v)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = smearSpec ss (V v.id))
  | [], v, _, _, hv => by unfold smear smearSpec; exact .pure fun _ _ _ => ⟨Nat.le_refl _, hv, rfl⟩
  | s :: ss, v, n, es, hv => by
    unfold smear smearSpec
    refine (SemBWP.of_semWP (wp_shrW hv)).step ?_
    intro sh n1 _ _ ⟨l1, hsh, _, vsh⟩
    refine (SemBWP.of_semWP (wp_orW (by omega) hsh)).step ?_
    intro o1 n2 _ _ ⟨l2, ho1, _, vo1⟩
    refine (bwp_smear ss o1 ho1).weaken ?_
    intro o n3 _ _ ⟨l3, ho, vo⟩
    exact ⟨by omega, ho, by rw [vo, vo1, vsh]⟩

theorem bwp_leaves {x : Wire} (hx : x.id < n) (shift : UInt8) :
    SemBWP mem sponge CallOk V g gVal n es (leaves x shift)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = leavesSpec (V x.id) shift) := by
  unfold leaves leavesSpec k atCell
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro z n1 _ _ ⟨l1, hz, _, vz⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro iz n2 _ _ ⟨l2, hiz, _, viz⟩
  refine (SemBWP.of_semWP (wp_constW 1#64)).step ?_
  intro one n3 _ _ ⟨l3, hone, _, vone⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) hone)).step ?_
  intro xm1 n4 _ _ ⟨l4, hxm1, _, vxm1⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) hxm1)).step ?_
  intro m n5 _ _ ⟨l5, hm, _, vm⟩
  refine (SemBWP.of_semWP (wp_shrW hm)).step ?_
  intro v0 n6 _ _ ⟨l6, hv0, _, vv0⟩
  refine (bwp_smear [1, 2, 4, 8, 16, 32] v0 hv0).step ?_
  intro sm n7 _ _ ⟨l7, hsm, vsm⟩
  refine (SemBWP.of_semWP (wp_addKW hsm)).weaken ?_
  intro o n8 _ _ ⟨l8, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [vo, vsm, vv0, vm, viz, vz, vxm1, vone, maskOf_getLsbD_zero]
  by_cases h0 : V x.id = 0#64 <;> simp [h0]

theorem bwp_dictionary {dict i : Wire} (hd : dict.id < n) (hi : i.id < n) (gT : gVal = true) :
    SemBWP mem sponge CallOk V g gVal n es (dictionary dict i)
      (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n' ∧
        let atRow := V dict.id + (V i.id <<< 1)
        let last := (mem (atRow + 1#64)).1
        V o.1.id = (mem atRow).1 &&& ~~~7#64 ∧
        V o.2.1.id = (mem atRow).2 ∧
        V o.2.2.id = (mem (V dict.id + (last <<< 1))).2) := by
  unfold dictionary atCell
  refine (SemBWP.of_semWP (wp_shlW hi)).step ?_
  intro i2 n1 _ _ ⟨l1, hi2, _, vi2⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) hi2)).step ?_
  intro atRow n2 _ _ ⟨l2, hat, _, vat⟩
  refine (bwp_consReadW (p := atRow.toConsPtr) hat).step ?_
  intro ⟨tagged, old⟩ n3 _ _ ⟨l3, htag, hold, hr1, _⟩
  obtain ⟨vtag, vold⟩ := hr1 gT
  dsimp only at htag hold vtag vold ⊢
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro atRow1 n4 _ _ ⟨l4, hat1, _, vat1⟩
  refine (bwp_consReadW (p := atRow1.toConsPtr) hat1).step ?_
  intro ⟨last, _⟩ n5 _ _ ⟨l5, hlast, _, hr2, _⟩
  obtain ⟨vlast, _⟩ := hr2 gT
  dsimp only at hlast vlast ⊢
  refine (SemBWP.of_semWP (wp_shlW hlast)).step ?_
  intro l2w n6 _ _ ⟨l6, hl2w, _, vl2w⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) hl2w)).step ?_
  intro lastAt n7 _ _ ⟨l7, hlat, _, vlat⟩
  refine (bwp_consReadW (p := lastAt.toConsPtr) hlat).step ?_
  intro ⟨_, new⟩ n8 _ _ ⟨l8, _, hnew, hr3, _⟩
  obtain ⟨_, vnew⟩ := hr3 gT
  dsimp only at hnew vnew ⊢
  refine (SemBWP.of_semWP (wp_constW (~~~7#64))).step ?_
  intro m7 n9 _ _ ⟨l9, hm7, _, vm7⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hm7)).step ?_
  intro addr n10 _ _ ⟨l10, haddr, _, vaddr⟩
  refine .pure fun _ _ _ => ⟨by omega, haddr, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · rw [vaddr, vm7, vtag]; show (mem (V atRow.id)).1 &&& _ = _; rw [vat, vi2]; rfl
  · rw [vold]; show (mem (V atRow.id)).2 = _; rw [vat, vi2]; rfl
  · rw [vnew]; show (mem (V lastAt.id)).2 = _
    rw [vlat, vl2w, vlast]; show (mem (_ + ((mem (V atRow1.id)).1 <<< 1))).2 = _
    rw [vat1, vat, vi2]; rfl

theorem bwp_accountsGo {dense : Wire} (hd : dense.id < n) (muts : List Nat) (gT : gVal = true) :
    ∀ (i m : Nat) {n' : Nat} {es' : ESt}, n ≤ n' →
      SemBWP mem sponge CallOk V g gVal n' es' (accountsGo dense muts i m)
        (fun o n2 _ => n' ≤ n2 ∧ Below o.1 n2 ∧ Below o.2 n2 ∧
          o.1.length = m ∧ o.2.length = m ∧
          (∀ j < m, (vs V o.1).getD j 0#64 = (mem (V dense.id + BitVec.ofNat 64 (i + j))).1 ∧
                    (vs V o.2).getD j 0#64 = (mem (V dense.id + BitVec.ofNat 64 (i + j))).2 ∧
                    (¬ muts.contains (i + j) → (mem (V dense.id + BitVec.ofNat 64 (i + j))).1 =
                                               (mem (V dense.id + BitVec.ofNat 64 (i + j))).2)))
  | _, 0, _, _, _ => by
    unfold accountsGo
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, below_nil, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | i, m + 1, n', es', le => by
    unfold accountsGo atCell
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro ptr n1 _ _ ⟨l1, hptr, _, vptr⟩
    refine (bwp_consReadW (p := ptr.toConsPtr) hptr).step ?_
    intro ⟨a, b⟩ n2 _ _ ⟨l2, ha, hb, hr, _⟩
    obtain ⟨va, vb⟩ := hr gT
    dsimp only at ha hb va vb ⊢
    have hcell : V ptr.toConsPtr.id = V dense.id + BitVec.ofNat 64 i := vptr
    rw [hcell] at va vb
    by_cases hm : muts.contains i = true
    · simp only [hm, ↓reduceIte]
      refine (bwp_accountsGo hd muts gT (i + 1) m (by omega)).step ?_
      intro ⟨as, bs⟩ n3 _ _ ⟨l3, bas, bbs, las, lbs, hab⟩
      refine .pure fun _ _ _ => ⟨by omega, ?_, ?_, by simp [las], by simp [lbs], fun j hj => ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        · exact bas u hu
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        · exact bbs u hu
      · cases j with
        | zero => exact ⟨va, vb, fun hn => absurd hm hn⟩
        | succ j =>
          have h := hab j (by omega)
          simpa [vs, show i + (j + 1) = i + 1 + j by omega] using h
    · simp only [hm]
      refine (SemBWP.of_semWP (wp_requireEqW ha hb)).step ?_
      intro _ n3 _ _ ⟨l3, _, heq⟩
      have heq' : (mem (V dense.id + BitVec.ofNat 64 i)).1 = (mem (V dense.id + BitVec.ofNat 64 i)).2 := by
        rw [← va, ← vb]; exact heq gT
      refine (bwp_accountsGo hd muts gT (i + 1) m (by omega)).step ?_
      intro ⟨as, bs⟩ n4 _ _ ⟨l4, bas, bbs, las, lbs, hab⟩
      refine .pure fun _ _ _ => ⟨by omega, ?_, ?_, by simp [las], by simp [lbs], fun j hj => ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        · exact bas u hu
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        · exact bbs u hu
      · cases j with
        | zero => exact ⟨va, vb, fun _ => heq'⟩
        | succ j =>
          have h := hab j (by omega)
          simpa [vs, show i + (j + 1) = i + 1 + j by omega] using h

theorem bwp_apartList (gT : gVal = true) {key : DW} (hk : key.Lt n) :
    ∀ (others : List DW) {n' : Nat} {es' : ESt}, n ≤ n' → (∀ d ∈ others, d.Lt n') →
      SemBWP mem sponge CallOk V g gVal n' es' (apartList key others)
        (fun _ n2 _ => n' ≤ n2 ∧ ∀ d ∈ others, key.v V ≠ d.v V)
  | [], _, _, _, _ => by unfold apartList; exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | d :: ds, n', es', le, ho => by
    unfold apartList
    obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
    refine (apartM_bwp ⟨by omega, by omega, by omega, by omega⟩ (ho d List.mem_cons_self)).step ?_
    intro _ n1 _ _ ⟨l1, hne⟩
    refine (bwp_apartList gT ⟨hk1, hk2, hk3, hk4⟩ ds (by omega) (fun x hx => by
      obtain ⟨hx1, hx2, hx3, hx4⟩ := ho x (List.mem_cons_of_mem _ hx)
      exact ⟨by omega, by omega, by omega, by omega⟩)).weaken ?_
    intro _ n2 _ _ ⟨l2, hrest⟩
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hne gT
    · exact hrest x hx

theorem bwp_apartKeys (gT : gVal = true) (fixed : List DW) :
    ∀ (keys prev : List DW) {n : Nat} {es : ESt},
      (∀ d ∈ fixed, d.Lt n) → (∀ d ∈ keys, d.Lt n) → (∀ d ∈ prev, d.Lt n) →
      SemBWP mem sponge CallOk V g gVal n es (apartKeys fixed keys prev)
        (fun _ n' _ => n ≤ n' ∧
          (keys.map (DW.v V)).Nodup ∧
          (∀ k ∈ keys, ∀ f ∈ fixed, k.v V ≠ f.v V) ∧
          (∀ k ∈ keys, ∀ p ∈ prev, k.v V ≠ p.v V))
  | [], _, _, _, _, _, _ => by
    unfold apartKeys
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | key :: ks, prev, n, es, hf, hk, hp => by
    unfold apartKeys
    have hk0 : key.Lt n := hk key List.mem_cons_self
    refine (bwp_apartList gT hk0 (fixed ++ prev) (Nat.le_refl _) (fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact hf d hd
      · exact hp d hd)).step ?_
    intro _ n1 _ _ ⟨l1, hne⟩
    have lift : ∀ {l : List DW}, (∀ d ∈ l, d.Lt n) → ∀ d ∈ l, d.Lt n1 := fun h d hd =>
      let ⟨a, b, c, e⟩ := h d hd; ⟨by omega, by omega, by omega, by omega⟩
    refine (bwp_apartKeys gT fixed ks (prev ++ [key]) (lift hf)
      (lift fun d hd => hk d (List.mem_cons_of_mem _ hd))
      (fun d hd => by
        rcases List.mem_append.1 hd with hd | hd
        · exact lift hp d hd
        · rcases List.mem_singleton.1 hd with rfl; exact lift hk d List.mem_cons_self)).weaken ?_
    intro _ n2 _ _ ⟨l2, hnd, hkf, hkp⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      obtain ⟨k', hk', heq⟩ := List.mem_map.1 hmem
      exact hkp k' hk' key (List.mem_append_right _ List.mem_cons_self) heq
    · intro x hx f hfm
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hne f (List.mem_append_left _ hfm)
      · exact hkf x hx f hfm
    · intro x hx p hpm
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hne p (List.mem_append_right _ hpm)
      · exact hkp x hx p (List.mem_append_left _ hpm)

end BWP

#assert_std_axioms
  bookIsPerm_of_mlDsa leavesSpec_code leavesSpec_ro
  bwp_constList bwp_literal bwp_setXorW bwp_packWords bwp_packParts bwp_pack
  bwp_mkBlock bwp_absorbBlocks bwp_sponge bwp_frameParts bwp_framed
  bwp_permW_logged bwp_absorbBlocks_logged bwp_sponge_logged bwp_framed_logged
  bwp_inputIndexGo bwp_inputIndex bwp_smear bwp_leaves bwp_dictionary
  bwp_accountsGo bwp_apartList bwp_apartKeys

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

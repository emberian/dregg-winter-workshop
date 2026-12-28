-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumEntry

/-! # The decoded ML-DSA-87 verifier and all 18 region contracts

The signature contract binds the public key to its seat pin and checks the
decoded signature on the 408-byte message. The entry contract collects a
strict majority of distinct pinned seats and returns a digest of the message. -/

namespace PanZk.WitnessedCall.Quorum

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp w64 recAt readD hashD readD_bwp allocD_bwp hashD_bwp)
open PanZk.Bushel.PqSmartWallet (Bytes)
open PanZk.Bushel.PqQuorumWallet (dgB dgB_inj)
open Dsig.Emit.MlDsa (q gamma1 gamma2 dBits Poly tab tab_getD ntt nttUpTo_congr ntt_eq_imp
  useHint sumRange zModQ rejNttPoly shake256 shakePad shakeAbsorb shakeSqueeze shake
  readBits keccakF zeroState xorBytes stateByte chunks)

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 2. FIPS 204 ML-DSA-87 verification specification -/

def kRows87 : Nat := 8
def lCols87 : Nat := 7
def tau87 : Nat := 60
def beta87 : Nat := 120
def omega87 : Nat := 75
def ctildeBytes87 : Nat := 64
def pkLen87 : Nat := 2592

/-- Decoded FIPS 204 ML-DSA-87 signature `(c_tilde, z, h)`. -/
structure DecSig87 where
  ctilde : Bytes
  z : Nat → Nat → Int
  h : Nat → Nat → Bool

/-- Algorithm 8 step 9 for ML-DSA-87 (`k = 8, l = 7`). -/
def wApprox87 (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) : Poly :=
  let cHat := ntt c
  let zHat := (Array.range lCols87).map fun s => ntt (tab fun j => zModQ (z s j))
  let tHat := ntt (tab fun j => t1 r j * 2 ^ dBits % q)
  Dsig.Emit.MlDsa.invNtt <| tab <| wHatCoeffOf lCols87 aHat (fun s j => (zHat.getD s #[]).getD j 0)
    (fun j => cHat.getD j 0) (fun j => tHat.getD j 0) r

/-- Algorithm 28 `w1Encode` for ML-DSA-87 (`8 * 128 = 1024` bytes). -/
def w1Encode87 (w1 : Nat → Nat → Nat) : Bytes :=
  (List.range (kRows87 * 128)).map fun n =>
    UInt8.ofNat (w1 (n / 128) (2 * (n % 128)) + 16 * w1 (n / 128) (2 * (n % 128) + 1))

/-- `‖z‖_∞ < gamma1 - beta` for ML-DSA-87 (`l = 7, gamma1 = 2^19, beta = 120`). -/
def zNormOk87 (z : Nat → Nat → Int) : Bool :=
  (List.range lCols87).all fun s => (List.range 256).all fun j =>
    decide (-((gamma1 - beta87 : Nat) : Int) < z s j ∧ z s j < ((gamma1 - beta87 : Nat) : Int))

/-- Hint weight `∑_{r<8, j<256} h_{r,j}` (`≤ omega87 = 75`). -/
def hintWeight87 (h : Nat → Nat → Bool) : Nat :=
  sumRange kRows87 fun r => sumRange 256 fun j => if h r j then 1 else 0

/-- `w1' = UseHint(h, w'_approx)` for ML-DSA-87 (`8` rows). -/
def w1Of87 (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : Array Poly :=
  (Array.range kRows87).map fun r =>
    let w := wApprox87 aHat t1 c z r
    tab fun j => useHint (h r j) (w.getD j 0)

/-- Algorithm 8 steps 8 to 13 for ML-DSA-87 on decoded inputs. -/
def verifyDecoded87 (blocks : Nat) (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (mu : Bytes) (ctilde : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : Bool :=
  match sampleInBallOf tau87 blocks ctilde with
  | none => false
  | some c =>
    let w1 := w1Of87 aHat t1 c z h
    zNormOk87 z && decide (hintWeight87 h ≤ omega87) &&
      (ctilde.length == ctildeBytes87 &&
        shake256 (mu ++ w1Encode87 fun r j => (w1.getD r #[]).getD j 0) ctildeBytes87 == ctilde)

/-- `t1` unpacked from a 2,592-byte ML-DSA-87 public key (`rho[32] ‖ t1[8 × 320]`). -/
def pkT1_87 (pk : Bytes) (r j : Nat) : Nat :=
  Dsig.Emit.MlDsa.pkT1 pk r j

/-- Full FIPS 204 ML-DSA-87 verification of a decoded signature `σ` under public key `pk` on
formatted message `mPrime` (`0x00 ‖ len(ctx) ‖ ctx ‖ msg`). The argument `2` bounds the
SHAKE256 blocks supplied to SampleInBall by this book. -/
def mldsa87Decoded (pk mPrime : Bytes) (σ : DecSig87) : Prop :=
  pk.length = pkLen87 ∧
  ∃ aHat, expandAOf kRows87 lCols87 (pk.take 32) = some aHat ∧
    verifyDecoded87 2 aHat (pkT1_87 pk) (shake256 (shake256 pk 64 ++ mPrime) 64) σ.ctilde σ.z σ.h = true

/-! ## 3. Region 17 (`copies`) -/

def copiesC : RegionContract := fun mem p n _ _ =>
  n ≠ 0#64 → ∀ i, i < 18 * n.toNat → wd mem p i = wd mem (p + 170#64) i

theorem copies_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁₇ : K 17 = copiesC) :
    RegionSatisfiesContract book sponge K (SemM.regionC 17 "copies" 1 0 copies) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ e0 e1 _
  rw [h₁₇]
  unfold copies
  mstep p hp
  mstep n hn
  refine (bwp_cellsW (by widx) 9 0 (Nat.le_refl _)).step ?_
  intro a _ _ _ ⟨_, ba, la, ha⟩
  refine (bwp_cellsW (by widx) 9 170 (Nat.le_refl _)).step ?_
  intro b _ _ _ ⟨_, bb, lb, hb⟩
  refine (bwp_sameL rfl a b (Below.mono' ba (by omega)) bb).step ?_
  intro _ _ _ _ ⟨_, hsame⟩
  mstep q hq
  mstep zero h0
  mstep one h1
  mstep left hleft
  mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) below_nil rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have eleft : V left.id = a1 - 1#64 := by rw [hleft, en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz eleft
  intro i hi
  by_cases h18 : i < 18
  · have hs := hsame i (by omega) (by omega)
    rw [ha i h18, hb i h18, ep] at hs
    simp only [Nat.mul_zero, Nat.zero_add] at hs
    rw [show (170#64 : Word) = w64 170 from rfl, wd_shift]
    exact hs
  · have hne0 : V left.id ≠ 0#64 := by intro hz; have := hz_iff.1 hz; omega
    have hmT : (V more.id).getLsbD 0 = true := by
      rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr17 : (17#64 : Word).toNat = 17 := rfl
    rw [hr17, h₁₇] at hrec
    dsimp only at hrec
    have h2 := hrec hne0 (i - 18) (by omega)
    rw [hq, ep, show (9#64 : Word) = w64 9 from rfl, wd_shift,
      BitVec.add_assoc, BitVec.add_comm (w64 9), ← BitVec.add_assoc, wd_shift] at h2
    simpa only [show 2 * 9 + (i - 18) = i by omega] using h2

/-! ## 4. Region 16 (`sig87`) -/

/-- The decoded ML-DSA-87 signature read from the signature arena at `b`. -/
def signatureAt87 (mem : Heap) (b : Word) : DecSig87 where
  ctilde := arrBytes mem (b + w64 (out + 52 * 11)) 64
  z := fun s j =>
    let v := (polyVal mem (b + w64 (poly + 1152 * s)) j).toNat
    (v : Int) - (q : Int)
  h := fun r j => (polyVal mem (b + w64 (hints + 128 * r)) j).getLsbD 0

def sig87C : RegionContract := fun mem b roots cs _ =>
  RootsOk mem roots →
    let pk := arrBytes mem b pkLen87
    let mPrime := arrBytes mem (roots + 128#64) 408
    dgB (sha3_256 pk) = ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩ ∧
    mldsa87Decoded pk mPrime (signatureAt87 mem b)

/-- Contract table for `Quorum.book` (`18` regions). -/
def quorumContracts (H : Comp) (_Q : Asked) : Nat → RegionContract
  | 0 => fun mem n t _ ret =>
      1 ≤ t.toNat ∧ t.toNat ≤ n.toNat ∧ n.toNat ≤ 4 ∧ n.toNat < 2 * t.toNat ∧
      RootsOk mem 0#64 ∧
      (∀ i, i < n.toNat → ∀ j, j < i →
        arrBytes mem (154#64 + w64 (2 * i)) 32 ≠ arrBytes mem (154#64 + w64 (2 * j)) 32) ∧
      (∃ signers : List Nat, signers.Nodup ∧ t.toNat ≤ signers.length ∧
        ∀ i ∈ signers, i < n.toNat ∧
          ∃ pk σ, pk.length = pkLen87 ∧
            sha3_256 pk = arrBytes mem (154#64 + w64 (2 * i)) 32 ∧
            mldsa87Decoded pk (arrBytes mem 128#64 408) σ) ∧
      keccak256 (asciiBytes "pqtlsn/seat-keys" ++
        ((List.range n.toNat).map fun i => arrBytes mem (154#64 + w64 (2 * i)) 32).flatten) =
        ((arrBytes mem 128#64 408).drop 275).take 32 ∧
      (arrBytes mem 128#64 408).take 39 =
        [0, 19] ++ asciiBytes "pqtlsn/statement/v2" ++ asciiBytes "pqtlsn/statement" ++ [2, 1] ∧
      ((wd mem 128#64 14).toNat >>> 8) % 2 ^ 16 = 0x1303 ∧
      ((wd mem 128#64 42).toNat >>> 24) % 256 = 1 ∧
      ((wd mem 128#64 42).toNat >>> 32) % 256 ≤ n.toNat ∧
      (let sp := ((wd mem 128#64 42).toNat >>> 40) % 256; sp ≤ 2 ∨ sp = 5 ∨ sp = 6) ∧
      ((wd mem 128#64 42).toNat >>> 48) % 256 = n.toNat ∧
      (wd mem 128#64 42).toNat >>> 56 = t.toNat ∧
      wd mem 128#64 51 = 0#64 ∧
      recAt mem ret = (List.range 13).foldl
        (fun acc i => H acc ⟨wd mem 128#64 (4 * i), wd mem 128#64 (4 * i + 1),
          wd mem 128#64 (4 * i + 2), wd mem 128#64 (4 * i + 3)⟩)
        ⟨n, t, 0#64, 0#64⟩
  | 1 => spongeC
  | 2 => zetaC
  | 3 => nttC
  | 4 => nttsC_of 17 7856250 1048335
  | 5 => rangeC_of 7856250 1048335
  | 6 => chalC
  | 7 => unpackC
  | 8 => fieldC
  | 9 => expandC_of 8 7
  | 10 => blockC
  | 11 => rejectC
  | 12 => ballC_of 60
  | 13 => hintC
  | 14 => rowC_of 8 7 9216#64 896
  | 15 => multC_of 7 9216#64
  | 16 => sig87C
  | 17 => copiesC
  | _ => fun _ _ _ _ _ => True

#assert_std_axioms copies_region
end PanZk.WitnessedCall.Quorum

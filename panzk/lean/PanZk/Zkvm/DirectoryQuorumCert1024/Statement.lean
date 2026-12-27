-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Concrete
import PanZk.Zkvm.DirectoryQuorumCert1024.Regions
import PanZk.Zkvm.MlDsaBook.Rules

/-!
# The key and the signature a certificate's arena holds, and the contract of region 30

`vkAt mem b` and `sigAt mem b` read the key and the signature out of the arena whose first cell is `b`,
by the places `Regions` gives them: `rho`, `beta²` and `b̂` out of what the key's digest is the hash of,
`pool` and `ctr` out of what the challenge is the hash of, the challenge's seed where the sponge left it,
`z` and `z'` out of their places among the polynomials.

`CertOk mem b dig msg`: the key in the arena has the digest `dig`, and the signature in the arena is
accepted for it and the message `msg` (`QuorumCert.Accepts` at the certificate's scheme `certX`).
`sigC` is `CertOk` for the digest and the message that region 30 carries. `SigFacts` proves region 30
against `SigFacts` and `Sound` reads `SigFacts` as `sigC` (`sigFacts_sound`, `sig_region_sound`).
-/

namespace PanZk.Zkvm.QuorumCertBook

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.MlDsaBook (wd)
open PanZk.Zkvm.QuorumCert (Vk Sig Accepts certX)

set_option autoImplicit false

/-- The `n` words in order from the cell `p`. -/
def seqAt (mem : Heap) (p : Word) (n : Nat) : List Nat :=
  (List.range n).map fun k => (wd mem p k).toNat

/-- The 256 coefficients of a polynomial laid as a transform is: the cell `i` holds the coefficients
`i` and `i + 128`. -/
def polyAt (mem : Heap) (p : Word) : List Nat :=
  (List.range 256).map fun j =>
    (if j < 128 then wd mem p (2 * j) else wd mem p (2 * (j - 128) + 1)).toNat

/-- The key in the arena at `b`. -/
def vkAt (mem : Heap) (b : Word) : Vk where
  rho := seqAt mem (b + w64 (aVk + 1)) 4
  beta2 := (wd mem (b + w64 aVk) 6).toNat + 2 ^ 64 * (wd mem (b + w64 aVk) 7).toNat
  b := (List.range 11).map fun r => seqAt mem (b + w64 (aVk + 4 + 128 * r)) 256

/-- The signature in the arena at `b`. -/
def sigAt (mem : Heap) (b : Word) : Sig where
  pool := (wd mem (b + w64 aCh) 6).toNat
  ctr := (wd mem (b + w64 aCh) 7).toNat
  ctilde := seqAt mem (b + w64 (aOutCh + 1826)) 4
  z := (List.range 11).map fun s => polyAt mem (b + w64 (aPoly + 1280 * s))
  z' := (List.range 11).map fun r => polyAt mem (b + w64 (aPoly + 1280 * (11 + r)))

/-- **The certificate in the arena at `b` is a signature of `msg` by the key whose digest is `dig`.** -/
def CertOk (mem : Heap) (b : Word) (dig msg : List Nat) : Prop :=
  certX.vkDigest (vkAt mem b).rho (vkAt mem b).beta2 (vkAt mem b).b = dig ∧
    Accepts certX (vkAt mem b) msg (sigAt mem b)

/-- The contract of region 30: `CertOk` for the digest and the message it carries, four words each. -/
def sigC : RegionContract := fun mem b _ cs _ =>
  CertOk mem b ((cs.take 4).map BitVec.toNat) (((cs.drop 4).take 4).map BitVec.toNat)

/-- What is read has the shapes `Accepts` asks of a key and a signature. -/
theorem shapes_at (mem : Heap) (b : Word) :
    (vkAt mem b).rho.length = 4 ∧ (vkAt mem b).b.length = 11 ∧ (sigAt mem b).ctilde.length = 4 ∧
      (sigAt mem b).z.length = 11 ∧ (sigAt mem b).z'.length = 11 :=
  ⟨by simp [vkAt, seqAt], by simp [vkAt], by simp [sigAt, seqAt], by simp [sigAt], by simp [sigAt]⟩

end PanZk.Zkvm.QuorumCertBook

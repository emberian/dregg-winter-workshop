-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

/-- Zero outside the four words. The preceding word contributes only its
high bytes to the spill. In particular an aligned key has no spill. -/
def keyPart (key : Dg) (i : Word) : Word :=
  if i = 0#64 then key.a else if i = 1#64 then key.b else
    if i = 2#64 then key.c else if i = 3#64 then key.d else 0#64

def tailWord (mem : Heap) (msg dataAt len : Word) (key : Dg) (j : Word) : Word :=
  let off := j <<< 3
  let x := eightAtSpec mem msg (dataAt + off)
  let data := if off.toNat < len.toNat then
    if (off + 8#64).toNat ≤ len.toNat then x else x &&& (byteShlSpec 1#64 len - 1#64)
    else 0#64
  let nth := j - (len >>> 3)
  data ^^^ (byteShlSpec (keyPart key nth) len ^^^
    byteShrSpec (keyPart key (nth - 1#64) >>> 8) (~~~len))

def TailOk (mem : Heap) (j msg : Word) (cs : List Word) (ret : Word) : Prop :=
  let out := cs.getD 0 0#64
  let dataAt := cs.getD 1 0#64
  let len := cs.getD 2 0#64
  let key := dgAt cs 3
  ret = 0#64 ∧
    (len.toNat < 2^32 → ∀ k : Word, j.toNat ≤ k.toNat → 8 * k.toNat < len.toNat + 32 →
      (mem (out + k)).1 = tailWord mem msg dataAt len key k)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

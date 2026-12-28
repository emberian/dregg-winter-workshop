-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Program
import PanZk.Zkvm.DirectoryWebAttestedChild.Statement
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.PublicHttpsRecords

import PanZk.Zkvm.PublicHttpsResponse

/-! # The shared HTTPS calls made by the directory entry

A successful child call retains the exact arguments, carry and return. The
record call additionally gives the shared record contract. In particular,
success of the tree and parser calls alone is not a proof of strict JSON
selection or of the equality of the signed and opened record lists. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp)
set_option autoImplicit false

def ranAt (sp : SpongeRel) (i : Word) : RegionContract := fun mem a b cs ret =>
  ∃ f f', BookSem directoryWebChildBook mem sp ⟨i, a, b, f, ret, f', 0#64, cs⟩

def recordRun (H : Comp) (sp : SpongeRel) : RegionContract := fun mem a b cs ret =>
  PublicHttps.recordAtC H mem a b cs ret ∧ ranAt sp 19#64 mem a b cs ret

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

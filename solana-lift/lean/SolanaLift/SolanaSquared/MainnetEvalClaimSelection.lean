-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveHistory
import SolanaLift.SolanaSquared.MainnetEvalCreditSite

/-! # Reading the handler and SPL program from the archived account walk -/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean

set_option autoImplicit false

variable {r : Past_} {g m : GuestMem} {c op D l : Nat} {A L : Nat → Nat}

/-- A completed account walk supplies the opcode byte. Neither default in
the archive reader can choose the instruction of a successful walk. -/
theorem walked_opcode (walk : Walks r.runtime r.input g) :
    WalkedOpcode r (opcode r) := by
  obtain ⟨n, u, tag, eval, byte, _, _⟩ := walk
  refine ⟨n, u, eval, ?_⟩
  rw [opcode, page_eq (r := r) eval, byte, Option.getD_some, UInt64.ofNat_toNat]

/-- The classic-token branch of the credit theorem can be selected by the
Solana program key at index six on the pre-dispatch page. This check is
independent of the transfer result and of the destination's balance. -/
theorem classic_iff_program_key (flat : Flat r.input) (walk : Walks r.runtime r.input g)
    (b : Began r.input g c A L D l) (tag : wd g tagAt = some (.ofNat op))
    (run : Dispatched r.runtime g m op) (present : 6 < c) :
    Credit.Classic g A ↔ Ran.keyOfDg (key r 6) = Svm.Pubkey.tokenProgram := by
  rw [(read_page flat walk b tag run).2 6 present]
  change keyOf_ g A 6 = Ran.dgK Svm.Pubkey.tokenProgram ↔ _
  constructor
  · intro h
    rw [h, Ran.keyOf_dgK]
  · intro h
    rw [← h, Ran.dgK_keyOf]

#assert_std_axioms walked_opcode classic_iff_program_key

end SolanaLift.SolanaSquared.Whole.Archive

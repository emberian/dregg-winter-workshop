import PanZk.Zkvm.SemVmTabTurnSound
import PanZk.Zkvm.SemVmTabBatchSound
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Facts
import PanZk.Zkvm.ProofFission.Sound
import PanZk.Zkvm.ProofFission.ClmmSound
import PanZk.Zkvm.ProofFission.OrderbookSound
import PanZk.Zkvm.ProofFission.OrderbookBound
import PanZk.Zkvm.ProofFission.OrderbookShared
import PanZk.Zkvm.BoundLegBook
import PanZk.Zkvm.ProofFission.CpmmLp
import PanZk.Zkvm.SamasikaBook.Sound
import PanZk.Zkvm.SamasikaBook.SpanSound
import PanZk.Zkvm.SamasikaBook.Vectors
import PanZk.Zkvm.Samasika.KeyBlocks

/-! `panzk-semstate-emit OUT_DIR`: the SemVM state books (`SVS1`: a book with its plain and
oblivious state entries) that `panzk-zkvm` embeds, and `state_book_digests.txt`, one line per
book: its file name and the digest that names it in a statement.

* `tab_turn.semstate`: one Bushel tab escrow call (`PanZk.Zkvm.SemVmTabTurn.tabTurnStateBook`).
* `tab_batch.semstate`: `n` calls under one context (`PanZk.Zkvm.SemVmTabBatch.tabBatchStateBook`).
* `solana_squared_step.semstate`: a batch of a SolanaSquared ledger (`PanZk.Zkvm.SolanaSquared.Book.stepStateBook`).
* `solana_squared_closed_step.semstate`: the same, and the checks of what it claims (`PanZk.Zkvm.SolanaSquared.Book.closedStateBook`).
* `solana_squared_custody.semstate`: a closed batch and the statement that the seven-instruction vault settles it by (`PanZk.Zkvm.SolanaSquared.Book.custodyStateBook`).
* `cpmm_fission.semstate`: a batch of orders on one pool (`PanZk.Zkvm.ProofFission.Book.cpmmStateBook`).
* `clmm_fission.semstate`: a batch of orders on one concentrated-liquidity pool (`PanZk.Zkvm.ProofFission.Clmm.clmmStateBook`).
* `lob_fission.semstate`: a batch of makers' and takers' operations on one order book (`PanZk.Zkvm.ProofFission.Lob.lobStateBook`).
* `samasika_block.semstate`: one block of a Samasika chain (`PanZk.Zkvm.Samasika.Book.samasikaStateBook`).
* `samasika_span.semstate`: a span of blocks of a Samasika chain (`PanZk.Zkvm.Samasika.Book.samasikaSpanStateBook`).

Beside them `samasika_vectors.txt`, known answers of the consensus rules (`PanZk.Zkvm.Samasika.Book.vectors`), and
`samasika_key_vectors.txt`, known answers of a producer's key schedule (`PanZk.Zkvm.Samasika.Keys.vectors`). -/

open PanZk.Zkvm

private def semBookDigest (bytes : ByteArray) : List UInt8 :=
  Dsig.Emit.turboShake256List bytes.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

/-- File name, `SVS1` bytes and digest of each state book. -/
def stateBooks (_ : Unit) : List (String × ByteArray × List UInt8) :=
  [("tab_turn.semstate", SemVmTabTurn.tabTurnStateBook, SemVmTabTurn.tabTurnDigest),
   ("tab_batch.semstate", SemVmTabBatch.tabBatchStateBook, SemVmTabBatch.tabBatchDigest),
   ("solana_squared_step.semstate", SolanaSquared.Book.stepStateBook, SolanaSquared.Book.stepBookDigest),
   ("solana_squared_closed_step.semstate", SolanaSquared.Book.closedStateBook, SolanaSquared.Book.closedBookDigest),
   ("solana_squared_custody.semstate", SolanaSquared.Book.custodyStateBook, SolanaSquared.Book.custodyBookDigest),
   ("cpmm_fission.semstate", ProofFission.Book.cpmmStateBook, ProofFission.Book.cpmmBookDigest),
   ("clmm_fission.semstate", ProofFission.Clmm.clmmStateBook, ProofFission.Clmm.clmmBookDigest),
   ("lob_fission.semstate", ProofFission.Lob.lobStateBook, ProofFission.Lob.lobBookDigest),
   ("lob_personal.semstate", ProofFission.Lob.Personal.stateBook, ProofFission.Lob.Personal.bookDigest),
   ("lob_shared.semstate", ProofFission.Lob.Shared.stateBook, semBookDigest ProofFission.Lob.Shared.stateBook),
   ("bound_leg.semstate", FrozenProgram.BoundLegBook.boundLegStateBook, semBookDigest FrozenProgram.BoundLegBook.boundLegStateBook),
   ("cpmm_lp_burn.semstate", ProofFission.CpmmLp.cpmmLpBurnStateBook, semBookDigest ProofFission.CpmmLp.cpmmLpBurnStateBook),
   ("cpmm_lp_mint.semstate", ProofFission.CpmmLp.cpmmLpMintStateBook, semBookDigest ProofFission.CpmmLp.cpmmLpMintStateBook),
   ("cpmm_lp_swap.semstate", ProofFission.CpmmLp.cpmmLpSwapStateBook, semBookDigest ProofFission.CpmmLp.cpmmLpSwapStateBook),
   ("samasika_block.semstate", Samasika.Book.samasikaStateBook, Samasika.Book.samasikaBookDigest),
   ("samasika_span.semstate", Samasika.Book.samasikaSpanStateBook, Samasika.Book.samasikaSpanBookDigest)]

def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    IO.FS.createDirAll outDir
    let mut lines := ""
    for (name, bytes, digest) in stateBooks () do
      IO.FS.writeBinFile s!"{outDir}/{name}" bytes
      lines := lines ++ s!"{name} {String.join (digest.map SemVmBookDigest.hexByte)}\n"
      IO.println s!"SEMSTATE {outDir}/{name} (bytes={bytes.size})"
    IO.FS.writeFile s!"{outDir}/state_book_digests.txt" lines
    IO.FS.writeFile s!"{outDir}/samasika_vectors.txt" (Samasika.Book.vectors ())
    IO.FS.writeFile s!"{outDir}/samasika_key_vectors.txt" (Samasika.Keys.vectors ())
    return 0
  | _ =>
    IO.eprintln "usage: panzk-semstate-emit OUT_DIR"
    return 1

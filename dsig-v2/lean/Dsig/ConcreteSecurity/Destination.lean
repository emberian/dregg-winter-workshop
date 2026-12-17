/-!
# Where a proof goes

A binary-field opening's row is chosen by where its proof is checked (`Dsig.Cost.Profile.bestFor`):

* `chain`: posted to or verified on a chain, or inside a recursion node. Its verifier pays for every
  proof byte and for every query and Merkle node it hashes, so the row is the fewest bytes within a
  cap on prover time.
* `offchain`: checked natively by a receiver only. Prover time is what matters; the row exchanges
  bytes against it at `Destination.psPerByte`.

The tiers with rows by destination (`Target.everyday80`, `Target.common128`) carry one row set per
destination; the others one row a size for both. `defaultDestination` is the destination an
opening, transparent or hiding, takes unless its protocol names another (Rust
`dsig_binfield::pcs_plan::DEFAULT_DESTINATION`): `chain`, so an opening is never bigger than the row
it replaces.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

/-- Where a proof goes (Rust `dsig_binfield::pcs_plan::Destination`). -/
inductive Destination
  | chain
  | offchain
  deriving DecidableEq, Repr

def Destination.code : Destination → String
  | .chain => "chain"
  | .offchain => "offchain"

/-- The destination an opening's plan takes when its protocol names none (Rust
`DEFAULT_DESTINATION`). -/
def defaultDestination : Destination := .chain

end Dsig.ConcreteSecurity.BinPcsPlan

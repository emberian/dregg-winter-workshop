/-! Labels and tags that the Lean SemVM verifier programs absorb and Rust `dsig-slab` writes into
the same transcript. `FixedPointSemVmVerifier.rustTies` emits each, and the Rust test
`fixed_point_recursion::lean_ties::lean_ties_match_rust` compares it with the Rust constant. -/

namespace PanZk.Zkvm.SemVmLabels

/-- The statement of the Keccak sponge GKR (`dsig_slab::keccak::STATEMENT`). -/
def keccakStatement : String := "dsig-spine/keccak"

/-- The statement of the in-place Keccak GKR (`dsig_slab::keccak_in_place::STATEMENT`). -/
def keccakInPlaceStatement : String := "dsig-spine/keccak-in-place"

/-- The eight bytes whose little-endian word a pointer link with shared batches absorbs before
its draws (`dsig_slab::pointer_link::SHARED_BATCH_WORD`). -/
def pointerLinkSharedTag : String := "PLSGB001"

/-- That word. -/
def pointerLinkSharedWord : BitVec 64 :=
  BitVec.ofNat 64 ((pointerLinkSharedTag.toUTF8.toList.take 8).foldr (fun b acc => b.toNat + 256 * acc) 0)

end PanZk.Zkvm.SemVmLabels

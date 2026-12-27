-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Algebra
import PanZk.Zkvm.DirectoryQuorumCert1024.Ring
import PanZk.Zkvm.DirectoryQuorumCert1024.Verify

/-!
# One signature of a committee of up to 1,024 seats (`DRGCER05`)

* `Algebra`: Lagrange's combination over any commutative ring, completeness of the combination of a
  dealt committee's partials, the seat's check and the combiner.
* `Ring`: `Z_q[X]/(X^256 + 1)` for the 56-bit prime, the seats' points, and the witnesses.
* `Verify`: the verifier as a program on lists of naturals, the predicate it accepts
  (`cert_accept_iff`), the norm side of signing, and a small instance evaluated by the kernel.
-/

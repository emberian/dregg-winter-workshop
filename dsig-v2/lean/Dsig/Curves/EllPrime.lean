import Dsig.Sidecar.Prime
import Dsig.Curves.Verify

/-!
# `Dsig.Curves.EllPrime` — the order `ℓ` of edwards25519's base point is prime

`ell_prime : IsPrime ellNat` for `ℓ = 2^252 + 27742317777372353535851937790883648493`, by a
Pocklington certificate (`Dsig.Sidecar.Prime.check_sound`) that the kernel evaluates.
`ℓ - 1 = 2² · 3 · 11 · q₁ · q₂` with `q₁ = 198211423230930754013084525763697` and
`q₂ = 276602624281642239937218680557139826668747`; the earlier entries of the chain prove `q₁`, `q₂`
and the primes of their own `q - 1`.
-/

namespace Dsig.Curves.EllPrime

open Dsig.Sidecar.Prime

set_option autoImplicit false

/-- A primality certificate for `ℓ`. -/
def ellCert : Cert where
  n := Dsig.Curves.Verify.ellNat
  chain := [
    .trial 2,
    .trial 3,
    .trial 11,
    .trial 23,
    .trial 409477,
    .pock 14741173 2 [(2, 2), (3, 2), (409477, 1)],
    .pock 58964693 2 [(2, 2), (14741173, 1)],
    .trial 30703,
    .trial 82163,
    .trial 132667,
    .trial 137849,
    .pock 3044861653679985063343 5
      [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (132667, 1), (137849, 1)],
    .pock 198211423230930754013084525763697 5
      [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)],
    .trial 7,
    .trial 269,
    .trial 5,
    .trial 73,
    .trial 307,
    .trial 5879,
    .pock 292386187 2 [(2, 1), (3, 4), (307, 1), (5879, 1)],
    .pock 213441916511 13 [(2, 1), (5, 1), (73, 1), (292386187, 1)],
    .trial 1361,
    .trial 2851,
    .trial 41,
    .trial 43,
    .trial 531581,
    .trial 2551,
    .pock 1224481 13 [(2, 5), (3, 1), (5, 1), (2551, 1)],
    .pock 1257559732178653 2 [(2, 2), (3, 1), (7, 1), (23, 1), (531581, 1), (1224481, 1)],
    .pock 4434155615661930479 17 [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)],
    .pock 172054593956031949258510691 2
      [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)],
    .pock 19757330305831588566944191468367130476339 2
      [(2, 1), (269, 1), (213441916511, 1), (172054593956031949258510691, 1)],
    .pock 276602624281642239937218680557139826668747 2
      [(2, 1), (7, 1), (19757330305831588566944191468367130476339, 1)],
    .pock 7237005577332262213973186563042994240857116359379907606001950938285454250989 2
      [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1),
        (276602624281642239937218680557139826668747, 1)]]

theorem ell_prime : IsPrime Dsig.Curves.Verify.ellNat :=
  check_sound (c := ellCert) (by decide +kernel)

end Dsig.Curves.EllPrime

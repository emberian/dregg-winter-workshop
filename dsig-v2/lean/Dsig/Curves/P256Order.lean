import Dsig.Curves.OrderCert

/-!
# `Dsig.Curves.P256Order` — P-256's group order, by kernel evaluation

What the group-law bridge (`DsigReal.P256Group`) needs of P-256 beyond its field: `n` is prime
(`n_prime`, Pocklington certificate), `n G = O` by the specification's own double-and-add
(`nG`), and `x³ - 3 x + b` has no root modulo `p` (`noRoot`), so `E(F_p)` has no point of order
two. With `#E(F_p) ≤ 2 p + 1 < 3 n` these give `#E(F_p) = n`.
-/

namespace Dsig.Curves.P256Order

open Dsig.Emit.P256 Dsig.Sidecar.Prime Dsig.Curves.OrderCert

set_option autoImplicit false

/-- A primality certificate for the order `n` of P-256's base point. -/
def nCert : Cert where
  n := p256N
  chain := [
    .trial 2,
    .trial 3,
    .trial 71,
    .trial 131,
    .trial 373,
    .trial 3407,
    .trial 17449,
    .trial 38189,
    .trial 5,
    .trial 17,
    .trial 229,
    .trial 1201,
    .pock 9350987 2 [(2, 1), (17, 1), (229, 1), (1201, 1)],
    .pock 187019741 2 [(2, 2), (5, 1), (9350987, 1)],
    .trial 7,
    .trial 29,
    .trial 311,
    .pock 311245691 2 [(2, 1), (5, 1), (7, 1), (17, 1), (29, 2), (311, 1)],
    .pock 622491383 5 [(2, 1), (311245691, 1)],
    .trial 126241,
    .trial 19,
    .trial 104471,
    .pock 3969899 2 [(2, 1), (19, 1), (104471, 1)],
    .pock 1002328039319 19 [(2, 1), (126241, 1), (3969899, 1)],
    .trial 1297,
    .trial 16879,
    .trial 11,
    .trial 43,
    .trial 127,
    .trial 3023,
    .trial 41,
    .trial 155317,
    .pock 191039911 3 [(2, 1), (3, 1), (5, 1), (41, 1), (155317, 1)],
    .pock 208150935158385979 2 [(2, 1), (3, 1), (11, 1), (43, 1), (127, 1), (3023, 1), (191039911, 1)],
    .pock 2624747550333869278416773953 7 [(2, 6), (3, 2), (1297, 1), (16879, 1), (208150935158385979, 1)],
    .pock 115792089210356248762697446949407573529996955224135760342422259061068512044369 7 [(2, 4), (3, 1), (71, 1), (131, 1), (373, 1), (3407, 1), (17449, 1), (38189, 1), (187019741, 1), (622491383, 1), (1002328039319, 1), (2624747550333869278416773953, 1)]]

theorem n_prime : IsPrime p256N := check_sound (c := nCert) (by decide +kernel)

/-- The accumulator of `n G` after 64, 128 and 192 bit positions. -/
def a64 : Point := some (84041367703766922683263680459842169399376850029774048213069167463771334610940,
    2830808800414915975004431760676318280831403386617798368107884754347407977600)
def a128 : Point := some (61190826616652664766908355555621204975192905517645539085305346652266425031635,
    107463869906745777826760462264113587159036739662141226949919315135729960959312)
def a192 : Point := some (106263921806070495388747175064299546210600998105917238093375052139264051510643,
    75843641357138860801568382366678418957231059867037279265500152881675114344432)

theorem nG64 : p256.shamir 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) 64 = a64 := by
  decide +kernel
theorem nG128 : shamirFrom p256 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) a64 64 64 = a128 := by
  decide +kernel
theorem nG192 :
    shamirFrom p256 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) a128 128 64 = a192 := by
  decide +kernel
theorem nG256 :
    shamirFrom p256 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) a192 192 64 = none := by
  decide +kernel

/-- `n G = O` by the specification's double-and-add (`Curve.shamir` with the second scalar `0`),
checked by the kernel in four pieces of 64 bit positions (`shamir_add`). -/
theorem nG : p256.shamir 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) 256 = none := by
  have h1 := shamir_add p256 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) 64 64
  have h2 := shamir_add p256 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) 128 64
  have h3 := shamir_add p256 256 (some (p256.gx, p256.gy)) none (some (p256.gx, p256.gy)) p256N.testBit (fun _ => false) 192 64
  simp only [Nat.reduceAdd] at h1 h2 h3
  rw [h3, h2, h1, nG64, nG128, nG192, nG256]

/-- `u (X^p - X) ≡ 1` modulo `X³ - 3 X + b`. -/
theorem noRoot : NoRootCert p256
    (76626890310466861426869089647039036757962535851890885406097439786770458211455,
     74462945259064871768191128030512052509059297803194871526163573358218695456204,
     34768139465301476436978405170953382516735956999154666452188405812258086013549) = true := by
  decide +kernel

end Dsig.Curves.P256Order

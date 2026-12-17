import Dsig.Curves.OrderCert
import Dsig.Curves.Secp256k1

/-!
# `Dsig.Curves.Secp256k1Order` — secp256k1's group order, by kernel evaluation

As `Dsig.Curves.P256Order` for secp256k1: `n` is prime (`n_prime`), `n G = O` by the
specification's double-and-add (`nG`), and `x³ + 7` has no root modulo `p` (`noRoot`).
-/

namespace Dsig.Curves.Secp256k1Order

open Dsig.Emit.P256 Dsig.Sidecar.Prime Dsig.Curves.OrderCert Dsig.Curves.Secp256k1

set_option autoImplicit false

/-- A primality certificate for the order `n` of secp256k1's base point. -/
def nCert : Cert where
  n := n
  chain := [
    .trial 2,
    .trial 3,
    .trial 149,
    .trial 631,
    .trial 16699,
    .trial 85831,
    .trial 97,
    .trial 2011,
    .pock 4681609 23 [(2, 3), (3, 1), (97, 1), (2011, 1)],
    .pock 107361793816595537 3 [(2, 4), (16699, 1), (85831, 1), (4681609, 1)],
    .trial 17,
    .trial 59,
    .trial 4051,
    .trial 120233,
    .trial 797,
    .trial 9349,
    .pock 44706919 6 [(2, 1), (3, 1), (797, 1), (9349, 1)],
    .pock 174723607534414371449 3 [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1), (44706919, 1)],
    .trial 109,
    .trial 293,
    .trial 305873,
    .trial 41,
    .trial 28181,
    .pock 545358713 5 [(2, 3), (41, 1), (59, 1), (28181, 1)],
    .trial 11,
    .trial 461,
    .trial 5,
    .trial 29,
    .trial 1871,
    .pock 1627771 3 [(2, 1), (3, 1), (5, 1), (29, 1), (1871, 1)],
    .pock 297159362677 2 [(2, 2), (3, 2), (11, 1), (461, 1), (1627771, 1)],
    .pock 29047611873442575647497758179 2 [(2, 1), (293, 1), (305873, 1), (545358713, 1), (297159362677, 1)],
    .pock 341948486974166000522343609283189 2 [(2, 2), (3, 3), (109, 1), (29047611873442575647497758179, 1)],
    .pock 115792089237316195423570985008687907852837564279074904382605163141518161494337 7 [(2, 6), (3, 1), (149, 1), (631, 1), (107361793816595537, 1), (174723607534414371449, 1), (341948486974166000522343609283189, 1)]]

theorem n_prime : IsPrime n := check_sound (c := nCert) (by decide +kernel)

/-- The accumulator of `n G` after 64, 128 and 192 bit positions. -/
def a64 : Point := some (22103564225080446607870885038642619297116411945151334988292469497259080155623,
    87221748030493249802157529909219195243606877670052731797952720158686957464281)
def a128 : Point := some (68692142850392660802015396329039649451204381635119853432798177972246951304803,
    102365750941148103039035143763801997307773149029056103307434350881605350249461)
def a192 : Point := some (18462507725042716807979103445085429593496376249583542325522822244689471872519,
    37465934278057643432886868738220694055075490840727191692633083132563294258897)

theorem nG64 : curve.shamir 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) 64 = a64 := by
  decide +kernel
theorem nG128 : shamirFrom curve 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) a64 64 64 = a128 := by
  decide +kernel
theorem nG192 :
    shamirFrom curve 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) a128 128 64 = a192 := by
  decide +kernel
theorem nG256 :
    shamirFrom curve 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) a192 192 64 = none := by
  decide +kernel

/-- `n G = O` by the specification's double-and-add (`Curve.shamir` with the second scalar `0`),
checked by the kernel in four pieces of 64 bit positions (`shamir_add`). -/
theorem nG : curve.shamir 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) 256 = none := by
  have h1 := shamir_add curve 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) 64 64
  have h2 := shamir_add curve 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) 128 64
  have h3 := shamir_add curve 256 (some (gx, gy)) none (some (gx, gy)) n.testBit (fun _ => false) 192 64
  simp only [Nat.reduceAdd] at h1 h2 h3
  rw [h3, h2, h1, nG64, nG128, nG192, nG256]

/-- `u (X^p - X) ≡ 1` modulo `X³ + 7`. -/
theorem noRoot : NoRootCert curve
    (0, 0, 46758632835564736012269203954919337884311706168562511263687580192619680188360) = true := by
  decide +kernel

end Dsig.Curves.Secp256k1Order

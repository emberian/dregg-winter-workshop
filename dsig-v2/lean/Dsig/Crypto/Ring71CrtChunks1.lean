import Dsig.Crypto.Ring71CrtCore

/-! Chunks 7–13 of `Dsig.Crypto.Ring71Crt` (`sum_s x_s^d • col_s = X^d` for `28 ≤ d < 56`),
one module per seven chunks so `lake` checks them in parallel. -/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_chunk_7 : chkLoop m71 4 (stFast crt71 (4 * 7)) (iterMulX m71 (4 * 7)) = true := by
  decide +kernel

theorem crt71_chunk_8 : chkLoop m71 4 (stFast crt71 (4 * 8)) (iterMulX m71 (4 * 8)) = true := by
  decide +kernel

theorem crt71_chunk_9 : chkLoop m71 4 (stFast crt71 (4 * 9)) (iterMulX m71 (4 * 9)) = true := by
  decide +kernel

theorem crt71_chunk_10 : chkLoop m71 4 (stFast crt71 (4 * 10)) (iterMulX m71 (4 * 10)) = true := by
  decide +kernel

theorem crt71_chunk_11 : chkLoop m71 4 (stFast crt71 (4 * 11)) (iterMulX m71 (4 * 11)) = true := by
  decide +kernel

theorem crt71_chunk_12 : chkLoop m71 4 (stFast crt71 (4 * 12)) (iterMulX m71 (4 * 12)) = true := by
  decide +kernel

theorem crt71_chunk_13 : chkLoop m71 4 (stFast crt71 (4 * 13)) (iterMulX m71 (4 * 13)) = true := by
  decide +kernel

end Dsig.BinField

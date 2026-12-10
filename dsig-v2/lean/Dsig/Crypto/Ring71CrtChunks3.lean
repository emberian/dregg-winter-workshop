import Dsig.Crypto.Ring71CrtCore

/-! Chunks 21–27 of `Dsig.Crypto.Ring71Crt` (`sum_s x_s^d • col_s = X^d` for `84 ≤ d < 112`),
one module per seven chunks so `lake` checks them in parallel. -/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_chunk_21 : chkLoop m71 4 (stFast crt71 (4 * 21)) (iterMulX m71 (4 * 21)) = true := by
  decide +kernel

theorem crt71_chunk_22 : chkLoop m71 4 (stFast crt71 (4 * 22)) (iterMulX m71 (4 * 22)) = true := by
  decide +kernel

theorem crt71_chunk_23 : chkLoop m71 4 (stFast crt71 (4 * 23)) (iterMulX m71 (4 * 23)) = true := by
  decide +kernel

theorem crt71_chunk_24 : chkLoop m71 4 (stFast crt71 (4 * 24)) (iterMulX m71 (4 * 24)) = true := by
  decide +kernel

theorem crt71_chunk_25 : chkLoop m71 4 (stFast crt71 (4 * 25)) (iterMulX m71 (4 * 25)) = true := by
  decide +kernel

theorem crt71_chunk_26 : chkLoop m71 4 (stFast crt71 (4 * 26)) (iterMulX m71 (4 * 26)) = true := by
  decide +kernel

theorem crt71_chunk_27 : chkLoop m71 4 (stFast crt71 (4 * 27)) (iterMulX m71 (4 * 27)) = true := by
  decide +kernel

end Dsig.BinField

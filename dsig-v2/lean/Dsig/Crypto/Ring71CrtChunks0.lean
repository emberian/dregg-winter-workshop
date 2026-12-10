import Dsig.Crypto.Ring71CrtCore

/-! Chunks 0–6 of `Dsig.Crypto.Ring71Crt` (`sum_s x_s^d • col_s = X^d` for `0 ≤ d < 28`),
one module per seven chunks so `lake` checks them in parallel. -/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_chunk_0 : chkLoop m71 4 (stFast crt71 (4 * 0)) (iterMulX m71 (4 * 0)) = true := by
  decide +kernel

theorem crt71_chunk_1 : chkLoop m71 4 (stFast crt71 (4 * 1)) (iterMulX m71 (4 * 1)) = true := by
  decide +kernel

theorem crt71_chunk_2 : chkLoop m71 4 (stFast crt71 (4 * 2)) (iterMulX m71 (4 * 2)) = true := by
  decide +kernel

theorem crt71_chunk_3 : chkLoop m71 4 (stFast crt71 (4 * 3)) (iterMulX m71 (4 * 3)) = true := by
  decide +kernel

theorem crt71_chunk_4 : chkLoop m71 4 (stFast crt71 (4 * 4)) (iterMulX m71 (4 * 4)) = true := by
  decide +kernel

theorem crt71_chunk_5 : chkLoop m71 4 (stFast crt71 (4 * 5)) (iterMulX m71 (4 * 5)) = true := by
  decide +kernel

theorem crt71_chunk_6 : chkLoop m71 4 (stFast crt71 (4 * 6)) (iterMulX m71 (4 * 6)) = true := by
  decide +kernel

end Dsig.BinField

import Dsig.Crypto.Ring71CrtCore

/-! Chunks 14–20 of `Dsig.Crypto.Ring71Crt` (`sum_s x_s^d • col_s = X^d` for `56 ≤ d < 84`),
one module per seven chunks so `lake` checks them in parallel. -/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_chunk_14 : chkLoop m71 4 (stFast crt71 (4 * 14)) (iterMulX m71 (4 * 14)) = true := by
  decide +kernel

theorem crt71_chunk_15 : chkLoop m71 4 (stFast crt71 (4 * 15)) (iterMulX m71 (4 * 15)) = true := by
  decide +kernel

theorem crt71_chunk_16 : chkLoop m71 4 (stFast crt71 (4 * 16)) (iterMulX m71 (4 * 16)) = true := by
  decide +kernel

theorem crt71_chunk_17 : chkLoop m71 4 (stFast crt71 (4 * 17)) (iterMulX m71 (4 * 17)) = true := by
  decide +kernel

theorem crt71_chunk_18 : chkLoop m71 4 (stFast crt71 (4 * 18)) (iterMulX m71 (4 * 18)) = true := by
  decide +kernel

theorem crt71_chunk_19 : chkLoop m71 4 (stFast crt71 (4 * 19)) (iterMulX m71 (4 * 19)) = true := by
  decide +kernel

theorem crt71_chunk_20 : chkLoop m71 4 (stFast crt71 (4 * 20)) (iterMulX m71 (4 * 20)) = true := by
  decide +kernel

end Dsig.BinField

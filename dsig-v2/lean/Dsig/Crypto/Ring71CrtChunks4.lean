import Dsig.Crypto.Ring71CrtCore

/-! Chunks 28–34 of `Dsig.Crypto.Ring71Crt` (`sum_s x_s^d • col_s = X^d` for `112 ≤ d < 140`),
one module per seven chunks so `lake` checks them in parallel. -/

namespace Dsig.BinField
set_option autoImplicit false
set_option Elab.async false
open Dsig.Piop CommRingOps LawfulCommRing

theorem crt71_chunk_28 : chkLoop m71 4 (stFast crt71 (4 * 28)) (iterMulX m71 (4 * 28)) = true := by
  decide +kernel

theorem crt71_chunk_29 : chkLoop m71 4 (stFast crt71 (4 * 29)) (iterMulX m71 (4 * 29)) = true := by
  decide +kernel

theorem crt71_chunk_30 : chkLoop m71 4 (stFast crt71 (4 * 30)) (iterMulX m71 (4 * 30)) = true := by
  decide +kernel

theorem crt71_chunk_31 : chkLoop m71 4 (stFast crt71 (4 * 31)) (iterMulX m71 (4 * 31)) = true := by
  decide +kernel

theorem crt71_chunk_32 : chkLoop m71 4 (stFast crt71 (4 * 32)) (iterMulX m71 (4 * 32)) = true := by
  decide +kernel

theorem crt71_chunk_33 : chkLoop m71 4 (stFast crt71 (4 * 33)) (iterMulX m71 (4 * 33)) = true := by
  decide +kernel

theorem crt71_chunk_34 : chkLoop m71 4 (stFast crt71 (4 * 34)) (iterMulX m71 (4 * 34)) = true := by
  decide +kernel

end Dsig.BinField

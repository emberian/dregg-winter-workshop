-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Blake3Anchor
import Dreggference.Evm.SendRun

/-!
# `Blake3Anchor.anchorC` run by Jaune, next to `batchAnchorDigest`
-/

namespace Dreggference.Evm.Blake3Anchor.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Run Dreggference.Evm.SolanaRecordsWprg
set_option autoImplicit false

/-- `seq ‖ root ‖ bankHash` in the call data, the anchor digest in the reply. -/
def probe (program genesis : Nat) : Cmd :=
  .block [.set 1 (.cd 0), .set 2 (.cd 32), .set 3 (.cd 64), anchorC (configBlake3Key program genesis), .ret [v 4]]

def program : Nat := 0x0123456789abcdef00112233445566778899aabbccddeeff0f1e2d3c4b5a6978
def genesis : Nat := 0xfedcba98765432100f0e0d0c0b0a09080706050403020100a1b2c3d4e5f60718
def seq : Nat := 0x123456789abcdef1
def root : Nat := 0x8091a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d5e6f7f8e9dacbbcad9e8f
def bank : Nat := 0xff00000000000000000000000000000000000000000000000000000000000102

def answer (s r b : Nat) : OrderTx :=
  sendOrder ((default : Jaune.State).setCode (adr 0xb3) (codeOf (probe program genesis))) 0 0xa11 0xb3 0 (abi [s, r, b])

def agrees (s r b : Nat) : Bool := let t := answer s r b; t.ok && t.output == abi [batchAnchorDigest program genesis s r b]

/-- Size in bytes of `anchorC` alone. -/
def size : Nat := (codeOf (anchorC (configBlake3Key program genesis))).size

#eval (size, (codeOf (probe program genesis)).size, (answer seq root bank).gas)
#guard agrees seq root bank
#guard agrees 0 0 0
#guard agrees (2 ^ 64 - 1) (2 ^ 256 - 1) (2 ^ 256 - 1)
#guard 0 < size && size < 3000
#guard (answer seq root bank).gas < 30000

end Dreggference.Evm.Blake3Anchor.Run

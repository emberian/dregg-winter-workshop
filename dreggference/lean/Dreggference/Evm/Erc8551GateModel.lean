-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551ActionGate
import PanZk.Zkvm.InferenceGateModel

/-!
# The withdrawal gate's storage words as the shared gate machine

The machine and its laws are `PanZk.Zkvm.InferenceGateModel`; here are the periods of a deployment and the
packing of actions and configurations into storage words.
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

/-- The periods of a deployment. -/
abbrev Params.timing (p : Params) : PanZk.Zkvm.InferenceGate.Timing := ⟨p.lock, p.review, p.delay, p.lock_pos, p.delay_pos⟩

instance : Coe Params PanZk.Zkvm.InferenceGate.Timing := ⟨Params.timing⟩

/-- The three words of an action. -/
def decodeAction (a b c : Nat) : Action :=
  ⟨a % 2 ^ 160, a / 2 ^ 160, b % 2 ^ 64, b / 2 ^ 64 % 2 ^ 64, b / 2 ^ 128 % 2 ^ 64, b / 2 ^ 192 % 2 ^ 32,
    b / 2 ^ 224 % 2 ^ 8, b / 2 ^ 232, c⟩

/-- The four words of a configuration. -/
def decodeConfig (a b c d : Nat) : Config :=
  ⟨a % 2 ^ 160, a / 2 ^ 160, b, c, d % 2 ^ 8, d / 2 ^ 8 % 2 ^ 64, d / 2 ^ 72 % 2 ^ 64⟩

end Dreggference.Evm.Erc8551.Gate

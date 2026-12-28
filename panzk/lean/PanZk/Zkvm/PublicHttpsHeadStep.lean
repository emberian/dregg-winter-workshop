-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsBytes

/-! # The byte checks and the carried words of public HTTPS region 27 -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Head

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes ascii isPrint isTchar)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The six mutable carry words. The stream base is the unchanged first word. -/
structure Carry where
  phase : Word
  col : Word
  cl : Word
  val : Word
  saw : Word
  te : Word

def unpack (cs : List Word) : Carry :=
  ⟨cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, cs.getD 4 0#64,
   cs.getD 5 0#64, cs.getD 6 0#64⟩

def lowerByte (b : Word) : Word :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32#64 else b

def digit (b : Word) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57
instance (b : Word) : Decidable (digit b) := by unfold digit; infer_instance

def clName (s : Carry) : Prop := s.cl ≠ 0#64 ∧ s.col = 14#64
instance (s : Carry) : Decidable (clName s) := by unfold clName; infer_instance

def teName (s : Carry) : Prop := s.te ≠ 0#64 ∧ s.col = 17#64

def field (s : Carry) (b : Word) : Prop :=
  s.phase = 3#64 ∧ ¬(s.col = 0#64 ∧ b = 13#64)
instance (s : Carry) (b : Word) : Decidable (field s b) := by unfold field; infer_instance

def done (s : Carry) : Prop := s.saw = 2#64 ∨ s.saw = 3#64

/-- Every guarded check of one invocation. The length equation here is
still word addition, and the index is the absolute byte position. -/
structure Checked (pos len b : Word) (s : Carry) : Prop where
  room : pos.toNat < len.toNat
  pref : s.phase = 0#64 → (ascii "HTTP/1.1 200 ")[pos.toNat]? = some b.toNat
  reason : s.phase = 1#64 → b = 13#64 ∨ isPrint b.toNat = true
  lf : s.phase = 2#64 → b = 10#64
  name : field s b → b = 58#64 ∨ isTchar b.toNat = true
  nonempty : field s b ∧ b = 58#64 → s.col ≠ 0#64
  noTE : ¬ ((field s b ∧ b = 58#64) ∧ teName s)
  fresh : (field s b ∧ b = 58#64) ∧ clName s → s.saw = 0#64
  spCL : s.phase = 7#64 → b = 32#64
  spOther : s.phase = 8#64 → b = 32#64
  digits : s.phase = 4#64 ∧ b = 13#64 → done s
  canonical : s.phase = 4#64 → b = 13#64 ∨ digit b ∧ (s.saw = 1#64 ∨ s.saw = 3#64)
  small : s.phase = 4#64 ∧ digit b → s.val.toNat < 1000000
  value : s.phase = 5#64 → b = 13#64 ∨ isPrint b.toNat = true
  last : s.phase = 6#64 → b = 10#64
  sawCL : s.phase = 6#64 → done s
  total : s.phase = 6#64 → pos + 1#64 + s.val = len

def updateMatch (m col b : Word) (key : Bytes) : Word :=
  if m ≠ 0#64 ∧ key[col.toNat]? = some (lowerByte b).toNat then 1#64 else 0#64

def pushDigit (v b : Word) : Word :=
  (v <<< 1) + (v <<< 3) + (b - 48#64)

/-- The multiplexers feeding the adjacent call. The phase-6 output is
unused because phase 6 returns locally. -/
def advance (pos b : Word) (s : Carry) : Carry :=
  let found := (field s b ∧ b = 58#64) ∧ clName s
  let add := s.phase = 4#64 ∧ digit b
  let phase :=
    if s.phase = 0#64 then (if pos = 12#64 then 1#64 else 0#64)
    else if s.phase = 1#64 then (if b = 13#64 then 2#64 else 1#64)
    else if s.phase = 2#64 then 3#64
    else if s.phase = 3#64 then
      (if s.col = 0#64 ∧ b = 13#64 then 6#64
       else if b = 58#64 then (if clName s then 7#64 else 8#64) else 3#64)
    else if s.phase = 7#64 then 4#64
    else if s.phase = 8#64 then 5#64
    else if s.phase = 4#64 then (if b = 13#64 then 2#64 else 4#64)
    else if b = 13#64 then 2#64 else 5#64
  let col := if s.phase = 2#64 then 0#64
    else if s.phase = 3#64 then (if b = 58#64 then 0#64 else s.col + 1#64) else 0#64
  let name := fun m k => if s.phase = 2#64 then 1#64
    else if s.phase = 3#64 then updateMatch m s.col b k else m
  let val := if found then 0#64 else if add then pushDigit s.val b else s.val
  let after := if s.saw = 1#64 then (if b = 48#64 then 2#64 else 3#64) else 3#64
  let saw := if found then 1#64 else if add then after else s.saw
  ⟨phase, col, name s.cl (ascii "content-length"), val, saw, name s.te (ascii "transfer-encoding")⟩

/-- Finite trace in the same heap and stream, through the returning LF. -/
inductive Run (mem : Heap) (base len ret : Word) : Word → Carry → Prop where
  | step {pos b : Word} {s : Carry}
      (byte : b.toNat = PanZk.WitnessedCall.Text.streamByte mem base pos.toNat)
      (checked : Checked pos len b s)
      (next : s.phase ≠ 6#64 → Run mem base len ret (pos + 1#64) (advance pos b s))
      (stop : s.phase = 6#64 → ret = pos + 1#64) : Run mem base len ret pos s

def runC : RegionContract := fun mem pos len cs ret =>
  Run mem (cs.getD 0 0#64) len ret pos (unpack cs)

end PanZk.Zkvm.SolanaSquared.PublicHttps.Head

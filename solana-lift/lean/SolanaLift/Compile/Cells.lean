import SolanaLift.Compile.Bushel
import PanZk.Bushel.Voice
import PanZk.Bushel.Cap
import PanZk.Bushel.EscrowProg

/-!
# The cell classes as Solana programs

For each class of the kit, where it keeps a cell's sequence word and name (`CellShape`, which
`cellPost` reads) and its Solana program for a registry at `reg`. The emitter
`solana-lift-cell` compiles these, and the theorems of `SolanaLift.Compile.BushelExec` are
about them.
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel

set_option autoImplicit false

/-- The voice: the sequence word first, the name in state words `2 .. 8`. -/
def voiceShape : CellShape := ⟨0, 2⟩

example (s : Voice.St) : s.cells.getD voiceShape.seqAt 0 = s.seq ∧
    (s.cells.drop voiceShape.nameAt).take 7 = s.self.words := ⟨rfl, rfl⟩

/-- The capability: the sequence word first, the name in state words `29 .. 35`. -/
def capShape : CellShape := ⟨0, 29⟩

example (s : Cap.St) : s.cells.getD capShape.seqAt 0 = s.seq ∧
    (s.cells.drop capShape.nameAt).take 7 = s.self.words := ⟨rfl, rfl⟩

/-- The escrow: the sequence word is state word `8`, the name is in `44 .. 50`. -/
def escrowShape : CellShape := ⟨8, 44⟩

example (s : Escrow.St) : s.cells.getD escrowShape.seqAt 0 = s.seq ∧
    (s.cells.drop escrowShape.nameAt).take 7 = s.self.name.words := ⟨rfl, rfl⟩

/-- The voice's Solana program. -/
def voiceCell (reg : Addr) : Trjitt.Lcnf.LcnfFun :=
  cellProgram reg voiceShape Voice.sg 9 Voice.voiceProg

/-- The capability's Solana program. -/
def capCell (reg : Addr) : Trjitt.Lcnf.LcnfFun :=
  cellProgram reg capShape Cap.sg 36 Cap.capProg

/-- The escrow's Solana program. -/
def escrowCell (reg : Addr) : Trjitt.Lcnf.LcnfFun :=
  cellProgram reg escrowShape Escrow.sg 51 Escrow.escrowProg

example : (Voice.St.ofFn fun _ => 0).cells.length = 9 ∧ (Cap.St.ofFn fun _ => 0).cells.length = 36 ∧
    (Escrow.St.ofFn fun _ => 0).cells.length = 51 := ⟨rfl, rfl, rfl⟩

end SolanaLift.Compile.Bushel

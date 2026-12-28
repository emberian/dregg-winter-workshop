-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemDsl

/-!
# One System transfer on the recorded-call tape

The caller gets the payer, the recipient and System, in that order. Both
wallets have empty data. Its heap starts with transfer data (12 bytes),
two SolAccountMeta at 16, two SolAccountInfo at 48, the System id at 160
and a SolInstruction at 192. No seeds. All pointers, lengths, privileges,
the whole read and write footprint and both terminators are checked.

Arguments are the first tape cell and the cell count. Carry the two wallet
keys (four words each), their balances before (after paying the message fee),
their balances after, and the amount. The enclosing region must obtain these
from the very accounts it hashes, check the instruction layout and give the
sparse machine this same tape. Only the position in the run is taken from
the tape itself. Region 19 compares it with the caller's consumed units.
-/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi

open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

abbrev U := W .u64

def charge : BitVec 64 := 1096#64 -- invoke 946, System 150. All size charges round down to zero.
def dataPtr : BitVec 64 := 0x300000000#64
def metas : BitVec 64 := dataPtr + 16#64
def infos : BitVec 64 := dataPtr + 48#64
def program : BitVec 64 := dataPtr + 160#64
def instruction : BitVec 64 := dataPtr + 192#64

/-- Eight bytes of count, eight bytes of flags. An empty account occupies
88 bytes of header, 10240 of growth space and eight of rent epoch. -/
def src : BitVec 64 := 0x400000010#64
def dst : BitVec 64 := src + 10336#64

def info (key : BitVec 64) : List (BitVec 64) :=
  [key, key + 64#64, 0#64, key + 80#64, key + 32#64, ~~~0#64, 0#64]

inductive Field where
  | input (i : Fin 12)
  | spent
  | low
  | high

abbrev Item := BitVec 64 ⊕ Field

private def lit (v : BitVec 64) : Item := .inl v
private def arg (i : Fin 12) : Item := .inr (.input i)
private def rd (p n : BitVec 64) : Item × Item := (lit p, lit (0x4000000000000000#64 + n))
private def wr (p n : BitVec 64) : Item × Item := (lit p, lit (0x8000000000000000#64 + n))

/-- The cells in the order of the runtime's first reads and copy-back.
The account keys and the length fields have already been read by the
time the account infos are translated. Zero-length slices make no chunks. -/
def layout : List (Item × Item) :=
  let z := lit 0#64
  let x := lit src
  let y := lit dst
  let max := lit (~~~0#64)
  [ (lit 0xa22b9c85#64, .inr .spent), (lit charge, lit instruction),
    (lit infos, lit 2#64), (z, z),
    rd instruction 40#64, (lit program, lit metas), (lit 2#64, lit dataPtr), (lit 12#64, z),
    rd program 32#64, (z, z), (z, z),
    rd metas 32#64, (x, lit 257#64), (y, lit 1#64),
    rd src 32#64, (arg 0, arg 1), (arg 2, arg 3),
    rd dst 32#64, (arg 4, arg 5), (arg 6, arg 7),
    rd dataPtr 12#64, (.inr .low, .inr .high),
    rd infos 112#64, (x, lit (src + 64#64)), (z, lit (src + 80#64)),
    (lit (src + 32#64), max), (z, y), (lit (dst + 64#64), z),
    (lit (dst + 80#64), lit (dst + 32#64)), (max, z),
    rd (src + 64#64) 8#64, (arg 8, z), rd (src + 32#64) 32#64, (z, z), (z, z),
    rd (dst + 64#64) 8#64, (arg 9, z), rd (dst + 32#64) 32#64, (z, z), (z, z),
    wr (src + 64#64) 8#64, (arg 10, z), wr (src + 32#64) 32#64, (z, z), (z, z),
    wr (dst + 64#64) 8#64, (arg 11, z), wr (dst + 32#64) 32#64, (z, z), (z, z),
    (z, z), (z, z) ]

def checkWord (f : Field → U) (w : U) : Item → SemM Unit
  | .inl c => do requireEqW w (← constW c)
  | .inr i => requireEqW w (f i)

def checkCells (f : Field → U) (p : U) : List (Item × Item) → SemM Unit
  | [] => pure ()
  | (x,y) :: tail => do
    let (a,b) ← consReadW p.toConsPtr
    checkWord f a x
    checkWord f b y
    checkCells f (← addKW p 1#64) tail

def fields (spent lo hi : U) : Field → U
  | .input i => ⟨2 + i.val⟩
  | .spent => spent
  | .low => lo
  | .high => hi

def check : SemM U := do
  let p ← arg0W
  let cells ← arg1W
  let x ← carryInW 8
  let y ← carryInW 9
  let a ← carryInW 10
  let b ← carryInW 11
  let amount ← carryInW 12
  requireEqW cells (← constW (BitVec.ofNat 64 layout.length))
  requireLtW (← constW 0#64) amount
  requireLeW amount x
  requireEqW a (← x -w amount)
  requireEqW b (← y +w amount)
  requireLeW y b
  let (_, spent) ← consReadW p.toConsPtr
  requireLeW spent (← constW (200000#64 - charge))
  let lo ← (← shlW amount 32) ||w (← constW 2#64)
  let hi ← shrW amount 32
  checkCells (fields spent lo hi) p layout
  pure amount

def region (id : Nat) : SemSrc := SemM.regionC id "system_transfer" 1 13 check

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi

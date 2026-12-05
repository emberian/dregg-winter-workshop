import PanZk.Pancake.Vector

namespace PanZk.Pancake

def wordOp (op : Binop) (operands : List Word) : Option Word :=
  match op with
  | .Add => some (operands.foldr (· + ·) 0)
  | .And => some (operands.foldr (· &&& ·) (BitVec.ofNat 64 (2 ^ 64 - 1)))
  | .Or => some (operands.foldr (· ||| ·) 0)
  | .Xor => some (operands.foldr (· ^^^ ·) 0)
  | .Sub => match operands with
    | [left, right] => some (left - right)
    | _ => none

def wordMul : List Word → Option Word
  | [left, right] => some (left * right)
  | _ => none

def wordCmp (cmp : Cmp) (left right : Word) : Bool :=
  match cmp with
  | .Equal => left == right
  | .Lower => left.toNat < right.toNat
  | .Less => left.slt right
  | .Test => (left &&& right) == 0
  | .NotEqual => left != right
  | .NotLower => !(left.toNat < right.toNat)
  | .NotLess => !(left.slt right)
  | .NotTest => (left &&& right) != 0

def boolWord (value : Bool) : Word := if value then 1 else 0

def wordShift (shift : Shift) (value : Word) (amount : Nat) : Option Word :=
  if amount != 0 && amount ≥ 64 then none
  else some (match shift with
    | .Lsl => value <<< amount
    | .Lsr => value >>> amount
    | .Asr => value.sshiftRight amount
    | .Ror => value.rotateRight amount)

def byteAlign (addr : Word) : Word :=
  BitVec.ofNat 64 (addr.toNat / 8 * 8)

def byteIndex (addr : Word) (be : Bool) : Nat :=
  let offset := addr.toNat % 8
  if be then 7 - offset else offset

def getByte (addr : Word) (value : Word) (be : Bool) : Word8 :=
  BitVec.ofNat 8 (value.toNat >>> (8 * byteIndex addr be))

def setByte (addr : Word) (byte : Word8) (value : Word) (be : Bool) : Word :=
  let shift := 8 * byteIndex addr be
  let mask := 0xff <<< shift
  BitVec.ofNat 64 (((value.toNat &&& (2 ^ 64 - 1 - mask)) ||| (byte.toNat <<< shift)))

def memLoadWord (memaddrs : List Word) (memory : List (Word × WordLab)) (addr : Word) : Option WordLab :=
  if memaddrs.contains addr then lookup addr memory else none

def memStoreWord (memaddrs : List Word) (memory : List (Word × WordLab))
    (addr : Word) (value : WordLab) : Option (List (Word × WordLab)) :=
  if memaddrs.contains addr then some (insert addr value memory) else none

def memLoadByte (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) : Option Word8 := do
  let aligned := byteAlign addr
  let value ← memLoadWord memaddrs memory aligned
  match value with
  | .Word w => some (getByte addr w be)

def memStoreByte (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) (byte : Word8) : Option (List (Word × WordLab)) := do
  let aligned := byteAlign addr
  let value ← memLoadWord memaddrs memory aligned
  match value with
  | .Word w => memStoreWord memaddrs memory aligned (.Word (setByte addr byte w be))

def getByte32 (offset : Nat) (value : Word32) (be : Bool) : Word8 :=
  let position := if be then 3 - offset % 4 else offset % 4
  BitVec.ofNat 8 (value.toNat >>> (8 * position))

def memLoad32 (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) : Option Word32 := do
  if addr.toNat % 4 != 0 then none else do
    let b0 ← memLoadByte memaddrs memory be addr
    let b1 ← memLoadByte memaddrs memory be (addr + 1)
    let b2 ← memLoadByte memaddrs memory be (addr + 2)
    let b3 ← memLoadByte memaddrs memory be (addr + 3)
    let bytes := [b0.toNat, b1.toNat, b2.toNat, b3.toNat]
    let shifts := if be then [24, 16, 8, 0] else [0, 8, 16, 24]
    some (BitVec.ofNat 32 ((bytes.zip shifts).foldl (fun total item => total ||| (item.1 <<< item.2)) 0))

def memStore32 (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) (value : Word) : Option (List (Word × WordLab)) := do
  if addr.toNat % 4 != 0 then none else do
    let source : Word32 := BitVec.ofNat 32 value.toNat
    let memory ← memStoreByte memaddrs memory be addr (getByte32 0 source be)
    let memory ← memStoreByte memaddrs memory be (addr + 1) (getByte32 1 source be)
    let memory ← memStoreByte memaddrs memory be (addr + 2) (getByte32 2 source be)
    memStoreByte memaddrs memory be (addr + 3) (getByte32 3 source be)

def readBytes (memaddrs : List Word) (memory : List (Word × WordLab))
    (be : Bool) (addr : Word) : Nat → Option (List Word8)
  | 0 => some []
  | len + 1 => do
    let byte ← memLoadByte memaddrs memory be addr
    let rest ← readBytes memaddrs memory be (addr + 1) len
    some (byte :: rest)

def writeBytes (memaddrs : List Word) (be : Bool) (addr : Word)
    (bytes : List Word8) (memory : List (Word × WordLab)) : List (Word × WordLab) :=
  match bytes with
  | [] => memory
  | byte :: rest =>
      let tailMemory := writeBytes memaddrs be (addr + 1) rest memory
      match memStoreByte memaddrs tailMemory be addr byte with
      | some updated => updated
      | none => tailMemory

structure OracleResult where
  counter : Nat
  bytes : List Word8
  event : IOEvent

def deterministicOracle (counter : Nat) (name : Name) (conf bytes : List Word8) : OracleResult :=
  let increment := counter + conf.foldl (fun total byte => total + byte.toNat) 0 + name.length
  let updated := bytes.map (fun byte => BitVec.ofNat 8 (byte.toNat + increment))
  let event : IOEvent := ⟨.ExtCall name, conf, bytes.zip updated⟩
  ⟨counter + 1, updated, event⟩

end PanZk.Pancake

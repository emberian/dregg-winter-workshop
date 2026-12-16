-- Compile the recovered read relation, with the same public output at
-- each placement. This tool reads runtime bytes, never a contract AST.
import Dreggference.Evm.ReadJaune
import PanZk.Zkvm.SemVmRegionsEmit

open Dreggference.Evm Dreggference.Evm.Lift PanZk.Zkvm.SemVmRegionsEmit

inductive Use where
  | member | bounds | joint | opened
  deriving BEq

def compileRead (base : UInt8) (mode : Use) (name : String) : SemBook :=
  let region := SP.region 0 name 2 do
    let one ← SP.const 1#64
    let zeroWord ← SP.const 0#64
    let lower ← SP.arg0
    let upper ← SP.arg1
    let (a, b, c, d) ← SP.hashRead one zeroWord
    let two ← SP.const 2#64
    let (h0,h1,h2,h3) ← SP.hashRead one two
    let four ← SP.const 4#64
    let (value, pad) ← SP.consRead one four
    SP.trapIf (← SP.neZero pad)
    if mode == .member then
      SP.trapIf (← SP.isZero value)
    else
      -- Bounds uses saturating now-age. Joint and opened take
      -- max 1 (now-age) from the independently checking consumer.
      SP.trapIf (← SP.ltu value lower)
      SP.trapIf (← SP.ltu upper value)
    let (k0,k1,k2,k3) ← if mode == .opened then
        pure (a,b,c,d)
      else do
        -- EVM uint256 is big-endian. Keccak lanes are little-endian.
        let last ← SP.const (BitVec.ofNat 64 (base.toNat <<< 56))
        SP.hash64 one [a,b,c,d,zeroWord,zeroWord,zeroWord,last]
    let (v0,v1,v2,v3) ← SP.hash64 one [k0,k1,k2,k3,value,zeroWord,zeroWord,zeroWord]
    let (r0,r1,r2,r3) ← SP.hash64 one [h0,h1,h2,h3,v0,v1,v2,v3]
    SP.hashAlloc one r0 r1 r2 r3
  { name, rootMode := .arenaHashPtr, hashKind := .keccak256, srcs := [region] }

def main (args : List String) : IO Unit := do
  let [runtime, output] := args | throw (IO.userError "Emit.lean RUNTIME OUTPUT_DIR")
  let bytes ← IO.FS.readBinFile runtime
  let flag := abiSelector32 "knownRoots(bytes32)"
  let time := abiSelector32 "rootTimestamp(bytes32)"
  let some slot := specialize bytes flag time | throw (IO.userError "incompatible storage projections")
  let some knownPC := checkedRead bytes flag slot true | throw (IO.userError "unrecognized membership suffix")
  let some stampPC := checkedRead bytes time slot false | throw (IO.userError "unrecognized timestamp suffix")
  IO.println s!"Jaune suffix checks begin at {knownPC} and {stampPC}"
  if slot.toNat ≥ 256 then throw (IO.userError "lowering currently handles one-byte mapping bases")
  for signature in ["knownRoots(bytes32)", "rootTimestamp(bytes32)", "nullifiers(bytes32)",
                    "vaultLiability(bytes32)", "targetChainFilled(bytes32)"] do
    let sel := abiSelector32 signature
    let .ok res := lift bytes sel | throw (IO.userError s!"cannot lift {signature}")
    IO.println s!"{signature}: {res.steps} steps, return at {res.returnPc}: {repr res.value}"
    if sel != time && (specialize bytes flag sel).isSome then
      throw (IO.userError "fused another mapping")
  -- Invalid control targets, short immediates, writes and a dynamic
  -- branch must not be silently interpreted as successful views.
  for bad in [#[0x60, 4, 0x56, 0x60, 0x5b, 0x60, 0x20, 0x5f, 0xf3],
              #[0x7f, 0x01], #[0x5f, 0x5f, 0x55, 0x60, 0x20, 0x5f, 0xf3],
              #[0x60, 4, 0x35, 0x60, 6, 0x57, 0x5b, 0x60, 0x20, 0x5f, 0xf3]] do
    if (lift (ByteArray.mk bad) flag).toOption.isSome then throw (IO.userError "unsafe lift")
  let dir : System.FilePath := output
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "base.txt") (toString slot.toNat)
  for (name, mode) in [("member", Use.member), ("bounds", .bounds),
                       ("joint", .joint), ("opened", .opened)] do
    let program := compileRead slot.toNat.toUInt8 mode name
    IO.FS.writeBinFile (dir / (name ++ ".sembook")) (encodeSemBook program)
  IO.println s!"one read: base {slot.toNat}, four SemVM books emitted"

import Dsig.Crypto.SmallWoodExtract
open Dsig.Crypto.SmallWood Field16 Dsig.BinField
set_option autoImplicit false

def unsigned (v : F) : Nat :=
  v.val.foldr (fun bit acc => 2*acc + if GF2.toBool bit then 1 else 0) 0

def sample (i : Nat) := word ((0x9e37 * (i + 1) + 0x67 * i * i) % 65536)

def main : IO Unit := do
  for (n,h) in [(1,1),(3,2),(7,9),(8,8),(11,4),(9,17),(34,2),(219,3)] do
    let v := (List.range n).map sample
    let seed := (List.range (n+h-1)).map (fun i => sample (i+n))
    let res := hankel v h seed
    IO.println (String.intercalate " " (([n,h] ++ (v ++ seed ++ res).map unsigned).map toString))

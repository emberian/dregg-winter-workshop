module
public meta import Lean

public meta section
open Lean Elab Term

/-- Elaborate an eight-byte ASCII protocol magic to a closed list of byte
literals. Length and equality of tags then reduce directly in the kernel. -/
elab "wire_magic%" s:str : term => do
  let chars := s.getString.toList
  unless chars.length == 8 && chars.all (fun c => c.toNat < 128) do
    throwErrorAt s "expected exactly eight ASCII bytes"
  let bytes := chars.toArray.map fun c => Syntax.mkNumLit (toString c.toNat)
  elabTerm (← `(term| ([$bytes,*] : List UInt8))) none
end

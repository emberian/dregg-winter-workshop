import Solana.Alpenglow
import Sys

/-! Historical single-voter control. Enrollment comes from the capture's
receiver policy. The independent native checker pins that public key.
The same table does not establish which epoch weight was selected. -/
def main : IO Unit := do
  let (ok, row) ← Sys.readFileStrict "captured.bin" 204
  if !ok || row.size != 204 then
    IO.println "bad fixture"
    return
  let voter : Snapshot.Voter :=
    ⟨ByteArray.empty, ByteArray.empty, Wire.u64 row 0, row.extract 8 56, ByteArray.empty, 0⟩
  let cert := Alpenglow.parse (row.extract 58 row.size)
  let signers := Alpenglow.signers (cert.finalSlot / 32) #[voter]
  if cert.error != "" || cert.finalSignatures.size != 1 then
    IO.println "bad footer"
    return
  IO.println (if Alpenglow.finalProven cert signers (Wire.u16 row 56) then "yes" else "no")

import SolanaLift.Mainnet.Transfer482625338

/-!
`solana-lift-slot ../programs/spl_token.so ../vectors/features-482625338.txt`, from
solana-lift/lean: a bank of mainnet slot 482,625,338 on which the hypotheses of
`SolanaLift.Mainnet.tx66_commit` hold.

The bank has the feature gates active at that slot (the file: one feature id per line with its
first eight bytes as a little-endian number, read from mainnet's feature accounts, whose
activation slots are at most this one), mainnet's rent sysvar, the transaction's blockhash, the
fee payer and the two token accounts as recorded before the transaction, and the token program
under the upgradeable loader, deployed at slot 419,472,000. The authority has no account, as on
mainnet. The program computes each hypothesis on it, and refuses when one fails: the mapped
layout (`fm`), the certificates (`rc`, `tc`), admission (`admit`, `unseen`), account loading
(`hload`), the rent bound (`exempt`), the loader states. It then runs `Svm.executeTxn` and
compares the accounts and the units with what mainnet recorded.
-/

open SolanaLift.Mainnet SolanaLift.Refine

/-- The token program's program-data account on mainnet,
    `3gvYRKWyXRR9xKWe1ZjPhLY5ZJRN7KDB4rFZFGoJfFk2`. -/
def programDataKey : Svm.Pubkey := (Svm.Pubkey.ofBytes? ⟨#[
  0x27, 0xf1, 0x90, 0xb1, 0xd3, 0xaf, 0x98, 0xb8, 0xce, 0x71, 0x4c, 0x44, 0xe8, 0xca, 0xdf, 0xf9,
  0xf8, 0xfc, 0x45, 0xcb, 0x8e, 0x5f, 0xac, 0x42, 0x02, 0xef, 0xf8, 0x11, 0x0d, 0x97, 0xdd, 0x37]⟩).getD default

/-- Mainnet's rent sysvar. -/
def rentData : ByteArray := ⟨#[0x0f, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf0, 0x3f, 0x32]⟩

def need (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"{what}: does not hold")
  IO.println s!"{what}: holds"

def main (args : List String) : IO Unit := do
  let [elfPath, featurePath] := args | throw (IO.userError "usage: solana-lift-slot <elf> <features>")
  let elf ← IO.FS.readBinFile elfPath
  let ids := (← IO.FS.lines featurePath).toList.filterMap fun l => (l.splitOn " ")[1]?.bind (·.toNat?)
  let gates := ids.filterMap fun n => Svm.Feature.ofIdPrefix? n.toUInt64
  let features := Svm.FeatureSet.ofList gates
  IO.println s!"{ids.length} gates active at the slot, {gates.length} of them in Svm's table"
  need "fm (mapped input layout)" (features.active .virtual_address_space_adjustments &&
    features.active .account_data_direct_mapping)
  let program : Svm.Account := 
    { lamports := 271230698, owner := Svm.Pubkey.bpfLoaderUpgradeable, executable := true, data := Svm.LoaderState.encode (.program programDataKey) }
  let header := Svm.LoaderState.encode (.programData 419472000 none)
  let programData : Svm.Account := 
    { lamports := 759682820, owner := Svm.Pubkey.bpfLoaderUpgradeable, executable := false
      data := header ++ Svm.Bytes.zeros (Svm.programdataMetadataSize - header.size) ++ elf }
  let table : List (Svm.Pubkey × Svm.Account) := [(feePayer, feePayerBefore), (sourceKey, source),
    (destinationKey, destination), (tokenProgramKey, program), (programDataKey, programData)]
  let bank : Svm.Bank :=
    { features := features
      slot := 482625338
      sysvars := ({} : Svm.SysvarCache).restoreOne Svm.Pubkey.sysvarRent 1009200 rentData
      epochStakes := .unavailable
      blockhashQueue := #[(blockhash, 5000)]
      account := fun k => (table.find? (·.1 == k)).map (·.2) }
  need "programState" (match Svm.LoaderState.decode program.data with
    | some (.program k) => k == programDataKey | _ => false)
  need "dataState, deployedBefore" (match Svm.LoaderState.decode programData.data with
    | some (.programData s _) => decide (s < bank.slot) | _ => false)
  need "dataElf" (programData.data.extract Svm.programdataMetadataSize programData.data.size == elf)
  need "notListed" (!txn.staticKeys.contains programDataKey)
  match certifyRuntime features elf with
  | .ok c => need "rc (runtime certificate), without stack gaps" (!c.prog.cfg.enableStackFrameGaps)
  | .error e => throw (IO.userError s!"rc: {e}")
  need "tc (Transfer path)" (Trjitt.Decompile.SplToken.certify elf).isOk
  need "TransferChecked path" (Trjitt.Decompile.SplToken.certifyChecked elf).isOk
  let a ← match Svm.admitTxn bank txn with
    | .ok a => pure a
    | .error _ => throw (IO.userError "admit: does not hold")
  IO.println "admit: holds"
  need "unseen" !(a.nonce.isNone && bank.alreadyProcessed txn)
  need "exempt" (decide (Svm.rentExemptMinimum a.rent 0 ≤ 28827387))
  need "hload" (Svm.loadAccounts bank txn a.keys (a.instructionContext txn 28827387).accounts
    a.budget.loadedAccountsDataSizeLimit).2.isOk
  match Svm.executeTxn bank txn with
  | .ok (.executed r none) =>
    let same (i : Nat) (x : Svm.Account) : Bool := match r.after[i]? with
      | some y => y.lamports == x.lamports && y.data == x.data && y.owner == x.owner && y.executable == x.executable
      | none => false
    need "76 units" (a.budget.unitLimit - r.cuLeft == 76)
    need "the fee payer as recorded after" (same 0 feePayerAfter)
    need "the destination as recorded after" (same 2 destinationAfter)
    need "the source as recorded after" (same 3 sourceAfter)
  | _ => throw (IO.userError "Svm.executeTxn did not execute the transaction without error")

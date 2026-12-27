-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredKvLeg
import PanZk.Zkvm.SolanaSquaredBook.SignedRights

/-!
# Multi-asset portfolio & full-key depth-64 sparse Merkle KV verifier for RV64IMC guests

Extends the proved `RvCfgLeg` 6-region verifier architecture (`ssq_rvcfg_portfolio_kv_leg_v1`,
`StateAbi ⟨4, 17⟩`, ClosingBook lane 18) with:

1. **Full `(ns : u64, rawKey : Dg)` depth-64 sparse Merkle KV with explicit presence**
   (`1 ≤ activeRows ≤ slots ≤ 8`):
   - Each opened row is 10 words `[ns, key0..3, val0..3, present]` (5 even cells).
   - The SemVM verifier derives the domain-separated 256-bit tree key natively (zero software
     hashing in the RV64IMC guest!):
     `derivedKey H ns rawKey = H ⟨portfolioKeyTag, ns, 0, 0⟩ rawKey` (`"SSQPKVK1"`).
   - Leaves carry an explicit presence bit (`present ∈ {0, 1}`; `present = 0 → val = 0`):
     `kvLeaf2 H ns rawKey val present = if present then H (derivedKey H ns rawKey) val else Dg.zero`.
     Thus a legitimate zero value (`present = true, val = Dg.zero`) is cryptographically distinct
     from absence (`present = false`), and `StorageMap<K, V>` supports arbitrary `u64` / `Word256`
     values including `0` and `2^64 - 1` keys cleanly.
   - Path index is the full 64-bit `(derivedKey H ns rawKey).a` (`depth = 64`, `2^64` addressable
     slots — uniformly distributes sequential keys `0..10^5+` across `2^64` leaves AND isolates
     distinct `(ns, rawKey)` pairs cryptographically even under a path-index collision).
   - Active rows have strictly increasing `(derivedKey H ns rawKey).a` and echo `(ns, rawKey)` on
     stdout; inactive trailing rows (`i ≥ activeRows`) must be all zero on both stdin and stdout.

2. **Dual-mode authenticated transaction binding** (`txMode ∈ {0, 1}`):
   - **Mode 0 (`Bundle`, `"SSQPKTX1"`)**: 0 bearer deltas (`numDeltas = 0`), 1–3 `(caller, account,
     action)` pairs with `action = H(params, commit(allRowNsAndKeys))`, for oracle updates, native
     SOL calls, single-SPL calls, and multi-contract bundles.
   - **Mode 1 (`Portfolio`, `SignedRights.RightsTx`)**: `1 ≤ numDeltas ≤ maxDeltas ≤ 8` multi-asset
     `OwingPort` bearer deltas `[(home[4], kind, signedDelta)]` bound to `SignedRights.saltBlocks`
     (`2 ≤ numOwners ≤ 4`, `1 ≤ numCells ≤ 32`, `callArg = RightsTx.number`, `caller = other owner`,
     and `tx` ending in `SignedRights.rightsHome`). Composing with `ClosingBook` lane 19
     (`rightsBook`) proves multi-asset atomic settlement (e.g., collateral A + borrow B + swap A↔B +
     liquidation + multi-contract composition) WITHOUT touching `solanaSquaredStepBook` or
     `custody_room.rs`'s `k=18` pin.

See `PanZk.Zkvm.SolanaSquaredPortfolioKvLegSound` for whole-book soundness, depth-64 store update
& key-isolation theorems, and `rightsTxBound_agrees_with_rightsBook`.
-/

namespace PanZk.Zkvm.SolanaSquared.PortfolioKvLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire commit)
open PanZk.Zkvm.SolanaSquared.KvLeg (equal path_of_climb)

set_option autoImplicit false

def portfolioKeyTag : Word := 0x535351504b564b31#64     -- "SSQPKVK1"
def portfolioBundleTag : Word := 0x535351504b545831#64  -- "SSQPKTX1"
def portfolioMarker : String := "SSQKV-PORTFOL-01"
def bookName : String := "ssq_rvcfg_portfolio_kv_leg_v1"

def rowWords : Nat := 10  -- [ns, key0..3, val0..3, present]
def kvDepth : Nat := 64
def pathStrideCells : Nat := 2 + 2 * kvDepth  -- 2 cells next_root + 128 cells (64 siblings) = 130
def maxSlots : Nat := 8
def maxDeltas : Nat := 8
def maxRightsOwners : Nat := 4
def maxRightsCells : Nat := 32

/-- Domain-separated 256-bit key derived natively in SemVM from `(ns, rawKey)`. -/
def derivedKey (H : Comp) (ns : Word) (rawKey : Dg) : Dg :=
  H ⟨portfolioKeyTag, ns, 0#64, 0#64⟩ rawKey

/-- Leaf digest with explicit presence (`present = false` encodes absence as `Dg.zero`;
`present = true` commits `(derivedKey H ns rawKey, value)` even when `value = Dg.zero`). -/
def kvLeaf2 (H : Comp) (ns : Word) (rawKey value : Dg) (present : Bool) : Dg :=
  if present then H (derivedKey H ns rawKey) value else Dg.zero

/-- Leaf widget with explicit presence mask `present` (`0` = absent → `Dg.zero`,
`1` = present → `H domain value`, even if `value = Dg.zero`). -/
def leafPresent (domain value z : DW) (present : W .mask) : SemM DW := do
  muxD present (← hashD domain value) z

/-- Depth-64 sparse-tree single-row update and frame theorem. -/
theorem update64 {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {f : Nat → Dg}
    {i : Nat} {v w : Dg} {siblings : List Dg} (n : siblings.length = 64)
    (hi : i < 2 ^ 64) (ht : TreeIn H Q 64 f)
    (old : RvCfgLeg.PathIn H Q v i siblings) (new : RvCfgLeg.PathIn H Q w i siblings)
    (root : RvCfgLeg.climbPath H v i siblings = treeRoot H 64 f) :
    v = f i ∧ RvCfgLeg.climbPath H w i siblings = treeRoot H 64 (set f i w) ∧
    TreeIn H Q 64 (set f i w) ∧ ∀ j, j ≠ i → set f i w j = f j := by
  rw [← n] at hi ht root
  have h := path_opens nb ht (path_of_climb hi old) (path_of_climb hi new) root
  rw [n] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2, fun _ ne => set_else ne⟩

/-- Negative tooth: two distinct `(ns, rawKey)` pairs can never open the same present leaf,
even if their 64-bit path indices `(derivedKey H ns rawKey).a` collide. -/
#tooth tooth_pkv_distinct_keys :
    ∀ {H : Comp} {Q : Asked} {ns₁ ns₂ : Word} {k₁ k₂ v₁ v₂ : Dg},
      ¬ Book.Broken H Q → (ns₁, k₁) ≠ (ns₂, k₂) →
      Q ⟨portfolioKeyTag, ns₁, 0#64, 0#64⟩ k₁ →
      Q ⟨portfolioKeyTag, ns₂, 0#64, 0#64⟩ k₂ →
      Q (derivedKey H ns₁ k₁) v₁ →
      Q (derivedKey H ns₂ k₂) v₂ →
      H (derivedKey H ns₁ k₁) v₁ ≠ H (derivedKey H ns₂ k₂) v₂ := by
  intro H Q ns₁ ns₂ k₁ k₂ v₁ v₂ nb ne q1 q2 qv1 qv2 e
  have hdk := (block_inj nb qv1 qv2 e).1
  have hpair := block_inj nb q1 q2 hdk
  exact ne (Prod.ext (congrArg Dg.b hpair.1) hpair.2)

/-- Negative tooth: a present leaf (even with `v = Dg.zero`) can never equal `Dg.zero`,
so another `(ns, rawKey)` sharing the same path index cannot overwrite it as absent. -/
#tooth tooth_pkv_nonempty_not_zero :
    ∀ {H : Comp} {Q : Asked} {ns : Word} {k v : Dg}, ¬ Book.Broken H Q →
      Q (derivedKey H ns k) v →
      H (derivedKey H ns k) v ≠ Dg.zero := by
  intro H Q ns k v nb qv
  exact block_ne_zero nb qv

/-- Negative tooth: a present zero value (`present = true, v = Dg.zero`) is cryptographically
distinct from absence (`present = false`), so `StorageMap<K, u64>` can store `Some(0)` cleanly. -/
#tooth tooth_pkv_present_zero_ne_absent :
    ∀ {H : Comp} {Q : Asked} {ns : Word} {k : Dg}, ¬ Book.Broken H Q →
      Q (derivedKey H ns k) Dg.zero →
      kvLeaf2 H ns k Dg.zero true ≠ kvLeaf2 H ns k Dg.zero false := by
  intro H Q ns k nb qz
  simpa [kvLeaf2] using block_ne_zero nb qz

#assert_std_axioms update64 tooth_pkv_distinct_keys tooth_pkv_nonempty_not_zero
  tooth_pkv_present_zero_ne_absent

/-- Mode 0 (`Bundle`, `"SSQPKTX1"`): 1–3 `(caller, account, action)` pairs with unique roles
and zero exits, matching `KvLeg.checkTx` under the portfolio bundle tag. -/
def checkBundleTx (manifest : Wire) (tx caller account action z : DW) : SemM Unit := do
  let (count, index) ← consReadW manifest.toConsPtr
  requireLtW index count
  requireLtW count (← constW 4#64)
  let tag ← constW portfolioBundleTag
  let salt ← readD (← addKW manifest 2#64)
  let mut digest ← chainM z [⟨tag, count, z.a, z.a⟩, salt]
  let mut pairs : Array (DW × DW × W .mask) := #[]
  for i in [:3] do
    let j ← constW (BitVec.ofNat 64 i)
    let active ← ltW j count
    let chosen ← eqW j index
    let p ← addKW manifest (BitVec.ofNat 64 (4 + 6 * i))
    let who ← readD p
    let acct ← readD (← addKW p 2#64)
    let args ← readD (← addKW p 4#64)
    whenW active (do
      requireW (← ~w (← equal who acct))
      requireW (← ~w (← equal who account))
      requireW (← ~w (← equal acct caller))
      requireEqW (← equal acct account) chosen
      requireEqW (← equal who caller) chosen)
    whenW chosen (sameD args action)
    let item ← hashD (← hashD who acct) args
    digest ← muxD active (← hashD digest item) digest
    pairs := pairs.push (who, acct, active)
  let mut name ← hashD z (← hashD digest z)
  for (who, acct, active) in pairs do
    name ← muxD active (← chainM name [who, acct]) name
  sameD tx name

/-- Mode 1 (`Portfolio`, `SignedRights.RightsTx`): verifies that `tx` is a zero-exit `RightsTx`
ending in `SignedRights.rightsHome`, whose signed record (`SignedRights.saltBlocks`) binds:
- `number == callArg`,
- `account` at `myIdx` with rights digest `myRights`,
- `caller` (`≠ account`) at `callerIdx ≠ myIdx` as an authenticated counterparty owner, and
- `1 ≤ numCells ≤ 32` cell keys before `rightsHome`. -/
def checkRightsTx (manifest : Wire) (tx caller account myRights z : DW) (callArg : Wire) : SemM Unit := do
  let (numOwners, myIdx) ← consReadW manifest.toConsPtr
  let (callerIdx, numCells) ← consReadW (← addKW manifest 1#64).toConsPtr
  let (number, cellsPtr) ← consReadW (← addKW manifest 2#64).toConsPtr
  requireLeW (← constW 2#64) numOwners
  requireLtW numOwners (← constW 5#64)
  requireLtW myIdx numOwners
  requireLtW callerIdx numOwners
  requireW (← ~w (← eqW callerIdx myIdx))
  requireW (← neZeroW numCells)
  requireLtW numCells (← constW 33#64)
  requireEqW number callArg
  requireW (← ~w (← equal caller account))
  let recTag ← constW 26#64
  let mut salt ← hashD z ⟨recTag, number, z.a, z.a⟩
  let mut owners : Array (DW × W .mask) := #[]
  for i in [:4] do
    let j ← constW (BitVec.ofNat 64 i)
    let active ← ltW j numOwners
    let isMe ← eqW j myIdx
    let isCaller ← eqW j callerIdx
    let p ← addKW manifest (BitVec.ofNat 64 (4 + 4 * i))
    let oKey ← readD p
    let oRights ← readD (← addKW p 2#64)
    whenW isMe (do
      sameD oKey account
      sameD oRights myRights)
    whenW isCaller (sameD oKey caller)
    let nextSalt ← chainM salt [oKey, oRights]
    salt ← muxD active nextSalt salt
    owners := owners.push (oKey, active)
  let mut names ← hashD z (← hashD salt z)
  for (oKey, active) in owners do
    let nextNames ← hashD names oKey
    names ← muxD active nextNames names
  for k in [:32] do
    let j ← constW (BitVec.ofNat 64 k)
    let active ← ltW j numCells
    let cp ← addKW cellsPtr (BitVec.ofNat 64 (2 * k))
    let cKey ← readD cp
    let nextNames ← hashD names cKey
    names ← muxD active nextNames names
  let rkTag ← constW 28#64
  let plainTag ← constW tagPlain
  let rHome ← chainM z [⟨rkTag, z.a, z.a, z.a⟩, z, z, ⟨plainTag, z.a, z.a, z.a⟩]
  let finalTx ← hashD names rHome
  sameD finalTx tx

abbrev blockW (f : Nat → Wire) (i : Nat) : DW :=
  ⟨f i, f (i + 1), f (i + 2), f (i + 3)⟩

/-- Fold active portfolio deltas (`home[4], kind, signed_delta`) into `myRights` and require zero padding. -/
def foldDeltas (deltas : Nat) (suffix : List Wire) (zero numDeltas : Wire) : SemM DW := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let suf := fun i => suffix.getD i zero
  let mut myRights := z
  for j in [:deltas] do
    let jW ← constW (BitVec.ofNat 64 j)
    let active ← ltW jW numDeltas
    let inactive ← ~w active
    let off := 12 + 6 * j
    let dHome := blockW suf off
    let dKind := suf (off + 4)
    let dAmt := suf (off + 5)
    whenW active (do
      requireW (← neZeroW dAmt)
      smallM dAmt)
    whenW inactive (do
      sameD dHome z
      requireEqW dKind zero
      requireEqW dAmt zero)
    let nextRights ← chainM myRights [dHome, ⟨dKind, dAmt, zero, zero⟩]
    myRights ← muxD active nextRights myRights
  return myRights

/-- Verify one active depth-64 sparse Merkle KV row transition. -/
def verifyActiveRow (i : Nat) (inNs : Wire) (inKey inVal : DW) (inPresW outNs : Wire)
    (outKey outVal : DW) (outPresW zero one region depth prevPath p : Wire)
    (root next dKey : DW) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  if i > 0 then requireLtW prevPath dKey.a
  requireEqW outNs inNs
  sameD outKey inKey
  let inPres0 ← eqW inPresW zero
  let inPres1 ← eqW inPresW one
  requireW (← inPres0 ||w inPres1)
  whenW inPres0 (sameD inVal z)
  let outPres0 ← eqW outPresW zero
  let outPres1 ← eqW outPresW one
  requireW (← outPres0 ||w outPres1)
  whenW outPres0 (sameD outVal z)
  let siblings ← addKW p 2#64
  let oldL ← leafPresent dKey inVal z inPres1
  let newL ← leafPresent dKey outVal z outPres1
  let _ ← callW region siblings depth (oldL.wires ++ [dKey.a] ++ root.wires)
  let _ ← callW region siblings depth (newL.wires ++ [dKey.a] ++ next.wires)
  pure ()

/-- Authenticate depth-64 `(ns, rawKey)` sparse Merkle openings across all `slots` rows. -/
def verifyKvRows (slots : Nat) (input output : List Wire) (zero one activeRows paths : Wire)
    (initRoot : DW) : SemM DW := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let atW := fun i => input.getD i zero
  let out := fun i => output.getD i zero
  let keyTagW ← constW portfolioKeyTag
  let region ← constW (BitVec.ofNat 64 RvCfgLeg.merkleId)
  let depth ← constW (BitVec.ofNat 64 kvDepth)
  let mut root := initRoot
  let mut prevPath := zero
  for i in [:slots] do
    let iW ← constW (BitVec.ofNat 64 i)
    let active ← ltW iW activeRows
    let inactive ← ~w active
    let inNs := atW (rowWords * i)
    let inKey := blockW atW (rowWords * i + 1)
    let inVal := blockW atW (rowWords * i + 5)
    let inPresW := atW (rowWords * i + 9)
    let outNs := out (rowWords * i)
    let outKey := blockW out (rowWords * i + 1)
    let outVal := blockW out (rowWords * i + 5)
    let outPresW := out (rowWords * i + 9)
    let p ← addKW paths (BitVec.ofNat 64 (pathStrideCells * i))
    let next ← withGuard active (readD p)
    let dKey ← withGuard active (hashD ⟨keyTagW, inNs, zero, zero⟩ inKey)
    whenW active (verifyActiveRow i inNs inKey inVal inPresW outNs outKey outVal outPresW
      zero one region depth prevPath p root next dKey)
    whenW inactive (do
      requireEqW inNs zero
      sameD inKey z
      sameD inVal z
      requireEqW inPresW zero
      requireEqW outNs zero
      sameD outKey z
      sameD outVal z
      requireEqW outPresW zero)
    root ← muxD active next root
    prevPath ← muxW active dKey.a prevPath
  return root

/-- Full `StateCheck` hook plugged into `RvCfgLeg.entryProg`:
- stdin layout (`8 * (10 * slots + 26 + 6 * deltas)` bytes):
  `rows[slots]` (`10 * slots`: `[ns, key0..3, val0..3, present]`) ++ `place[14]` ++ `caller[4]` ++
  `params[4]` ++ `meta[4]` ++ `deltas[deltas]` (`6 * deltas`)
- stdout layout (`8 * (10 * slots + 2)` bytes):
  `rows_out[slots]` (`10 * slots`: `[ns, key0..3, new_val0..3, new_present]`) ++ `[lamports, amount]`
- heap cell 6: `(pathsPtr, manifestPtr)`, both even-cell aligned. -/
def check (slots deltas : Nat) (asset : UInt64) : RvCfgLeg.StateCheck := fun ptr len input output => do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let n := rowWords * slots
  let atW := fun i => input.getD i zero
  let out := fun i => output.getD i zero
  -- `n + 14` is always even (`10 * slots + 14 = 2 * (5 * slots + 7)`).
  let suffixWords := 12 + 6 * deltas
  requireEqW len (← constW (BitVec.ofNat 64 (8 * (n + RvCfgLeg.placeWords + suffixWords))))
  let suffixPtr ← addKW ptr (BitVec.ofNat 64 (5 * slots + 7))
  let suffix ← RvCfgLeg.readWords suffixPtr suffixWords
  let suf := fun i => suffix.getD i zero
  let caller := blockW suf 0
  let params := blockW suf 4
  let txMode := suf 8
  let numDeltas := suf 9
  let activeRows := suf 10
  let reserved := suf 11
  requireEqW params.a (← constW asset.toBitVec)
  requireEqW params.b (out n)
  requireEqW params.c (out (n + 1))
  requireEqW reserved zero
  -- `txMode ∈ {0, 1}` and `1 ≤ activeRows ≤ slots`.
  let isBundleMode ← eqW txMode zero
  let isPortMode ← eqW txMode one
  requireW (← isBundleMode ||w isPortMode)
  requireW (← neZeroW activeRows)
  requireLeW activeRows (← constW (BitVec.ofNat 64 slots))
  let myRights ← foldDeltas deltas suffix zero numDeltas
  let (paths, manifest) ← consReadW (← constW 6#64).toConsPtr
  let tx := blockW atW n
  let account := blockW atW (n + 6)
  -- Mode 0: Bundle (`SSQPKTX1`, zero bearer deltas).
  let allKeys := (List.range slots).flatMap fun i =>
    [atW (rowWords * i), atW (rowWords * i + 1), atW (rowWords * i + 2),
     atW (rowWords * i + 3), atW (rowWords * i + 4)]
  let keysCommit ← commit allKeys zero
  let action ← hashD params keysCommit
  whenW isBundleMode (do
    requireEqW numDeltas zero
    checkBundleTx manifest tx caller account action z)
  -- Mode 1: Portfolio (`SignedRights.RightsTx`, `1 ≤ numDeltas ≤ deltas`).
  whenW isPortMode (do
    requireW (← neZeroW numDeltas)
    requireLeW numDeltas (← constW (BitVec.ofNat 64 deltas))
    checkRightsTx manifest tx caller account myRights z params.d)
  verifyKvRows slots input output zero one activeRows paths (dwAt 2)

def emit (key mosvk : String) (slots deltas : Nat) (asset : UInt64) (dest : String) : IO Unit := do
  unless 1 ≤ slots && slots ≤ maxSlots do
    throw (IO.userError "expected 1..8 touched slots")
  unless 1 ≤ deltas && deltas ≤ maxDeltas do
    throw (IO.userError "expected 1..8 max portfolio deltas")
  RvCfgLeg.emit key mosvk (rowWords * slots) dest (some asset) (some (check slots deltas asset))
    (some bookName) (some portfolioMarker)

end PanZk.Zkvm.SolanaSquared.PortfolioKvLeg

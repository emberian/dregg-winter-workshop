-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.Auth
import PanZk.Zkvm.DirectoryEditChild.Rounds
import PanZk.Zkvm.DirectoryEditChild.WebClaim
import PanZk.Zkvm.DirectoryEdit
import PanZk.Zkvm.CredentialGateChild

/-!
# Pinned Directory Edit Receiver (`editPin`)

24-region transparent SemVM state book (`StateAbi ⟨4, 0⟩`, entry `id = 0`) invoked by
`SolanaSquaredDirectoryLeg.entryM .edit` via `requireChildM`:
- Region `0` (`editEntrySrc`): opens the pinned `config` / `authority` / `dirAuthority =
  chain H [commitD50 H toprfKey, commitD50 H home, treasury, ⟨leasePrice, maxTerm, graceSlots, 0⟩,
  roster.commit H]` (preserving `ChainIn H Q`), authenticates both 397-byte `DRGDIR/STATE/v3`
  preimages (`hash397M` + `extractStateFieldsM`), verifies the constant-shape gap/record/queue/nullifier
  tree, receipt chain, record leaf, lease term / grace renewal / post-grace replacement /
  atomic StepBook lease payment (`tx = leasePaidTx`), statement, and `DRGDIR/EDIT/v1` digest
  `w[16..20]` transitions (`checkActionTreesM`), verifies FIPS 204 ML-DSA-44 signatures, 1,312-byte
  `pk` key/pin bindings, and `DRGCER04` threshold TOPRF issuance receipt certificates
  (`checkEditAuthM` under `withGuard needsSig` for `Register`, `EnqueueForced`, `DrainForced`,
  and `Update`), and settles to `H post fact`.
- Regions `1..16` (`MlDsa44Book.mldsa44Srcs`): FIPS 204 ML-DSA-44 verifier sharing the same
  12-round Keccak-p[1600,12] hash port (`mlDsaIsPerm_of_bookIsPerm`).
- Region `17` (`ts12SpongeSrc`), Region `18` (`pkShiftMatchSrc`), and Region `19` (`receiptLoopSrc`):
  10/11-block TurboSHAKE12 sponge, aligned/shifted 1,312-byte `pk` stream matcher, and
  `2 ≤ t ≤ N ≤ 10` threshold TOPRF issuance receipt verifier.

- Regions `20`, `21` and `22` (`climbSrc`, `spendSrc`, `emptySrc`): the climbs of the trees, two levels of a path of 32 and one
  of the pair of 256 a lane, and the levels of an empty tree. What a proof of this book costs to check goes by the words of its regions.

Scope and limits:
- Proves `ScopedSecret` (`mode = 0`), `ScopedPublic` (`mode = 1`), and `GlobalHandle` (`mode = 2`)
  registrations, forced enqueues, forced drains (acceptance, post-grace in-place replacement,
  and disjoint `KeyTaken`/`FeeSpent`/`LeaseOver` refusals), owner updates (including unpaid active
  updates and paid renewals through the pinned grace window), and clock advances (`AdvanceClock`).
- For `GlobalHandle` (`mode = 2`), the TOPRF seats check the Slab proof of the handle off-ledger;
  this child proves that at least `threshold` distinct seats of the pinned roster (`2 ≤ t ≤ N ≤ 10`)
  signed `DRGTOPRF/ISSUED/v4` (requiring at least one honest seat in any threshold, as in
  `oblivious-naming/src/toprf/v4/issuance.rs`). The `receiptRoster` commitment is computed
  deterministically from `ToprfPublicParams` (whose hash is `toprfKey`) by both node and wallet.
  Active execution counts of `sig44Src` and `ts12SpongeSrc` follow the number of set bits in `q`
  (visible in the trace counts), while `edit_child_room()` pins one constant verifier room ceiling
  sized for the worst case `t = N = 10` (`11` ML-DSA-44 verifications).
- The emitted receiver refuses `WebAttested` (mode 3). The separate, uninstalled
  `webEditChildBook` opens a sixth directory authority block (web policy). Its
  eleventh fact block is a mandatory nonzero web claim for mode 3 registration,
  enqueue or drain and zero otherwise. Only those three operations in mode 3
  defer authorization to a second receiver. Updates retain owner signatures.
- `ActionTreesOk` establishes root transitions on the authenticated 397-byte state preimages
  and `DirectoryMeta` commitments; there is not yet a mechanized theorem equating `ActionTreesOk`
  to `ObliviousDirectoryAccount.directoryStep` on a decoded directory value.

Soundness theorems (standard axioms only, 0 `sorry`):
- `directoryEditChild_run`: whole-book `BookSem` soundness via `prove_sembook_all_records`.
- `directoryEditChild_verified` and `#tooth tooth_edit_child_binds_pin_trees_and_mldsa44`:
  pin-to-proof inversion from `dgAt r.carry 4` (account config pin) and `r.ret` (settled root
  carrying `w[0..20]`) concluding either `Book.Broken H Q` or exact `ActionTreesOk` +
  `EditAuthOk` (`mldsa44Pure` + `principalPin`/`scopedSecretKey`/`hashSpubKey`/`GlobalCertOk`)
  for those pinned `(toprfKey, home, leaseCfg, roster, post, a, b, meta0, meta1, w[0..20])`.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire Frame commitM commitM_bwp)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Canonical Node d50Zero checkCanonicalM checkCanonicalM_bwp zeroNodeM zeroNodeM_bwp)
open PanZk.Zkvm.SolanaSquared.CredentialGateChild (circuitVk constantKey_bwp)
open PanZk.Zkvm.MlDsaBook (wd cellsW bwp_cellsW vs cZeta cSig zetaC)
open PanZk.Zkvm.MlDsa44Book (sig44C mldsa44Srcs mldsa44RegionContract mldsa44Regions_satisfy)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- Entry region id of `directoryEditChildBook`. -/
def editEntryId : Nat := 0

/-- Entry region (`id = 0`, `StateAbi ⟨4, 0⟩`) of the pinned directory edit receiver.

Heap layout (2 words per cons cell):
- Cells `0..32` (`64` words = `block 0..15`):
  - `0`: `tx`, `1`: `key`, `2`: `⟨nonce, slot, 0, before⟩`, where `before` is the clock of the state before
  - `3`: `authority`, `4`: `editPin`, `5`: `gatePin`, `6`: `studioPin`
  - `7`: `directory`, `8`: `studio`, `9`: `doors`
  - `10`: `meta0`, `11`: `meta1`, `12`: `inst`
  - `13`: `dirAuthority` (`= chain H [commitD50 H toprfKey, commitD50 H home, treasury, ⟨leasePrice, maxTerm, graceSlots, 0⟩, roster.commit H]`)
  - `14`: `credShape`, `15`: `post`
- Cells `32..92` (`120` words = `e[0..120]`):
  - `e[0..20]`: `w[0..20]` (`DirectoryEdit` public words)
  - `e[20..70]`: `pre_397` (`50` words of pre-state `DRGDIR/STATE/v3`, clock zeroed)
  - `e[70..120]`: `post_397` (`50` words of post-state `DRGDIR/STATE/v3`, clock zeroed)
- Cells `92..124` (`64` words = `m[0..64]`): `meta0` (`32` w), `meta1` (`32` w)
- Cells `124..192` (`136` words = `aw[0..136]`):
  - `aw[0..60]`: `ActionW`
  - `aw[60..100]`: `QueueW`
  - `aw[100..107]`: `home` (`Node`, canonical 50 B, pinned into `dirAuthority`)
  - `aw[107..114]`: `spubPath` (`Node`, 50 B, Mode 1 `ScopedPublic` path)
  - `aw[114..118]`: `rootsPtr`, `mlDsaBase`, `pkBufPtr`, `pkOutPtr`
  - `aw[118..122]`: `treasury` (`DW`, pinned into `dirAuthority`)
  - `aw[122..125]`: `leasePrice`, `maxTerm`, `graceSlots` (pinned into `dirAuthority`)
  - `aw[125..129]`: `payerKey` (`DW`, leg 0 of atomic lease payment tx)
  - `aw[129..133]`: `paySaltSeed` (`DW`, salt seed for `paySalt = H (commitD50 stmt) paySaltSeed`)
- Cells `192..216` (`48` words = `rw[0..48]` at `rkPtr = 192`):
  - `rw[0..40]`: `rk[0..9]` (`10 × 4` words of `ts12Perm32(receipt_keys[i])`, pinned into `roster.commit`)
  - `rw[40]`: `threshold`, `rw[41]`: `totalSeats` (pinned into `roster.commit`)
  - `rw[42]`: `rcptQ` (`u16` signer bitmask), `rw[43]`: `rcptArenaBase`
  - `rw[44..48]`: `rcptDigest` (`32` B issuance proof digest from `DRGCER04`)
- Cells `216..552` (`336` cells = `672` words): `gapPath`, `freePath`, `recPath` (`3 × 32 × 7`)
- Cells `552..776` (`224` cells = `448` words): `qPath`, `qNextPath` (`2 × 32 × 7`)
- Cells `776..1288` (`512` cells = `1024` words): `nfSib` (`256 × 4`)
- The uninstalled web variant reads four more cells at `1288..1292` for
  `webC` (sixth directory authority block) and the identity. It places the
  following arenas at `1292..`. The emitted variant reads no such cells.
- Cells `1288..` in the emitted variant: NTT roots (`rootsPtr`), primary ML-DSA-44 arena (`mlDsaBase`), `pk` sponge
  input (`pkBufPtr`, 94 cells) and output (`pkOutPtr`, 121 cells) buffers, and up to `10`
  contiguous `19150`-cell receipt seat arenas starting at `rcptArenaBase`. -/
def editEntryForM (web : Bool) : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let hdr ← cellsM zero 32
  let x := fun (i : Nat) => hdr.toArray[i]?.getD zero
  let block := fun (i : Nat) => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
  let z : DW := ⟨zero, zero, zero, zero⟩
  let cfg ← chainM z [block 3, block 4, block 5, block 6]
  sameD cfg (dwAt 6)
  let auth ← chainM z [block 13, block 14]
  sameD auth (block 3)
  let pre ← commitM (block 7) (block 8) (block 9) cfg
  let bound ← chainM pre [block 12, block 0, block 1, ⟨x 8, x 9, one, zero⟩]
  sameD bound (dwAt 2)
  -- Read `w[0..20]`, `pre_397`, `post_397` (`cells 32..92`)
  let eList ← cellsM (← constW 32#64) 60
  let e := fun (i : Nat) => eList.toArray[i]?.getD zero
  let preWs := fun (i : Nat) => e (20 + i)
  let postWs := fun (i : Nat) => e (70 + i)
  requireEqW (x 9) (e 2)
  let a ← hash397M preWs (x 11) zero
  let b ← hash397M postWs (e 2) zero
  let sf0 ← extractStateFieldsM preWs zero
  let sf1 ← extractStateFieldsM postWs zero
  -- Check immutable `DRGDIR/STATE/v3` fields (`toprfKey`, `epoch`, `batchSeq`, `window`)
  sameNodeWhenM (← trueW) sf1.toprfKey sf0.toprfKey
  requireEqW (← extractWordM preWs 265) (← extractWordM postWs 265)
  requireEqW (← extractWordM preWs 273) (← extractWordM postWs 273)
  requireEqW sf0.window sf1.window
  -- The state before may have an older clock than the edit begins with, as after a tick, where the queue is empty.
  let still ← eqW (x 11) (e 1)
  let drained ← eqNodeMaskM sf0.queueHead (← zeroNodeM)
  requireW (← orW still drained)
  requireLeW (x 11) (e 1)
  -- Read `ActionW`, `QueueW`, `home`, `spubPath`, auth pointers, lease policy, and payment witness (`cells 124..192`)
  let awList ← cellsM (← constW 124#64) 68
  let aw := fun (i : Nat) => awList.toArray[i]?.getD zero
  let act := actionAt aw 0
  let qw := queueAt aw 60
  let home := nodeAt aw 100
  let spubPath := nodeAt aw 107
  let rootsPtr := aw 114
  let mlDsaBase := aw 115
  let pkBufPtr := aw 116
  let pkOutPtr := aw 117
  let leaseCfg : LeaseCfgW :=
    { treasury := dwFrom aw 118, leasePrice := aw 122, maxTerm := aw 123, graceSlots := aw 124 }
  let payW : PayW :=
    { tx := block 0, dirKey := block 1, payerKey := dwFrom aw 125, paySaltSeed := dwFrom aw 129 }
  -- Read `DRGCER04` receipt roster & certificate header (`cells 192..216` via `cellsW` for exact heap binding)
  let rkPtr ← constW 192#64
  let rwList ← cellsW rkPtr 0 24
  let rw := fun (i : Nat) => rwList.getD i zero
  let roster : ReceiptRosterW :=
    { threshold := rw 40
      totalSeats := rw 41
      rk := fun i => ⟨rw (4 * i.val), rw (4 * i.val + 1), rw (4 * i.val + 2), rw (4 * i.val + 3)⟩ }
  let rcptQ := rw 42
  let rcptArenaBase := rw 43
  let rcptDigest : DW := ⟨rw 44, rw 45, rw 46, rw 47⟩
  -- Pin `toprfKey`, `home`, `leaseCfg`, and `roster` into `dirAuthority`
  checkCanonicalM home
  let topC ← commitD50M sf0.toprfKey zero
  let homeC ← commitD50M home zero
  let rosterC ← chainM z (⟨roster.threshold, roster.totalSeats, zero, zero⟩ :: (List.finRange 10).map roster.rk)
  let webInputs ← webInputsM web zero
  let dirAuth ← chainM z ([topC, homeC, leaseCfg.treasury,
    ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, zero⟩, rosterC] ++ webTail web webInputs.1)
  sameD dirAuth (block 13)
  -- Bind pre/post directory leaves & frames
  let dirPre ← hashD a (block 10)
  sameD (block 7) dirPre
  let dirPost ← hashD b (block 11)
  let post ← commitM dirPost (block 8) (block 9) cfg
  sameD (block 15) post
  -- Open `meta0` and `meta1` (`cells 92..124`)
  let mList ← cellsM (← constW 92#64) 32
  let m := fun (i : Nat) => mList.toArray[i]?.getD zero
  let m0 := metaAt m 0
  let m1 := metaAt m 32
  openMetaM (block 10) m0 zero
  openMetaM (block 11) m1 zero
  requireEqW m0.liveCount (e 14)
  requireEqW m1.liveCount (e 15)
  requireEqW m1.metaSlot (e 2)
  requireEqW m0.mailCount m1.mailCount
  sameD m0.mailRoot m1.mailRoot
  let v2Next ← hashD m0.v2Chain ⟨e 16, e 17, e 18, e 19⟩
  sameD m1.v2Chain v2Next
  -- The siblings of the climbs stay in the heap (`cells 216..1288`), where the regions 20 and 21 read them.
  -- Verify trees, queue, receipts, record leaves, lease policy/payment, statements, and `DRGDIR/EDIT/v1`
  let stmt ← checkActionTreesForM web home leaseCfg payW e sf0 sf1 m0 m1 act qw 216#64 328#64 440#64 552#64 664#64 776#64 zero one
  -- Verify FIPS 204 ML-DSA-44 signature, 1,312-byte `pk` key/pin binding, and `DRGCER04` receipt quorum
  let debt ← webDebtM web (e 0) act.mode act.nameKey stmt webInputs.2 zero
  checkEditAuthM debt.1 act.mode sf0.toprfKey stmt act.nameKey spubPath act.oldOwnerPin
    roster rkPtr rcptQ rcptArenaBase rcptDigest rootsPtr mlDsaBase pkBufPtr pkOutPtr zero one
  -- Recompute `fact` and settle to `H post fact`
  let editVk ← Mosaic.constantKey PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit
  let fact ← chainM z ([
    editVk, a, b, block 10, block 11,
    ⟨e 0, e 1, e 2, e 3⟩, ⟨e 4, e 5, e 6, e 7⟩, ⟨e 8, e 9, e 10, e 11⟩,
    ⟨e 12, e 13, e 14, e 15⟩, ⟨e 16, e 17, e 18, e 19⟩] ++ webTail web debt.2)
  let settled ← hashD (block 15) fact
  let rootPtr ← allocD settled
  let retCell ← consAllocW rootPtr.fromHashPtr zero
  pure retCell.fromConsPtr

/-- Entry `SemSrc` (`id = 0`, `ncarry = 8`). -/
def editEntrySrcFor (web : Bool) : SemSrc :=
  SemM.regionC editEntryId "directory_edit_child" 1 8 (editEntryForM web)

/-- The regions of the book, by number. -/
def editSrcsFor (web : Bool) : List SemSrc :=
  [editEntrySrcFor web] ++ (dirSpongeSrc :: mldsa44Srcs.tail) ++ [ts12SpongeSrc, pkShiftMatchSrc, receiptLoopSrc, climbSrc, spendSrc, emptySrc, roundsSrc]

/-- The complete 24-region pinned directory edit child book (`StateAbi ⟨4, 0⟩`):
entry `0` + ML-DSA-44 verifier `1..16` + TurboSHAKE12 PK sponge `17` +
PK matcher `18` + `DRGCER04` receipt loop `19` + the climbs `20` and `21` + the empty tree `22` +
the rounds that region `1` calls, `23`. -/
def editChildBookFor (web : Bool) : SemBook :=
  { name := "ssq_directory_edit_child"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := editSrcsFor web }

abbrev editEntryM := editEntryForM false
abbrev editEntrySrc := editEntrySrcFor false
abbrev directoryEditChildBook := editChildBookFor false

/-- For the two-receiver leg only. No emitter or registry entry selects this book. -/
abbrev webEditChildBook := editChildBookFor true

/-- Emit `directory_edit_child.semstate` after checking all region costs, unique IDs, and well-formedness. -/
def emit (dir : String) : IO Unit := do
  let b := directoryEditChildBook
  unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
      b.srcs.any (fun src => src.regionId == editEntryId) &&
      b.regions.all (fun r => decide (SemVmLinks.RegionWF b r)) do
    throw (IO.userError "invalid directory_edit_child state book")
  IO.FS.writeBinFile s!"{dir}/directory_edit_child.semstate" (encodeStateBook b ⟨4, 0⟩)

/-- Witness data extracted from an accepted execution of `directoryEditChildBook` at entry region `0`. -/
structure EditChildWitness where
  toprfKey : D50
  home : D50
  leaseCfg : LeaseCfgVal
  roster : ReceiptRosterVal
  webC : Dg
  webIdentity : Dg
  webDue : Dg
  credShape : Dg
  editPin : Dg
  gatePin : Dg
  studioPin : Dg
  pre : Frame
  meta0Dg : Dg
  meta1Dg : Dg
  post : Dg
  inst : Dg
  tx : Dg
  key : Dg
  payerKey : Dg
  paySaltSeed : Dg
  nonce : Word
  slot : Word
  /-- The clock of the state before. -/
  before : Word
  w : Nat → Word
  pre397 : Nat → Word
  post397 : Nat → Word
  m0 : DirectoryMeta
  m1 : DirectoryMeta
  act : ActionVal
  qw : QueueVal
  stmt : D50
  spubPath : D50
  mlDsaBase : Word
  gapPath : List D50
  freePath : List D50
  recPath : List D50
  qPath : List D50
  qNextPath : List D50
  nfPath : List Dg

/-- Proof obligations satisfied by `run : EditChildWitness`, preserving `ChainIn H Q` witnesses
for pin-to-proof inversion (E5). -/
structure EditProofFor (web : Bool) (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap)
    (boundRoot cfgRoot : Dg) (retWord : Word) (run : EditChildWitness) : Prop where
  canToprf : Canonical run.toprfKey
  canHome : Canonical run.home
  cfgVal : cfgRoot = chain H [chain H [chain H ([commitD50 H run.toprfKey, commitD50 H run.home,
    run.leaseCfg.treasury, ⟨run.leaseCfg.leasePrice, run.leaseCfg.maxTerm, run.leaseCfg.graceSlots, 0#64⟩,
    run.roster.commit H] ++ webTail web run.webC), run.credShape], run.editPin, run.gatePin, run.studioPin]
  cfgChain : ChainIn H Q Dg.zero [chain H [chain H ([commitD50 H run.toprfKey, commitD50 H run.home,
    run.leaseCfg.treasury, ⟨run.leaseCfg.leasePrice, run.leaseCfg.maxTerm, run.leaseCfg.graceSlots, 0#64⟩,
    run.roster.commit H] ++ webTail web run.webC), run.credShape], run.editPin, run.gatePin, run.studioPin]
  authChain : ChainIn H Q Dg.zero [chain H ([commitD50 H run.toprfKey, commitD50 H run.home,
    run.leaseCfg.treasury, ⟨run.leaseCfg.leasePrice, run.leaseCfg.maxTerm, run.leaseCfg.graceSlots, 0#64⟩,
    run.roster.commit H] ++ webTail web run.webC), run.credShape]
  dirAuthChain : ChainIn H Q Dg.zero ([commitD50 H run.toprfKey, commitD50 H run.home,
    run.leaseCfg.treasury, ⟨run.leaseCfg.leasePrice, run.leaseCfg.maxTerm, run.leaseCfg.graceSlots, 0#64⟩,
    run.roster.commit H] ++ webTail web run.webC)
  rosterChain : ChainIn H Q Dg.zero (⟨run.roster.threshold, run.roster.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map run.roster.rk)
  toprfAsked : Q ⟨run.toprfKey.a, run.toprfKey.b, run.toprfKey.c, run.toprfKey.d⟩ ⟨run.toprfKey.e, run.toprfKey.f, run.toprfKey.g, 0#64⟩
  homeAsked : Q ⟨run.home.a, run.home.b, run.home.c, run.home.d⟩ ⟨run.home.e, run.home.f, run.home.g, 0#64⟩
  preCfg : run.pre.config = cfgRoot
  boundVal : boundRoot = chainFrom H (run.pre.commit H) [run.inst, run.tx, run.key, ⟨run.nonce, run.slot, 1#64, 0#64⟩]
  boundChain : ChainIn H Q (run.pre.commit H) [run.inst, run.tx, run.key, ⟨run.nonce, run.slot, 1#64, 0#64⟩]
  slotEq : run.slot = run.w 2
  validPre : ValidPreimage397 run.pre397
  validPost : ValidPreimage397 run.post397
  sf0Top : (extractStateFields run.pre397).toprfKey = run.toprfKey
  sf1Top : (extractStateFields run.post397).toprfKey = run.toprfKey
  sf0Wheel : (extractStateFields run.pre397).wheel = d50Zero
  sf1Wheel : (extractStateFields run.post397).wheel = d50Zero
  epochEq : extractWord run.pre397 265 = extractWord run.post397 265
  batchSeqEq : extractWord run.pre397 273 = extractWord run.post397 273
  windowEq : (extractStateFields run.pre397).window = (extractStateFields run.post397).window
  windowPos : 0 < (extractStateFields run.pre397).window.toNat
  /-- The edit begins at the slot `w 1`: the state's own, or a later one that a tick over an empty queue would bring. -/
  ticked : run.before.toNat ≤ (run.w 1).toNat ∧ (run.before = run.w 1 ∨ (extractStateFields run.pre397).queueHead = d50Zero)
  dirPre : run.pre.directory = H (hash397 P run.pre397 run.before) run.meta0Dg
  postVal : run.post = (Frame.mk (H (hash397 P run.post397 (run.w 2)) run.meta1Dg) run.pre.studio run.pre.doors cfgRoot).commit H
  canG0 : Canonical run.m0.gapRoot
  canR0 : Canonical run.m0.recRoot
  meta0Val : run.meta0Dg = run.m0.commit H
  canG1 : Canonical run.m1.gapRoot
  canR1 : Canonical run.m1.recRoot
  meta1Val : run.meta1Dg = run.m1.commit H
  live0 : run.m0.liveCount = run.w 14
  live1 : run.m1.liveCount = run.w 15
  mslot1 : run.m1.metaSlot = run.w 2
  mailCntEq : run.m0.mailCount = run.m1.mailCount
  mailRootEq : run.m0.mailRoot = run.m1.mailRoot
  v2ChainStep : run.m1.v2Chain = H run.m0.v2Chain ⟨run.w 16, run.w 17, run.w 18, run.w 19⟩
  treesOk : ActionTreesFor web H Q P run.home run.leaseCfg ⟨run.tx, run.key, run.payerKey, run.paySaltSeed⟩ run.w
    (extractStateFields run.pre397) (extractStateFields run.post397)
    run.m0 run.m1 run.act run.qw run.stmt run.gapPath run.freePath run.recPath run.qPath run.qNextPath run.nfPath
  webDebt : WebDebt H Q web (run.w 0) run.act.mode run.act.nameKey run.stmt run.webIdentity run.webDue
  authOk : EditAuthOk P mem run.mlDsaBase run.roster (authOp web (run.w 0) run.act.mode) run.act.mode run.toprfKey run.stmt run.act.nameKey run.spubPath run.act.oldOwnerPin
  factBlocks :
    let a := hash397 P run.pre397 run.before
    let b := hash397 P run.post397 (run.w 2)
    let blocks : List Dg := [
      circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, run.meta0Dg, run.meta1Dg,
      ⟨run.w 0, run.w 1, run.w 2, run.w 3⟩, ⟨run.w 4, run.w 5, run.w 6, run.w 7⟩, ⟨run.w 8, run.w 9, run.w 10, run.w 11⟩,
      ⟨run.w 12, run.w 13, run.w 14, run.w 15⟩, ⟨run.w 16, run.w 17, run.w 18, run.w 19⟩] ++ webTail web run.webDue
    ChainIn H Q Dg.zero blocks ∧
    Q run.post (chain H blocks) ∧
    recAt mem (mem retWord).1 = H run.post (chain H blocks)

/-- Whole-run semantic conclusion proved for every accepted execution of `directoryEditChildBook`
at entry region `0`, preserving `ChainIn H Q` witnesses for pin-to-proof inversion (E5). -/
def EditRunFor (web : Bool) (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap)
    (boundRoot cfgRoot : Dg) (retWord : Word) : Prop :=
  ∃ run : EditChildWitness, EditProofFor web H Q P mem boundRoot cfgRoot retWord run

abbrev EditChildProof := EditProofFor false
abbrev EditChildRunOk := EditRunFor false

private theorem arrGetD_lt {l : List Wire} {z : Wire} {n : Nat}
    (hl : ∀ w ∈ l, w.id < n) (hz : z.id < n) (i : Nat) :
    (l.toArray[i]?.getD z).id < n := by
  cases h : l.toArray[i]? with
  | none => exact hz
  | some w => exact hl w (by simpa using Array.mem_of_getElem? h)

private theorem keccakP12Perm_len (l : List Word) : (keccakP12Perm l).length = 25 := by
  simp [keccakP12Perm]

/-- Contract table for all 24 regions of `(editChildBookFor web)`. -/
def editContractsFor (web : Bool) (H : Comp) (Q : Asked) : BookContracts (editChildBookFor web) := fun r =>
  if r = editEntryId then
    fun mem _ _ cs ret => EditRunFor web H Q keccakP12Perm mem (dgAt cs 0) (dgAt cs 4) ret
  else if 1 ≤ r ∧ r ≤ 16 then
    mldsa44RegionContract r
  else if r = 17 then
    ts12SpongeC keccakP12Perm
  else if r = 18 then
    pkShiftMatchC
  else if r = 19 then
    receiptLoopC keccakP12Perm
  else if r = 20 then
    climbC keccakP12Perm
  else if r = 21 then
    spendC H Q
  else if r = 22 then
    emptyC keccakP12Perm
  else if r = 23 then
    roundsC
  else
    fun _ _ _ _ _ => True

abbrev editBookContracts := editContractsFor false

section
variable (web : Bool)

/-! What the regions 20 to 22 have to give is what the book's contracts say of a call. -/

theorem editClimbs (H : Comp) (Q : Asked) (mem : Heap) : Climbs keccakP12Perm mem (ContractCallOk (editContractsFor web H Q) mem) :=
  fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, cClimb] using this

theorem editSpends (H : Comp) (Q : Asked) (mem : Heap) : Spends H Q mem (ContractCallOk (editContractsFor web H Q) mem) :=
  fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, cSpend] using this

theorem editEmpties (H : Comp) (Q : Asked) (mem : Heap) : Empties keccakP12Perm mem (ContractCallOk (editContractsFor web H Q) mem) :=
  fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, cEmpty] using this

set_option maxHeartbeats 4000000 in
theorem editEntryM_bwp {mem : Heap} {sponge : SpongeRel} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {H : Comp} {Q : Asked}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (h10 : 10 ≤ n) :
    SemBWP mem sponge (ContractCallOk (editContractsFor web H Q) mem) V g true n es (editEntryForM web)
      (fun ret m _ => n ≤ m ∧ ret.id < m ∧
        EditRunFor web H Q keccakP12Perm mem ((dwAt 2).v V) ((dwAt 6).v V) (V ret.id)) := by
  have hdw2 : (dwAt 2).Lt n := ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩
  have hdw6 : (dwAt 6).Lt n := ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩
  unfold editEntryForM
  bstep zero hzero
  bstep one hone
  refine (cellsM_bwp 32 (by omega)).step ?_
  intro hdr nH _ _ ⟨_, _, hdrLt⟩
  have hxLt : ∀ m, nH ≤ m → ∀ i, (hdr.toArray[i]?.getD zero).id < m := fun m hm i =>
    arrGetD_lt (fun w hw => Nat.lt_of_lt_of_le (hdrLt w hw) hm) (by omega) i
  have hBlkLt : ∀ m, nH ≤ m → ∀ i,
      (⟨hdr.toArray[4 * i]?.getD zero, hdr.toArray[4 * i + 1]?.getD zero,
        hdr.toArray[4 * i + 2]?.getD zero, hdr.toArray[4 * i + 3]?.getD zero⟩ : DW).Lt m :=
    fun m hm i => ⟨hxLt m hm _, hxLt m hm _, hxLt m hm _, hxLt m hm _⟩
  refine (chainM_bwp hs _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hBlkLt _ (Nat.le_refl _) _)).step ?_
  intro cfgW _ _ _ ⟨_, hcfgLt, hcfgEq⟩
  refine (sameD_bwp hcfgLt (hdw6.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hcfgSame⟩
  refine (chainM_bwp hs _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact hBlkLt _ (by omega) _)).step ?_
  intro authW _ _ _ ⟨_, hauthLt, hauthEq⟩
  refine (sameD_bwp hauthLt (hBlkLt _ (by omega) 3)).step ?_; intro _ _ _ _ ⟨_, hauthSame⟩
  refine (commitM_bwp hs (hBlkLt _ (by omega) 7) (hBlkLt _ (by omega) 8) (hBlkLt _ (by omega) 9)
    (hcfgLt.mono (by omega))).step ?_
  intro preW _ _ _ ⟨_, hpreLt, hpreEq⟩
  refine (chainM_bwp hs _ hpreLt (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hBlkLt _ (by omega) 12
    · exact hBlkLt _ (by omega) 0
    · exact hBlkLt _ (by omega) 1
    · exact ⟨by dsimp; exact hxLt _ (by omega) 8, by dsimp; exact hxLt _ (by omega) 9, by dsimp; omega, by dsimp; omega⟩)).step ?_
  intro boundW _ _ _ ⟨_, hboundLt, hboundEq⟩
  refine (sameD_bwp hboundLt (hdw2.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hboundSame⟩
  -- `eList`: `w[0..20]`, `pre_397`, `post_397`
  bstep eCells heCells
  refine (cellsM_bwp 60 (by omega)).step ?_
  intro eList nE _ _ ⟨_, _, heListLt⟩
  have heLt : ∀ m, nE ≤ m → ∀ i, (eList.toArray[i]?.getD zero).id < m := fun m hm i =>
    arrGetD_lt (fun w hw => Nat.lt_of_lt_of_le (heListLt w hw) hm) (by omega) i
  have hedgLt : ∀ m, nE ≤ m → ∀ i,
      (⟨eList.toArray[i]?.getD zero, eList.toArray[i + 1]?.getD zero,
        eList.toArray[i + 2]?.getD zero, eList.toArray[i + 3]?.getD zero⟩ : DW).Lt m :=
    fun m hm i => ⟨heLt m hm _, heLt m hm _, heLt m hm _, heLt m hm _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (hxLt _ (by omega) 9) (heLt _ (by omega) 2))).step ?_; intro _ _ _ _ ⟨_, _, hSlotEq⟩
  refine (hash397M_bwp hp (fun l _ => keccakP12Perm_len l) (fun i => heLt _ (by omega) (20 + i)) (hxLt _ (by omega) 11) (by omega) hzero).step ?_
  intro aW _ _ _ ⟨_, haLt, hValidPre, haEq⟩
  refine (hash397M_bwp hp (fun l _ => keccakP12Perm_len l) (fun i => heLt _ (by omega) (70 + i)) (heLt _ (by omega) 2) (by omega) hzero).step ?_
  intro bW _ _ _ ⟨_, hbLt, hValidPost, hbEq⟩
  refine (extractStateFieldsM_bwp (fun i => heLt _ (by omega) (20 + i)) (by omega) hzero).step ?_
  intro sf0 _ _ _ ⟨_, bsf0, hf0g, _, hf0r, _, hf0whl, hf0q, _, hf0t, hCanTop, hf0nf, _, _, _, hf0rc, _, hf0w, hWinPos⟩
  refine (extractStateFieldsM_bwp (fun i => heLt _ (by omega) (70 + i)) (by omega) hzero).step ?_
  intro sf1 _ _ _ ⟨_, bsf1, hf1g, _, hf1r, _, hf1whl, hf1q, _, hf1t, _, hf1nf, _, _, _, hf1rc, _, hf1w, _⟩
  refine (SemBWP.of_semWP wp_trueW).step ?_; intro tTop _ _ _ ⟨_, _, _, htTop⟩
  refine (sameNodeWhenM_bwp (by omega) (bsf1.2.2.2.1.mono (by omega)) (bsf0.2.2.2.1.mono (by omega))).step ?_; intro _ _ _ _ ⟨_, hTopSame⟩
  refine (extractWordM_bwp (fun i => heLt _ (by omega) (20 + i)) 265).step ?_; intro ep0 _ _ _ ⟨_, bep0, eep0⟩
  refine (extractWordM_bwp (fun i => heLt _ (by omega) (70 + i)) 265).step ?_; intro ep1 _ _ _ ⟨_, bep1, eep1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hEpochEq⟩
  refine (extractWordM_bwp (fun i => heLt _ (by omega) (20 + i)) 273).step ?_; intro bs0 _ _ _ ⟨_, bbs0, ebs0⟩
  refine (extractWordM_bwp (fun i => heLt _ (by omega) (70 + i)) 273).step ?_; intro bs1 _ _ _ ⟨_, bbs1, ebs1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hBatchSeqEq⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le bsf0.2.2.2.2.2.2 (by omega)) (Nat.lt_of_lt_of_le bsf1.2.2.2.2.2.2 (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hWinEq⟩
  have hx11 := hxLt _ (Nat.le_refl _) 11
  have he1 := heLt _ (Nat.le_refl _) 1
  bstep still hstill
  refine zeroNodeM_bwp.step ?_; intro emptyQ _ _ _ ⟨_, bemptyQ, eemptyQ⟩
  refine (eqNodeMaskM_bwp (bsf0.2.2.1.mono (by omega)) bemptyQ).step ?_; intro drained _ _ _ ⟨_, bdrained, hdrained⟩
  bstep tickOk htickOk
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hTickOk⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨_, _, hTickLe⟩
  -- `awList`: `ActionW`, `QueueW`, `home`, `spubPath`, auth pointers, lease policy, and payment witness (`cells 124..192`)
  bstep awCells hawCells
  refine (cellsM_bwp 68 (by omega)).step ?_
  intro awList nA _ _ ⟨_, _, hawListLt⟩
  have hawLt : ∀ m, nA ≤ m → ∀ i, (awList.toArray[i]?.getD zero).id < m := fun m hm i =>
    arrGetD_lt (fun w hw => Nat.lt_of_lt_of_le (hawListLt w hw) hm) (by omega) i
  have hAwNode : ∀ m, nA ≤ m → ∀ off, (nodeAt (fun i => awList.toArray[i]?.getD zero) off).Lt m :=
    fun m hm off => ⟨⟨hawLt m hm _, hawLt m hm _, hawLt m hm _, hawLt m hm _⟩, hawLt m hm _, hawLt m hm _, hawLt m hm _⟩
  have hAwDw : ∀ m, nA ≤ m → ∀ off, (dwFrom (fun i => awList.toArray[i]?.getD zero) off).Lt m :=
    fun m hm off => ⟨hawLt m hm _, hawLt m hm _, hawLt m hm _, hawLt m hm _⟩
  have hActLt : ∀ m, nA ≤ m → (actionAt (fun i => awList.toArray[i]?.getD zero) 0).Lt m := fun m hm =>
    ⟨hAwNode m hm 0, hawLt m hm 7, hAwDw m hm 8, hAwDw m hm 12, hAwDw m hm 16, hawLt m hm 20,
     hAwDw m hm 21, hAwDw m hm 25, hawLt m hm 29, hAwNode m hm 30, hAwNode m hm 37, hawLt m hm 44,
     hawLt m hm 45, hawLt m hm 46, hAwDw m hm 47, hAwDw m hm 51, hAwDw m hm 55, hawLt m hm 59⟩
  have hQwLt : ∀ m, nA ≤ m → (queueAt (fun i => awList.toArray[i]?.getD zero) 60).Lt m := fun m hm =>
    ⟨hAwNode m hm 60, hawLt m hm 67, hawLt m hm 68, hawLt m hm 69, hawLt m hm 70,
     hAwNode m hm 71, hawLt m hm 78, hAwDw m hm 79, hAwDw m hm 83, hAwDw m hm 87, hAwDw m hm 91,
     hawLt m hm 95, hAwDw m hm 96⟩
  have hLeaseCfgLt : ∀ m, nA ≤ m →
      ({ treasury := dwFrom (fun i => awList.toArray[i]?.getD zero) 118
         leasePrice := awList.toArray[122]?.getD zero
         maxTerm := awList.toArray[123]?.getD zero
         graceSlots := awList.toArray[124]?.getD zero } : LeaseCfgW).Lt m := fun m hm =>
    ⟨hAwDw m hm 118, hawLt m hm 122, hawLt m hm 123, hawLt m hm 124⟩
  -- `rwList`: `DRGCER04` receipt roster + certificate header (`cells 192..216` via `cellsW`)
  bstep rkPtr hrkPtr
  refine (bwp_cellsW (by omega) 24 0 (Nat.le_refl _)).step ?_
  intro rwList nR _ _ ⟨_, brwList, lrwList, hrwList⟩
  have hrwLt : ∀ m, nR ≤ m → ∀ i, (rwList.getD i zero).id < m := fun m hm i => by
    rw [List.getD_eq_getElem?_getD]; cases h : rwList[i]? with
    | none => simp only [Option.getD_none]; omega
    | some u => simp only [Option.getD_some]; exact Nat.lt_of_lt_of_le (brwList u (List.mem_of_getElem? h)) hm
  have hrwAt : ∀ i, i < 48 → V (rwList.getD i zero).id = wd mem (V rkPtr.id) i := fun i hi => by
    have hiL : i < rwList.length := by rw [lrwList]; omega
    have h1 := hrwList i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    have : V (rwList[i]'hiL).id = (vs V rwList).getD i 0#64 := by simp [vs, List.getD_eq_getElem?_getD, hiL]
    simpa [Nat.mul_zero, Nat.zero_add] using this.trans h1
  let rosterW : ReceiptRosterW :=
    { threshold := rwList.getD 40 zero
      totalSeats := rwList.getD 41 zero
      rk := fun i => ⟨rwList.getD (4 * i.val) zero, rwList.getD (4 * i.val + 1) zero,
                      rwList.getD (4 * i.val + 2) zero, rwList.getD (4 * i.val + 3) zero⟩ }
  have hRosterLt : ∀ m, nR ≤ m → rosterW.Lt m := fun m hm =>
    ⟨hrwLt m hm 40, hrwLt m hm 41, fun i => ⟨hrwLt m hm _, hrwLt m hm _, hrwLt m hm _, hrwLt m hm _⟩⟩
  -- Pin `toprfKey`, `home`, `leaseCfg`, and `roster` into `dirAuthority`
  refine (checkCanonicalM_bwp (hAwNode _ (by omega) 100)).step ?_; intro _ _ _ _ ⟨_, hCanHome⟩
  refine (commitD50M_bwp hs (bsf0.2.2.2.1.mono (by omega)) (by omega) hzero).step ?_
  intro topCW _ _ _ ⟨_, btopC, etopC, hTopAsk⟩
  refine (commitD50M_bwp hs (hAwNode _ (by omega) 100) (by omega) hzero).step ?_
  intro homeCW _ _ _ ⟨_, bhomeC, ehomeC, hHomeAsk⟩
  refine (chainM_bwp hs _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨by dsimp; exact hrwLt _ (by omega) 40, by dsimp; exact hrwLt _ (by omega) 41, by dsimp; omega, by dsimp; omega⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      exact (hRosterLt _ (by omega)).2.2 i)).step ?_
  intro rosterCW _ _ _ ⟨_, brosterC, erosterC⟩
  refine (webInputsM_bwp web (by omega)).step ?_
  intro webInputs _ _ _ ⟨_, bwebC, bident⟩
  refine (chainM_bwp hs _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    case inr => exact webTail_lt bwebC _ hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact btopC.mono (by omega)
    · exact bhomeC.mono (by omega)
    · exact hAwDw _ (by omega) 118
    · exact ⟨by dsimp; exact hawLt _ (by omega) 122, by dsimp; exact hawLt _ (by omega) 123,
             by dsimp; exact hawLt _ (by omega) 124, by dsimp; omega⟩
    · exact brosterC.mono (by omega))).step ?_
  intro dirAuthW _ _ _ ⟨_, bdirAuth, edirAuth⟩
  refine (sameD_bwp bdirAuth (hBlkLt _ (by omega) 13)).step ?_; intro _ _ _ _ ⟨_, hDirAuthSame⟩
  -- Bind pre/post directory leaves & frames
  refine (hashD_bwp hs (haLt.mono (by omega)) (hBlkLt _ (by omega) 10)).step ?_; intro dirPreW _ _ _ ⟨_, bdirPre, edirPre⟩
  refine (sameD_bwp (hBlkLt _ (by omega) 7) bdirPre).step ?_; intro _ _ _ _ ⟨_, hDirPreSame⟩
  refine (hashD_bwp hs (hbLt.mono (by omega)) (hBlkLt _ (by omega) 11)).step ?_; intro dirPostW _ _ _ ⟨_, bdirPost, edirPost⟩
  refine (commitM_bwp hs bdirPost (hBlkLt _ (by omega) 8) (hBlkLt _ (by omega) 9) (hcfgLt.mono (by omega))).step ?_
  intro postW _ _ _ ⟨_, bpost, epost⟩
  refine (sameD_bwp (hBlkLt _ (by omega) 15) bpost).step ?_; intro _ _ _ _ ⟨_, hPostSame⟩
  -- Open `meta0` and `meta1`
  bstep mCells hmCells
  refine (cellsM_bwp 32 (by omega)).step ?_
  intro mList nM _ _ ⟨_, _, hmListLt⟩
  have hmLt : ∀ m, nM ≤ m → ∀ i, (mList.toArray[i]?.getD zero).id < m := fun m hm i =>
    arrGetD_lt (fun w hw => Nat.lt_of_lt_of_le (hmListLt w hw) hm) (by omega) i
  have hMetaLt : ∀ m, nM ≤ m → ∀ off, (metaAt (fun i => mList.toArray[i]?.getD zero) off).Lt m := fun m hm off =>
    ⟨⟨⟨hmLt m hm _, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩,
     hmLt m hm _,
     ⟨⟨hmLt m hm _, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩,
     hmLt m hm _,
     ⟨hmLt m hm _, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩,
     hmLt m hm _, hmLt m hm _,
     ⟨hmLt m hm _, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩,
     ⟨hmLt m hm _, hmLt m hm _, hmLt m hm _, hmLt m hm _⟩⟩
  refine (openMetaM_bwp hs (hBlkLt _ (by omega) 10) (hMetaLt _ (Nat.le_refl _) 0) (by omega) hzero).step ?_
  intro _ _ _ _ ⟨_, hCanG0, hCanR0, hMeta0Eq⟩
  refine (openMetaM_bwp hs (hBlkLt _ (by omega) 11) (hMetaLt _ (by omega) 32) (by omega) hzero).step ?_
  intro _ _ _ _ ⟨_, hCanG1, hCanR1, hMeta1Eq⟩
  refine (SemBWP.of_semWP (wp_requireEqW (hmLt _ (by omega) 15) (heLt _ (by omega) 14))).step ?_; intro _ _ _ _ ⟨_, _, hLive0⟩
  refine (SemBWP.of_semWP (wp_requireEqW (hmLt _ (by omega) 47) (heLt _ (by omega) 15))).step ?_; intro _ _ _ _ ⟨_, _, hLive1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (hmLt _ (by omega) 52) (heLt _ (by omega) 2))).step ?_; intro _ _ _ _ ⟨_, _, hMSlot1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (hmLt _ (by omega) 21) (hmLt _ (by omega) 53))).step ?_; intro _ _ _ _ ⟨_, _, hMailCnt⟩
  refine (sameD_bwp ⟨hmLt _ (by omega) 24, hmLt _ (by omega) 25, hmLt _ (by omega) 26, hmLt _ (by omega) 27⟩
    ⟨hmLt _ (by omega) 56, hmLt _ (by omega) 57, hmLt _ (by omega) 58, hmLt _ (by omega) 59⟩).step ?_; intro _ _ _ _ ⟨_, hMailRoot⟩
  refine (hashD_bwp hs ⟨hmLt _ (by omega) 28, hmLt _ (by omega) 29, hmLt _ (by omega) 30, hmLt _ (by omega) 31⟩
    (hedgLt _ (by omega) 16)).step ?_; intro v2NextW _ _ _ ⟨_, bv2Next, hv2NextEq⟩
  refine (sameD_bwp ⟨hmLt _ (by omega) 60, hmLt _ (by omega) 61, hmLt _ (by omega) 62, hmLt _ (by omega) 63⟩ bv2Next).step ?_
  intro _ nN _ _ ⟨_, hv2NextSame⟩
  -- E2/E3/E4/F1/F3/F6: `checkActionTreesM`
  refine (checkActionTreesM_bwp (web := web) hs hp (fun l _ => keccakP12Perm_len l)
    (hAwNode nN (by omega) 100)
    (hLeaseCfgLt nN (by omega))
    ⟨hBlkLt nN (by omega) 0, hBlkLt nN (by omega) 1, hAwDw nN (by omega) 125, hAwDw nN (by omega) 129⟩
    (heLt nN (by omega))
    (bsf0.mono (by omega)) (bsf1.mono (by omega))
    (hMetaLt nN (by omega) 0) (hMetaLt nN (by omega) 32)
    (hActLt nN (by omega)) (hQwLt nN (by omega))
    216#64 328#64 440#64 552#64 664#64 776#64
    (editClimbs web H Q mem)
    (editSpends web H Q mem)
    (editEmpties web H Q mem)
    (by omega) (by omega) hzero hone
    hf0g hf0r hf0q hf0t hf0nf hf0rc hf0w hf1g hf1r hf1q hf1nf hf1rc).step ?_
  intro stmt _ _ _ ⟨_, bstmt, nfPath, hTrees⟩
  refine (webDebtM_bwp web hs (heLt _ (by omega) 0) (hawLt _ (by omega) 7)
    (hAwNode _ (by omega) 0) bstmt (bident.mono (by omega)) (by omega) hzero).step ?_
  intro debt _ _ _ ⟨_, bop, bdue, eop, hDebt⟩
  -- `checkEditAuthM` (`DRGCER04` + ML-DSA-44)
  refine (checkEditAuthM_bwp hp (fun l _ => keccakP12Perm_len l)
    (fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, mldsa44RegionContract, cZeta] using this)
    (fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, mldsa44RegionContract, cSig] using this)
    (fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, cPkMatch] using this)
    (fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, cTs12] using this)
    (fun r hC hreg hst => by have := hC hst; rw [hreg] at this; simpa [editContractsFor, editEntryId, cReceiptLoop] using this)
    bop (hawLt _ (by omega) 7)
    (bsf0.2.2.2.1.mono (by omega)) (bstmt.mono (by omega)) (hAwNode _ (by omega) 0) (hAwNode _ (by omega) 107)
    (hAwDw _ (by omega) 47) (hRosterLt _ (by omega))
    (by omega) (hrwLt _ (by omega) 42) (hrwLt _ (by omega) 43)
    ⟨hrwLt _ (by omega) 44, hrwLt _ (by omega) 45, hrwLt _ (by omega) 46, hrwLt _ (by omega) 47⟩
    (hawLt _ (by omega) 114) (hawLt _ (by omega) 115)
    (hawLt _ (by omega) 116) (hawLt _ (by omega) 117) (by omega) (by omega) hzero hone
    (fun i => Dg.ext (hrwAt (4 * i.val) (by omega)) (hrwAt (4 * i.val + 1) (by omega))
      (hrwAt (4 * i.val + 2) (by omega)) (hrwAt (4 * i.val + 3) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, hAuthOk⟩
  rw [eop] at hAuthOk
  -- Final `fact` and settled root
  refine (constantKey_bwp PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit).step ?_
  intro vkW _ _ _ ⟨_, hvkLt, hvkVal⟩
  refine (chainM_bwp hs _ ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩ (fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    case inr => exact webTail_lt (bdue.mono (by omega)) _ hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvkLt
    · exact haLt.mono (by omega)
    · exact hbLt.mono (by omega)
    · exact hBlkLt _ (by omega) 10
    · exact hBlkLt _ (by omega) 11
    · exact hedgLt _ (by omega) 0
    · exact hedgLt _ (by omega) 4
    · exact hedgLt _ (by omega) 8
    · exact hedgLt _ (by omega) 12
    · exact hedgLt _ (by omega) 16)).step ?_
  intro factW _ _ _ ⟨_, hfactLt, hfactEq⟩
  refine (hashD_bwp hs (hBlkLt _ (by omega) 15) hfactLt).step ?_
  intro settledW _ _ _ ⟨_, hsettledLt, hsettledEq⟩
  refine (allocD_bwp hsettledLt).step ?_
  intro rootPtr _ _ _ ⟨_, hrootPtr, hrootMem⟩
  refine (bwp_consAllocW (by simpa [W.fromHashPtr] using hrootPtr) (by omega)).step ?_
  intro retCell _ _ _ ⟨_, hretLt, hretMem⟩
  refine .pure fun _ _ _ => ⟨by omega, by simpa [W.fromConsPtr] using hretLt, ?_⟩
  let x := fun (i : Nat) => hdr.toArray[i]?.getD zero
  let block := fun (i : Nat) => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
  let e := fun (i : Nat) => eList.toArray[i]?.getD zero
  let m := fun (i : Nat) => mList.toArray[i]?.getD zero
  let aw := fun (i : Nat) => awList.toArray[i]?.getD zero
  have hzVal : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hzero hzero hzero hzero
  let leaseCfgVal : LeaseCfgVal :=
    ⟨(dwFrom aw 118).v V, V (aw 122).id, V (aw 123).id, V (aw 124).id⟩
  let rosterVal : ReceiptRosterVal := rosterW.val V
  have hRosterV : rosterCW.v V = rosterVal.commit H := by
    have h1 := (erosterC rfl).1
    rw [hzVal] at h1
    simp only [List.map_cons, List.map_map, Function.comp_def] at h1
    have hhdr : (⟨rwList.getD 40 zero, rwList.getD 41 zero, zero, zero⟩ : DW).v V =
        ⟨rosterVal.threshold, rosterVal.totalSeats, 0#64, 0#64⟩ := Dg.ext rfl rfl hzero hzero
    rw [hhdr] at h1
    exact h1
  have hRosterCh : ChainIn H Q Dg.zero (⟨rosterVal.threshold, rosterVal.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map rosterVal.rk) := by
    have h1 := (erosterC rfl).2
    rw [hzVal] at h1
    simp only [List.map_cons, List.map_map, Function.comp_def] at h1
    have hhdr : (⟨rwList.getD 40 zero, rwList.getD 41 zero, zero, zero⟩ : DW).v V =
        ⟨rosterVal.threshold, rosterVal.totalSeats, 0#64, 0#64⟩ := Dg.ext rfl rfl hzero hzero
    rw [hhdr] at h1
    exact h1
  have hLeaseDg : (⟨aw 122, aw 123, aw 124, zero⟩ : DW).v V =
      ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩ :=
    Dg.ext rfl rfl rfl hzero
  have hDirAuthV : (block 13).v V = chain H ([commitD50 H (sf0.toprfKey.val V), commitD50 H ((nodeAt aw 100).val V),
      leaseCfgVal.treasury, ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩,
      rosterVal.commit H] ++ webTail web (webInputs.1.v V)) := by
    have h1 := (edirAuth rfl).1
    simp only [List.map_append, List.map_cons, List.map_nil, webTail_map] at h1
    rw [hzVal, etopC, ehomeC, hRosterV, hLeaseDg] at h1
    exact ((hDirAuthSame rfl).symm).trans h1
  have hDirAuthCh : ChainIn H Q Dg.zero ([commitD50 H (sf0.toprfKey.val V), commitD50 H ((nodeAt aw 100).val V),
      leaseCfgVal.treasury, ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩,
      rosterVal.commit H] ++ webTail web (webInputs.1.v V)) := by
    have h1 := (edirAuth rfl).2
    simp only [List.map_append, List.map_cons, List.map_nil, webTail_map] at h1
    rw [hzVal, etopC, ehomeC, hRosterV, hLeaseDg] at h1
    exact h1
  have hAuthV : (block 3).v V = chain H [chain H ([commitD50 H (sf0.toprfKey.val V), commitD50 H ((nodeAt aw 100).val V),
      leaseCfgVal.treasury, ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩,
      rosterVal.commit H] ++ webTail web (webInputs.1.v V)), (block 14).v V] := by
    have h1 := (hauthEq rfl).1
    simp only [List.map_cons, List.map_nil] at h1
    rw [hzVal] at h1; change authW.v V = chain H [(block 13).v V, (block 14).v V] at h1
    rw [hDirAuthV] at h1
    exact ((hauthSame rfl).symm).trans h1
  have hAuthCh : ChainIn H Q Dg.zero [chain H ([commitD50 H (sf0.toprfKey.val V), commitD50 H ((nodeAt aw 100).val V),
      leaseCfgVal.treasury, ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩,
      rosterVal.commit H] ++ webTail web (webInputs.1.v V)), (block 14).v V] := by
    have h1 := (hauthEq rfl).2
    simp only [List.map_cons, List.map_nil] at h1
    rw [hzVal] at h1; change ChainIn H Q Dg.zero [(block 13).v V, (block 14).v V] at h1
    rwa [hDirAuthV] at h1
  have hCfgV : (dwAt 6).v V = chain H [chain H [chain H ([commitD50 H (sf0.toprfKey.val V), commitD50 H ((nodeAt aw 100).val V),
      leaseCfgVal.treasury, ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩,
      rosterVal.commit H] ++ webTail web (webInputs.1.v V)), (block 14).v V],
      (block 4).v V, (block 5).v V, (block 6).v V] := by
    have h1 := (hcfgEq rfl).1
    simp only [List.map_cons, List.map_nil] at h1
    rw [hzVal] at h1; change cfgW.v V = chain H [(block 3).v V, (block 4).v V, (block 5).v V, (block 6).v V] at h1
    rw [hAuthV] at h1
    exact ((hcfgSame rfl).symm).trans h1
  have hCfgCh : ChainIn H Q Dg.zero [chain H [chain H ([commitD50 H (sf0.toprfKey.val V), commitD50 H ((nodeAt aw 100).val V),
      leaseCfgVal.treasury, ⟨leaseCfgVal.leasePrice, leaseCfgVal.maxTerm, leaseCfgVal.graceSlots, 0#64⟩,
      rosterVal.commit H] ++ webTail web (webInputs.1.v V)), (block 14).v V],
      (block 4).v V, (block 5).v V, (block 6).v V] := by
    have h1 := (hcfgEq rfl).2
    simp only [List.map_cons, List.map_nil] at h1
    rw [hzVal] at h1; change ChainIn H Q Dg.zero [(block 3).v V, (block 4).v V, (block 5).v V, (block 6).v V] at h1
    rwa [hAuthV] at h1
  have hPreV : preW.v V = ({ directory := (block 7).v V, studio := (block 8).v V, doors := (block 9).v V, config := (dwAt 6).v V } : Frame).commit H := by
    have h1 := hpreEq.1; rw [hcfgSame rfl] at h1; exact h1
  have hBoundLast : (⟨x 8, x 9, one, zero⟩ : DW).v V = ⟨V (x 8).id, V (x 9).id, 1#64, 0#64⟩ :=
    Dg.ext rfl rfl hone hzero
  have hBoundV : (dwAt 2).v V = chainFrom H (({ directory := (block 7).v V, studio := (block 8).v V, doors := (block 9).v V, config := (dwAt 6).v V } : Frame).commit H)
      [(block 12).v V, (block 0).v V, (block 1).v V, ⟨V (x 8).id, V (x 9).id, 1#64, 0#64⟩] := by
    have h1 := (hboundEq rfl).1
    simp only [List.map_cons, List.map_nil] at h1
    rw [hPreV, hBoundLast] at h1
    exact ((hboundSame rfl).symm).trans h1
  have hBoundCh : ChainIn H Q (({ directory := (block 7).v V, studio := (block 8).v V, doors := (block 9).v V, config := (dwAt 6).v V } : Frame).commit H)
      [(block 12).v V, (block 0).v V, (block 1).v V, ⟨V (x 8).id, V (x 9).id, 1#64, 0#64⟩] := by
    have h1 := (hboundEq rfl).2
    simp only [List.map_cons, List.map_nil] at h1
    rwa [hPreV, hBoundLast] at h1
  have hDirPre : (block 7).v V = H (hash397 keccakP12Perm (fun i => V (e (20 + i)).id) (V (x 11).id)) ((block 10).v V) := by
    have h1 := (edirPre rfl).1; rw [haEq] at h1; exact (hDirPreSame rfl).trans h1
  have hPostV : (block 15).v V =
      (Frame.mk (H (hash397 keccakP12Perm (fun i => V (e (70 + i)).id) (V (e 2).id)) ((block 11).v V))
        ((block 8).v V) ((block 9).v V) ((dwAt 6).v V)).commit H := by
    have h1 := epost.1; rw [(edirPost rfl).1, hbEq, hcfgSame rfl] at h1; exact (hPostSame rfl).trans h1
  have hFactAll := hfactEq rfl
  have hSetAll := hsettledEq rfl
  have hFactV : factW.v V = chain H ([
      circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit,
      hash397 keccakP12Perm (fun i => V (e (20 + i)).id) (V (x 11).id),
      hash397 keccakP12Perm (fun i => V (e (70 + i)).id) (V (e 2).id),
      (block 10).v V, (block 11).v V,
      ⟨V (e 0).id, V (e 1).id, V (e 2).id, V (e 3).id⟩,
      ⟨V (e 4).id, V (e 5).id, V (e 6).id, V (e 7).id⟩,
      ⟨V (e 8).id, V (e 9).id, V (e 10).id, V (e 11).id⟩,
      ⟨V (e 12).id, V (e 13).id, V (e 14).id, V (e 15).id⟩,
      ⟨V (e 16).id, V (e 17).id, V (e 18).id, V (e 19).id⟩] ++ webTail web (debt.2.v V)) := by
    have h1 := hFactAll.1
    simp only [List.map_append, List.map_cons, List.map_nil, webTail_map] at h1
    rw [hzVal, hvkVal, haEq, hbEq] at h1
    exact h1
  have hFactCh : ChainIn H Q Dg.zero ([
      circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit,
      hash397 keccakP12Perm (fun i => V (e (20 + i)).id) (V (x 11).id),
      hash397 keccakP12Perm (fun i => V (e (70 + i)).id) (V (e 2).id),
      (block 10).v V, (block 11).v V,
      ⟨V (e 0).id, V (e 1).id, V (e 2).id, V (e 3).id⟩,
      ⟨V (e 4).id, V (e 5).id, V (e 6).id, V (e 7).id⟩,
      ⟨V (e 8).id, V (e 9).id, V (e 10).id, V (e 11).id⟩,
      ⟨V (e 12).id, V (e 13).id, V (e 14).id, V (e 15).id⟩,
      ⟨V (e 16).id, V (e 17).id, V (e 18).id, V (e 19).id⟩] ++ webTail web (debt.2.v V)) := by
    have h1 := hFactAll.2
    simp only [List.map_append, List.map_cons, List.map_nil, webTail_map] at h1
    rw [hzVal, hvkVal, haEq, hbEq] at h1
    exact h1
  have hRetV : recAt mem (mem (V retCell.id)).1 = H ((block 15).v V) (factW.v V) := by
    have hcons : mem (V retCell.id) = (V rootPtr.fromHashPtr.id, V zero.id) := hretMem.1 rfl
    have hrec : recAt mem (V rootPtr.id) = settledW.v V := hrootMem rfl
    rw [hcons]; dsimp only [W.fromHashPtr]; rw [hrec]; exact hSetAll.1
  have htTopT : (V tTop.id).getLsbD 0 = true := by rw [htTop]; decide
  exact ⟨{
    toprfKey := sf0.toprfKey.val V
    home := (nodeAt aw 100).val V
    leaseCfg := leaseCfgVal
    roster := rosterVal
    webC := webInputs.1.v V
    webIdentity := webInputs.2.v V
    webDue := debt.2.v V
    credShape := (block 14).v V
    editPin := (block 4).v V
    gatePin := (block 5).v V
    studioPin := (block 6).v V
    pre := ⟨(block 7).v V, (block 8).v V, (block 9).v V, (dwAt 6).v V⟩
    meta0Dg := (block 10).v V
    meta1Dg := (block 11).v V
    post := (block 15).v V
    inst := (block 12).v V
    tx := (block 0).v V
    key := (block 1).v V
    payerKey := (dwFrom aw 125).v V
    paySaltSeed := (dwFrom aw 129).v V
    nonce := V (x 8).id
    slot := V (x 9).id
    before := V (x 11).id
    w := fun i => V (e i).id
    pre397 := fun i => V (e (20 + i)).id
    post397 := fun i => V (e (70 + i)).id
    m0 := (metaAt m 0).val V
    m1 := (metaAt m 32).val V
    act := (actionAt aw 0).val V
    qw := (queueAt aw 60).val V
    stmt := stmt.val V
    spubPath := (nodeAt aw 107).val V
    mlDsaBase := V (aw 115).id
    gapPath := heapNodes mem 216#64 32
    freePath := heapNodes mem 328#64 32
    recPath := heapNodes mem 440#64 32
    qPath := heapNodes mem 552#64 32
    qNextPath := heapNodes mem 664#64 32
    nfPath := nfPath
  }, {
    canToprf := hCanTop
    canHome := hCanHome
    cfgVal := hCfgV
    cfgChain := hCfgCh
    authChain := hAuthCh
    dirAuthChain := hDirAuthCh
    rosterChain := hRosterCh
    toprfAsked := hTopAsk
    homeAsked := hHomeAsk
    preCfg := rfl
    boundVal := hBoundV
    boundChain := hBoundCh
    slotEq := hSlotEq rfl
    validPre := hValidPre
    validPost := hValidPost
    sf0Top := hf0t.symm
    sf1Top := hf1t.symm.trans (hTopSame htTopT)
    sf0Wheel := hf0whl
    sf1Wheel := hf1whl
    epochEq := eep0.symm.trans ((hEpochEq rfl).trans eep1)
    batchSeqEq := ebs0.symm.trans ((hBatchSeqEq rfl).trans ebs1)
    windowEq := hf0w.symm.trans ((hWinEq rfl).trans hf1w)
    windowPos := hWinPos
    ticked := ⟨hTickLe rfl, by
      have h := hTickOk rfl
      rw [htickOk, BitVec.getLsbD_or, Bool.or_eq_true, hstill, maskOf_getLsbD_zero, decide_eq_true_eq, hdrained, eemptyQ, hf0q] at h
      exact h⟩
    dirPre := hDirPre
    postVal := hPostV
    canG0 := hCanG0
    canR0 := hCanR0
    meta0Val := hMeta0Eq
    canG1 := hCanG1
    canR1 := hCanR1
    meta1Val := hMeta1Eq
    live0 := hLive0 rfl
    live1 := hLive1 rfl
    mslot1 := hMSlot1 rfl
    mailCntEq := hMailCnt rfl
    mailRootEq := hMailRoot rfl
    v2ChainStep := (hv2NextSame rfl).trans (hv2NextEq rfl).1
    treesOk := hTrees
    webDebt := hDebt
    authOk := hAuthOk
    factBlocks := ⟨hFactCh, hFactV ▸ hSetAll.2, hFactV ▸ (by simpa [W.fromConsPtr] using hRetV)⟩ }⟩

private theorem editEntry_region {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge) :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) (editEntrySrcFor web) := by
  change RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q)
    (SemM.regionC editEntryId "directory_edit_child" 1 8 (editEntryForM web))
  exact @regionSatisfiesContract_of_bwp .u64 (editChildBookFor web) sponge (editContractsFor web H Q)
    editEntryId "directory_edit_child" 1 8 (editEntryForM web) fun mem' a0 a1 cs hcs V es₁ _ _ hvc => by
    have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
    have hcfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
    refine (editEntryM_bwp web hs hp (by decide : 10 ≤ 11)).weaken ?_
    intro ret _ _ _ ⟨_, _, hrun⟩
    unfold editContractsFor; simp only [↓reduceIte]
    rwa [hpre, hcfg] at hrun

private theorem editMldsa_regions {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : Book.IsPerm keccakP12Perm sponge) :
    ∀ src ∈ mldsa44Srcs, RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) src :=
  @mldsa44Regions_satisfy (editChildBookFor web) sponge (mlDsaIsPerm_of_bookIsPerm hp)
    (editContractsFor web H Q) (fun rid h1 h16 => by
      unfold editContractsFor editEntryId
      have hne0 : rid ≠ 0 := by omega
      simp [hne0, h1, h16])

private theorem editTs12_region {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : Book.IsPerm keccakP12Perm sponge) :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) ts12SpongeSrc :=
  @ts12Sponge_region (editChildBookFor web) sponge keccakP12Perm hp (fun l _ => keccakP12Perm_len l)
    (editContractsFor web H Q) (by unfold editContractsFor editEntryId; simp)

private theorem editPkMatch_region {H : Comp} {Q : Asked} {sponge : SpongeRel} :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) pkShiftMatchSrc :=
  @pkShiftMatch_region (editChildBookFor web) sponge (editContractsFor web H Q)
    (by unfold editContractsFor editEntryId; simp)

private theorem editReceipt_region {H : Comp} {Q : Asked} {sponge : SpongeRel} :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) receiptLoopSrc :=
  @receiptLoop_region (editChildBookFor web) sponge keccakP12Perm (editContractsFor web H Q)
    (by unfold editContractsFor editEntryId; simp [mldsa44RegionContract])
    (by unfold editContractsFor editEntryId; simp)
    (by unfold editContractsFor editEntryId; simp)

private theorem regionSat_of_eq (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (s₁ s₂ : SemSrc) (heq : s₁ = s₂)
    (h : RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) s₂) :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) s₁ :=
  @Eq.ndrec SemSrc s₂ (fun s => RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) s) h s₁ heq.symm

private theorem editSponge_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hp : Book.IsPerm keccakP12Perm sponge) :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) dirSpongeSrc :=
  @dirSponge_region sponge (editChildBookFor web) (mlDsaIsPerm_of_bookIsPerm hp) (editContractsFor web H Q)
    (by unfold editContractsFor editEntryId; simp [mldsa44RegionContract]) (by unfold editContractsFor editEntryId; simp)

/-- Apart from `editChild_regions`: written inside it, this makes Lean unfold the region itself. -/
private theorem editRounds_region {H : Comp} {Q : Asked} {sponge : SpongeRel} :
    RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) roundsSrc :=
  @rounds_region sponge (editChildBookFor web) (editContractsFor web H Q) (by unfold editContractsFor editEntryId; simp)

/-- The regions' numbers are their places. -/
theorem editChild_ids : (editChildBookFor web).srcs.map (·.regionId) = List.range 24 := by
  have hRegionId : ∀ {α : SemTy} (id : Nat) (name : String) (cost nc : Nat) (prog : SemM (W α)),
      (SemM.regionC id name cost nc prog).regionId = id := by
    intro α id name cost nc prog
    obtain ⟨e, _, _, _⟩ := semRegionC_no_slots id name cost nc prog
    rw [e]
  have h0 : (editEntrySrcFor web).regionId = 0 := hRegionId ..
  have h1 : dirSpongeSrc.regionId = 1 := hRegionId ..
  have h2 : PanZk.Zkvm.MlDsaBook.zetaSrc.regionId = 2 := hRegionId ..
  have h3 : PanZk.Zkvm.MlDsaBook.nttSrc.regionId = 3 := hRegionId ..
  have h4 : PanZk.Zkvm.MlDsa44Book.ntts44Src.regionId = 4 := hRegionId ..
  have h5 : PanZk.Zkvm.MlDsa44Book.range44Src.regionId = 5 := hRegionId ..
  have h6 : PanZk.Zkvm.MlDsaBook.chalSrc.regionId = 6 := hRegionId ..
  have h7 : PanZk.Zkvm.MlDsaBook.unpackSrc.regionId = 7 := hRegionId ..
  have h8 : PanZk.Zkvm.MlDsaBook.fieldSrc.regionId = 8 := hRegionId ..
  have h9 : PanZk.Zkvm.MlDsa44Book.expand44Src.regionId = 9 := hRegionId ..
  have h10 : PanZk.Zkvm.MlDsaBook.blockSrc.regionId = 10 := hRegionId ..
  have h11 : PanZk.Zkvm.MlDsaBook.rejectSrc.regionId = 11 := hRegionId ..
  have h12 : PanZk.Zkvm.MlDsaBook.ballSrc.regionId = 12 := hRegionId ..
  have h13 : PanZk.Zkvm.MlDsa44Book.hint44Src.regionId = 13 := hRegionId ..
  have h14 : PanZk.Zkvm.MlDsa44Book.row44Src.regionId = 14 := hRegionId ..
  have h15 : PanZk.Zkvm.MlDsa44Book.mult44Src.regionId = 15 := hRegionId ..
  have h16 : PanZk.Zkvm.MlDsa44Book.sig44Src.regionId = 16 := hRegionId ..
  have h17 : ts12SpongeSrc.regionId = 17 := hRegionId ..
  have h18 : pkShiftMatchSrc.regionId = 18 := hRegionId ..
  have h19 : receiptLoopSrc.regionId = 19 := hRegionId ..
  have h20 : climbSrc.regionId = 20 := hRegionId ..
  have h21 : spendSrc.regionId = 21 := hRegionId ..
  have h22 : emptySrc.regionId = 22 := hRegionId ..
  have h23 : roundsSrc.regionId = 23 := hRegionId ..
  unfold editChildBookFor editSrcsFor mldsa44Srcs
  simp only [List.tail_cons, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
  rfl

/-- Every region of the book keeps its contract, whatever else is in the book that calls it. -/
theorem editChild_regions {book : SemBook} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge) : ∀ src ∈ (editChildBookFor web).srcs,
    RegionSatisfiesContract book sponge (editContractsFor web H Q) src := by
  have all : ∀ src ∈ (editChildBookFor web).srcs,
      RegionSatisfiesContract (editChildBookFor web) sponge (editContractsFor web H Q) src := by
    intro src hsrc
    change src ∈ editSrcsFor web at hsrc
    unfold editSrcsFor at hsrc
    rcases List.mem_append.mp hsrc with hL | hR
    · rcases List.mem_append.mp hL with h0 | hml
      · exact regionSat_of_eq web H Q sponge src (editEntrySrcFor web) (List.mem_singleton.mp h0) (@editEntry_region web H Q sponge hs hp)
      · rcases List.mem_cons.mp hml with h1 | hml
        · exact regionSat_of_eq web H Q sponge src dirSpongeSrc h1 (@editSponge_region web H Q sponge hp)
        · exact @editMldsa_regions web H Q sponge hp src (List.mem_of_mem_tail hml)
    · rcases List.mem_cons.mp hR with h17 | hR1
      · exact regionSat_of_eq web H Q sponge src ts12SpongeSrc h17 (@editTs12_region web H Q sponge hp)
      · rcases List.mem_cons.mp hR1 with h18 | hR2
        · exact regionSat_of_eq web H Q sponge src pkShiftMatchSrc h18 (@editPkMatch_region web H Q sponge)
        · rcases List.mem_cons.mp hR2 with h19 | hR3
          · exact regionSat_of_eq web H Q sponge src receiptLoopSrc h19 (@editReceipt_region web H Q sponge)
          · rcases List.mem_cons.mp hR3 with h20 | hR4
            · exact regionSat_of_eq web H Q sponge src climbSrc h20
                (climb_region hp (editContractsFor web H Q) (by unfold editContractsFor editEntryId; simp))
            · rcases List.mem_cons.mp hR4 with h21 | hR5
              · exact regionSat_of_eq web H Q sponge src spendSrc h21
                  (spend_region hs (editContractsFor web H Q) (by unfold editContractsFor editEntryId; simp))
              · rcases List.mem_cons.mp hR5 with h22 | hR6
                · exact regionSat_of_eq web H Q sponge src emptySrc h22
                    (empty_region hp (editContractsFor web H Q) (by unfold editContractsFor editEntryId; simp))
                · exact regionSat_of_eq web H Q sponge src roundsSrc (List.mem_singleton.mp hR6) (@editRounds_region web H Q sponge)
  exact fun src hsrc => all src hsrc

/-- **Whole-book soundness of `(editChildBookFor web)`**: every accepted `BookSem` run at
entry region `0` satisfies `EditChildRunOk`. -/
theorem editChild_run {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (mem : Heap) (r : SRec) (hder : BookSem (editChildBookFor web) mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    EditRunFor web H Q keccakP12Perm mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have hIds : ∀ src ∈ (editChildBookFor web).srcs, src.regionId < 2 ^ 64 := fun src hsrc => by
    have hm := List.mem_map_of_mem (f := (·.regionId)) hsrc
    rw [editChild_ids, List.mem_range] at hm
    exact Nat.lt_trans hm (by decide)
  have hall := prove_sembook_all_records (editChildBookFor web) hIds sponge (editContractsFor web H Q)
    (editChild_regions web hs hp) mem r hder hst
  rw [hreg] at hall
  simpa [editContractsFor, editEntryId] using hall

end

theorem directoryEditChild_run {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (mem : Heap) (r : SRec) (hder : BookSem directoryEditChildBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    EditChildRunOk H Q keccakP12Perm mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret :=
  editChild_run false hs hp mem r hder hreg hst

private theorem commitD50_eq {H : Comp} {Q : Asked} (hNoBreak : ¬ Book.Broken H Q)
    {x y : D50}
    (hx : Q ⟨x.a, x.b, x.c, x.d⟩ ⟨x.e, x.f, x.g, 0#64⟩)
    (hy : Q ⟨y.a, y.b, y.c, y.d⟩ ⟨y.e, y.f, y.g, 0#64⟩)
    (heq : commitD50 H x = commitD50 H y) : x = y := by
  have hcoll : ⟨x.a, x.b, x.c, x.d⟩ = (⟨y.a, y.b, y.c, y.d⟩ : Dg) ∧
      ⟨x.e, x.f, x.g, 0#64⟩ = (⟨y.e, y.f, y.g, 0#64⟩ : Dg) :=
    Classical.byContradiction fun hne =>
      hNoBreak (Or.inl ⟨⟨x.a, x.b, x.c, x.d⟩, ⟨x.e, x.f, x.g, 0#64⟩,
        ⟨y.a, y.b, y.c, y.d⟩, ⟨y.e, y.f, y.g, 0#64⟩, hx, hy,
        fun hpair => hne ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩, heq⟩)
  cases x; cases y
  simp only [Dg.mk.injEq] at hcoll
  simp only [D50.mk.injEq]
  exact ⟨hcoll.1.1, hcoll.1.2.1, hcoll.1.2.2.1, hcoll.1.2.2.2, hcoll.2.1, hcoll.2.2.1, hcoll.2.2.2.1⟩

private theorem receiptRoster_eq {H : Comp} {Q : Asked} (hNoBreak : ¬ Book.Broken H Q)
    {r1 r2 : ReceiptRosterVal}
    (h1 : ChainIn H Q Dg.zero (⟨r1.threshold, r1.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map r1.rk))
    (h2 : ChainIn H Q Dg.zero (⟨r2.threshold, r2.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map r2.rk))
    (heq : r1.commit H = r2.commit H) : r1 = r2 := by
  have hL := chain_eq hNoBreak h1 h2 heq
  rcases List.cons.inj hL with ⟨hHdr, hMap⟩
  have ht : r1.threshold = r2.threshold := congrArg Dg.a hHdr
  have hn : r1.totalSeats = r2.totalSeats := congrArg Dg.b hHdr
  have hrk : r1.rk = r2.rk := by
    funext i
    have hget := congrArg (fun l => l.getD i.val Dg.zero) hMap
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp : i.val < (List.finRange 10).length),
      List.getElem_finRange, Option.map_some, Option.getD_some] at hget
    simpa [Fin.eta] using hget
  cases r1; cases r2; simp only [ReceiptRosterVal.mk.injEq] at *; exact ⟨ht, hn, hrk⟩

/-- **Pin-to-Proof Theorem (`directoryEditChild_verified`)**:
Given an accepted `BookSem directoryEditChildBook` run at entry region `0` whose carry pins
`config = chain H [chain H [chain H [commitD50 H toprfKey, commitD50 H home, leaseCfg.treasury,
  ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩, roster.commit H], credShape],
  editPin, gatePin, studioPin]`
and whose settled root `recAt mem (mem r.ret).1` equals `H post (chain H [Edit.vk, a, b, meta0Dg, meta1Dg, w0..w19])`,
either `Book.Broken H Q` (a sponge collision) OR those exact `(toprfKey, home, leaseCfg, roster, post, a, b, meta0Dg, meta1Dg, w)`
satisfy:
1. Both 397-byte `DRGDIR/STATE/v3` preimages hash to `a` and `b` with `toprfKey` and `wheel = 0` and immutable `epoch`/`batchSeq`/`window`;
2. `ActionTreesOk` (depth-32 gap/record/queue trees, 256-bit nullifier tree, O(1) receipts, pinned lease policy & atomic StepBook payment binding, paid renewal with grace, post-grace replacement, disjoint refusals `3..5`, exact `DRGDIR/{REGISTER,UPDATE,CLOCK}` statement & `DRGDIR/EDIT/v1` `w[16..20]`, modes `0..2`, read-time expiry);
3. `EditAuthOk` (FIPS 204 `mldsa44Pure` + exact `principalPin`/`scopedSecretKey`/`hashSpubKey`/`GlobalCertOk` `DRGCER04` threshold receipts for every `Register`, `EnqueueForced`, `DrainForced`, and `Update`). -/
theorem directoryEditChild_verified {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (mem : Heap) (r : SRec) (hder : BookSem directoryEditChildBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64)
    (toprfKey home : D50) (leaseCfg : LeaseCfgVal) (roster : ReceiptRosterVal)
    (credShape editPin gatePin studioPin : Dg)
    (hPin : dgAt r.carry 4 =
      chain H [chain H [chain H [commitD50 H toprfKey, commitD50 H home,
        leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
        roster.commit H], credShape],
        editPin, gatePin, studioPin])
    (hAskTop : Q ⟨toprfKey.a, toprfKey.b, toprfKey.c, toprfKey.d⟩ ⟨toprfKey.e, toprfKey.f, toprfKey.g, 0#64⟩)
    (hAskHome : Q ⟨home.a, home.b, home.c, home.d⟩ ⟨home.e, home.f, home.g, 0#64⟩)
    (hAskRoster : ChainIn H Q Dg.zero (⟨roster.threshold, roster.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map roster.rk))
    (hAskDirAuth : ChainIn H Q Dg.zero [commitD50 H toprfKey, commitD50 H home,
      leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
      roster.commit H])
    (hAskAuth : ChainIn H Q Dg.zero [chain H [commitD50 H toprfKey, commitD50 H home,
      leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
      roster.commit H], credShape])
    (hAskCfg : ChainIn H Q Dg.zero [chain H [chain H [commitD50 H toprfKey, commitD50 H home,
      leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
      roster.commit H], credShape],
      editPin, gatePin, studioPin])
    (post a b meta0Dg meta1Dg : Dg) (w : Nat → Word)
    (hFactAsk : ChainIn H Q Dg.zero [
      circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
      ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
      ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩])
    (hSetAsk : Q post (chain H [
      circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
      ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
      ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩]))
    (hSettled : recAt mem (mem r.ret).1 = H post (chain H [
      circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
      ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
      ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩])) :
    Book.Broken H Q ∨
    ∃ (pre : Frame) (inst : Dg) (nonce : Word)
      (pre397 post397 : Nat → Word) (m0 m1 : DirectoryMeta) (act : ActionVal) (qw : QueueVal)
      (pay : PayVal) (stmt spubPath : D50) (mlDsaBase : Word)
      (gapPath freePath recPath qPath qNextPath : List D50) (nfPath : List Dg),
      pre.config = dgAt r.carry 4 ∧
      dgAt r.carry 0 = chainFrom H (pre.commit H) [inst, pay.tx, pay.dirKey, ⟨nonce, w 2, 1#64, 0#64⟩] ∧
      ChainIn H Q (pre.commit H) [inst, pay.tx, pay.dirKey, ⟨nonce, w 2, 1#64, 0#64⟩] ∧
      pre.directory = H a meta0Dg ∧
      post = (Frame.mk (H b meta1Dg) pre.studio pre.doors (dgAt r.carry 4)).commit H ∧
      ValidPreimage397 pre397 ∧ ValidPreimage397 post397 ∧
      (∃ before : Word, hash397 keccakP12Perm pre397 before = a ∧ before.toNat ≤ (w 1).toNat ∧
        (before = w 1 ∨ (extractStateFields pre397).queueHead = d50Zero)) ∧ hash397 keccakP12Perm post397 (w 2) = b ∧
      (extractStateFields pre397).toprfKey = toprfKey ∧ (extractStateFields post397).toprfKey = toprfKey ∧
      (extractStateFields pre397).wheel = d50Zero ∧ (extractStateFields post397).wheel = d50Zero ∧
      extractWord pre397 265 = extractWord post397 265 ∧
      extractWord pre397 273 = extractWord post397 273 ∧
      (extractStateFields pre397).window = (extractStateFields post397).window ∧
      m0.commit H = meta0Dg ∧ m1.commit H = meta1Dg ∧
      ActionTreesOk H Q keccakP12Perm home leaseCfg pay w (extractStateFields pre397) (extractStateFields post397)
        m0 m1 act qw stmt gapPath freePath recPath qPath qNextPath nfPath ∧
      EditAuthOk keccakP12Perm mem mlDsaBase roster (w 0) act.mode toprfKey stmt act.nameKey spubPath act.oldOwnerPin := by
  by_cases hBroken : Book.Broken H Q
  · exact Or.inl hBroken
  · obtain ⟨run, hrun⟩ := directoryEditChild_run hs hp mem r hder hreg hst
    -- Invert config -> authority -> dirAuthority -> (toprfKey, home, leaseCfg, roster)
    have hCfgL := chain_eq hBroken hrun.cfgChain hAskCfg (hrun.cfgVal.symm.trans hPin)
    have hAuthL := chain_eq hBroken hrun.authChain hAskAuth (List.cons.inj hCfgL).1
    have hDirAuthL := chain_eq hBroken hrun.dirAuthChain hAskDirAuth (List.cons.inj hAuthL).1
    simp only [webTail, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons.injEq, Dg.mk.injEq, and_true] at hDirAuthL
    obtain ⟨hTopC, hHomeC, hTreasEq, ⟨hPriceEq, hTermEq, hGraceEq⟩, hRosterC⟩ := hDirAuthL
    have hTopEq : run.toprfKey = toprfKey := commitD50_eq hBroken hrun.toprfAsked hAskTop hTopC
    have hHomeEq : run.home = home := commitD50_eq hBroken hrun.homeAsked hAskHome hHomeC
    have hLeaseEq : run.leaseCfg = leaseCfg := by
      rcases hrc : run.leaseCfg with ⟨t1, p1, m1, g1⟩
      rcases leaseCfg with ⟨t2, p2, m2, g2⟩
      rw [hrc] at hTreasEq hPriceEq hTermEq hGraceEq
      dsimp only at hTreasEq hPriceEq hTermEq hGraceEq
      simp only [hTreasEq, hPriceEq, hTermEq, hGraceEq]
    have hRosterEq : run.roster = roster := receiptRoster_eq hBroken hrun.rosterChain hAskRoster hRosterC
    -- Invert settled root -> (post, fact) -> (a, b, meta0Dg, meta1Dg, w[0..20])
    obtain ⟨hFCh, hSetQ, hRetEq⟩ := hrun.factBlocks
    simp only [webTail, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hFCh hSetQ hRetEq
    have hSetPair : run.post = post ∧
        chain H [circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit,
          hash397 keccakP12Perm run.pre397 run.before, hash397 keccakP12Perm run.post397 (run.w 2),
          run.meta0Dg, run.meta1Dg,
          ⟨run.w 0, run.w 1, run.w 2, run.w 3⟩, ⟨run.w 4, run.w 5, run.w 6, run.w 7⟩,
          ⟨run.w 8, run.w 9, run.w 10, run.w 11⟩, ⟨run.w 12, run.w 13, run.w 14, run.w 15⟩,
          ⟨run.w 16, run.w 17, run.w 18, run.w 19⟩] =
        chain H [circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
          ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
          ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩] :=
      Classical.byContradiction fun hne =>
        hBroken (Or.inl ⟨run.post, _, post, _, hSetQ, hSetAsk,
          fun hpair => hne ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩,
          hRetEq.symm.trans hSettled⟩)
    have hFactL := (List.cons.inj (chain_eq hBroken hFCh hFactAsk hSetPair.2)).2
    simp only [List.cons.injEq, Dg.mk.injEq, and_true] at hFactL
    obtain ⟨haEq, hbEq, hm0Eq, hm1Eq,
      ⟨hw0, hw1, hw2, hw3⟩, ⟨hw4, hw5, hw6, hw7⟩, ⟨hw8, hw9, hw10, hw11⟩,
      ⟨hw12, hw13, hw14, hw15⟩, ⟨hw16, hw17, hw18, hw19⟩⟩ := hFactL
    have hTrees := hrun.treesOk
    have hAuth : EditAuthOk keccakP12Perm mem run.mlDsaBase run.roster (run.w 0)
        run.act.mode run.toprfKey run.stmt run.act.nameKey run.spubPath run.act.oldOwnerPin := hrun.authOk
    rw [hHomeEq, hLeaseEq] at hTrees
    rw [hTopEq, hRosterEq] at hAuth
    have hTop0 : (extractStateFields run.pre397).toprfKey = toprfKey := hrun.sf0Top.trans hTopEq
    have hTop1 : (extractStateFields run.post397).toprfKey = toprfKey := hrun.sf1Top.trans hTopEq
    have hTreesW : ActionTreesOk H Q keccakP12Perm home leaseCfg ⟨run.tx, run.key, run.payerKey, run.paySaltSeed⟩ w
        (extractStateFields run.pre397) (extractStateFields run.post397)
        run.m0 run.m1 run.act run.qw run.stmt run.gapPath run.freePath run.recPath run.qPath run.qNextPath run.nfPath := by
      exact {
        metaMatchesSf0 := hTrees.metaMatchesSf0
        metaMatchesSf1 := hTrees.metaMatchesSf1
        gapLen := hTrees.gapLen
        freeLen := hTrees.freeLen
        recLen := hTrees.recLen
        nfLen := hTrees.nfLen
        canLo := hTrees.canLo
        canHi := hTrees.canHi
        canName := hTrees.canName
        canStmt := hTrees.canStmt
        canGapPath := hTrees.canGapPath
        canFreePath := hTrees.canFreePath
        canRecPath := hTrees.canRecPath
        gapIdxBound := hTrees.gapIdxBound
        nextFree0Bound := hTrees.nextFree0Bound
        nextFree1Bound := hTrees.nextFree1Bound
        validBranch := by simpa [hw0, hw12] using hTrees.validBranch
        refusalZeroUnlessRefused := by simpa [hw0, hw12] using hTrees.refusalZeroUnlessRefused
        w11One := by simpa [hw11] using hTrees.w11One
        stmtAndEdit := by simpa [hw0, hw2, hw10, hw16, hw17, hw18, hw19] using hTrees.stmtAndEdit
        queueReceipts := {
          qPathLen := hTrees.queueReceipts.qPathLen
          qNextPathLen := hTrees.queueReceipts.qNextPathLen
          canQPath := hTrees.queueReceipts.canQPath
          canQNextPath := hTrees.queueReceipts.canQNextPath
          onEnqueue := by simpa [hw0, hw1] using hTrees.queueReceipts.onEnqueue
          onDrain := by simpa [hw0, hw1, hw12, hw13] using hTrees.queueReceipts.onDrain
          onTick := by simpa [hw0, hw13] using hTrees.queueReceipts.onTick
          onRegOrUpd := by simpa [hw0] using hTrees.queueReceipts.onRegOrUpd }
        onRegEnqDrain := by simpa [hw0, hw1, hw3, hw4, hw7, hw8] using hTrees.onRegEnqDrain
        onFreshAdd := by simpa [hw0, hw1, hw2, hw5, hw6, hw9, hw10, hw12, hw14, hw15] using hTrees.onFreshAdd
        onReplaceAdd := by simpa [hw0, hw1, hw2, hw5, hw6, hw7, hw9, hw10, hw12, hw14, hw15] using hTrees.onReplaceAdd
        onUpdate := by simpa [hw0, hw1, hw2, hw3, hw5, hw7, hw8, hw9, hw10, hw14, hw15] using hTrees.onUpdate
        onEnqueue := by simpa [hw0, hw1, hw2, hw13, hw14, hw15] using hTrees.onEnqueue
        onTick := by simpa [hw0, hw1, hw2, hw13, hw14, hw15] using hTrees.onTick
        onRefuse := by simpa [hw0, hw1, hw2, hw5, hw6, hw9, hw10, hw12, hw14, hw15] using hTrees.onRefuse }
    have hAuthW : EditAuthOk keccakP12Perm mem run.mlDsaBase roster (w 0) run.act.mode toprfKey run.stmt
        run.act.nameKey run.spubPath run.act.oldOwnerPin := by
      simpa [EditAuthOk, hw0] using hAuth
    have hSlotW : run.slot = w 2 := hrun.slotEq.trans hw2
    have hBoundV' : dgAt r.carry 0 =
        chainFrom H (run.pre.commit H) [run.inst, run.tx, run.key, ⟨run.nonce, w 2, 1#64, 0#64⟩] := by
      simpa [hSlotW] using hrun.boundVal
    have hBoundCh' : ChainIn H Q (run.pre.commit H)
        [run.inst, run.tx, run.key, ⟨run.nonce, w 2, 1#64, 0#64⟩] := by
      simpa [hSlotW] using hrun.boundChain
    have hDirPre' : run.pre.directory = H a meta0Dg := by
      simpa [haEq, hm0Eq] using hrun.dirPre
    have hPostVal' : post = (Frame.mk (H b meta1Dg) run.pre.studio run.pre.doors (dgAt r.carry 4)).commit H := by
      simpa [hSetPair.1, hbEq, hm1Eq] using hrun.postVal
    exact Or.inr ⟨run.pre, run.inst, run.nonce, run.pre397, run.post397, run.m0, run.m1, run.act, run.qw,
      ⟨run.tx, run.key, run.payerKey, run.paySaltSeed⟩, run.stmt, run.spubPath,
      run.mlDsaBase, run.gapPath, run.freePath, run.recPath, run.qPath, run.qNextPath, run.nfPath,
      hrun.preCfg, hBoundV', hBoundCh', hDirPre', hPostVal',
      hrun.validPre, hrun.validPost, ⟨run.before, haEq, Nat.le_trans hrun.ticked.1 (Nat.le_of_eq (congrArg BitVec.toNat hw1)), hrun.ticked.2.imp (·.trans hw1) id⟩, hw2 ▸ hbEq, hTop0, hTop1,
      hrun.sf0Wheel, hrun.sf1Wheel, hrun.epochEq, hrun.batchSeqEq, hrun.windowEq,
      hrun.meta0Val.symm.trans hm0Eq, hrun.meta1Val.symm.trans hm1Eq, hTreesW, hAuthW⟩

/-- **Non-Vacuous Tooth**: under the pinned config (including lease policy and TOPRF receipt roster),
bound request `dgAt r.carry 0`, and settled root for any fixed `(toprfKey, home, leaseCfg, roster,
post, a, b, meta0Dg, meta1Dg, w[0..20])`, `directoryEditChildBook` cannot accept an edit with
`w 0 ∈ {0, 1, 2, 3}` (`Register`, `EnqueueForced`, `DrainForced`, or `Update`) without either a
sponge collision (`Book.Broken H Q`) or a pre-state `Frame` / request binding tying `dgAt r.carry 0`
to `pay.tx`, `pay.dirKey`, `w 2`, `H a meta0Dg`, and `post = (Frame.mk (H b meta1Dg) pre.studio pre.doors cfg).commit H`,
a FIPS 204 ML-DSA-44 signature (`mldsa44Pure`) by a 1,312-byte key `pk` matching
`oldOwnerPin` / `nameKey` / `GlobalCertOk` (`DRGCER04` threshold receipts under `roster`)
over the exact statement hashed into `w[16..20] = hashEdit(home, w 0, stmt, evCommit)`,
and satisfaction of the pinned lease-payment / renewal / replacement / tree invariants. -/
#tooth tooth_edit_child_binds_pin_trees_and_mldsa44 :
    ∀ {H : Comp} {Q : Asked} {sponge : SpongeRel},
      IsComp H Q sponge → Book.IsPerm keccakP12Perm sponge →
      ∀ (mem : Heap) (r : SRec)
        (toprfKey home : D50) (leaseCfg : LeaseCfgVal) (roster : ReceiptRosterVal)
        (credShape editPin gatePin studioPin : Dg)
        (post a b meta0Dg meta1Dg : Dg) (w : Nat → Word),
      BookSem directoryEditChildBook mem sponge r →
      r.region = 0#64 → r.status = 0#64 →
      dgAt r.carry 4 =
        chain H [chain H [chain H [commitD50 H toprfKey, commitD50 H home,
          leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
          roster.commit H], credShape],
          editPin, gatePin, studioPin] →
      Q ⟨toprfKey.a, toprfKey.b, toprfKey.c, toprfKey.d⟩ ⟨toprfKey.e, toprfKey.f, toprfKey.g, 0#64⟩ →
      Q ⟨home.a, home.b, home.c, home.d⟩ ⟨home.e, home.f, home.g, 0#64⟩ →
      ChainIn H Q Dg.zero (⟨roster.threshold, roster.totalSeats, 0#64, 0#64⟩ :: (List.finRange 10).map roster.rk) →
      ChainIn H Q Dg.zero [commitD50 H toprfKey, commitD50 H home,
        leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
        roster.commit H] →
      ChainIn H Q Dg.zero [chain H [commitD50 H toprfKey, commitD50 H home,
        leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
        roster.commit H], credShape] →
      ChainIn H Q Dg.zero [chain H [chain H [commitD50 H toprfKey, commitD50 H home,
        leaseCfg.treasury, ⟨leaseCfg.leasePrice, leaseCfg.maxTerm, leaseCfg.graceSlots, 0#64⟩,
        roster.commit H], credShape],
        editPin, gatePin, studioPin] →
      ChainIn H Q Dg.zero [
        circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
        ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
        ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩] →
      Q post (chain H [
        circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
        ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
        ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩]) →
      recAt mem (mem r.ret).1 = H post (chain H [
        circuitVk PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit, a, b, meta0Dg, meta1Dg,
        ⟨w 0, w 1, w 2, w 3⟩, ⟨w 4, w 5, w 6, w 7⟩, ⟨w 8, w 9, w 10, w 11⟩,
        ⟨w 12, w 13, w 14, w 15⟩, ⟨w 16, w 17, w 18, w 19⟩]) →
      Book.Broken H Q ∨
      ∃ (pre : Frame) (inst : Dg) (nonce : Word)
        (act : ActionVal) (pay : PayVal) (stmt spubPath : D50) (mlDsaBase : Word),
        pre.config = dgAt r.carry 4 ∧
        dgAt r.carry 0 = chainFrom H (pre.commit H) [inst, pay.tx, pay.dirKey, ⟨nonce, w 2, 1#64, 0#64⟩] ∧
        ChainIn H Q (pre.commit H) [inst, pay.tx, pay.dirKey, ⟨nonce, w 2, 1#64, 0#64⟩] ∧
        pre.directory = H a meta0Dg ∧
        post = (Frame.mk (H b meta1Dg) pre.studio pre.doors (dgAt r.carry 4)).commit H ∧
        (⟨w 16, w 17, w 18, w 19⟩ : Dg) = hashEdit keccakP12Perm home (w 0) stmt
          (if w 0 = 3#64 then act.oldOwnerPin
           else if w 0 = 1#64 ∨ w 0 = 2#64 then act.payDig
           else Dg.zero) ∧
        (((w 0 = 0#64 ∨ w 0 = 1#64) ∧ act.mode = 2#64) → LeasePaymentOk H stmt leaseCfg pay) ∧
        EditAuthOk keccakP12Perm mem mlDsaBase roster (w 0) act.mode toprfKey stmt act.nameKey spubPath act.oldOwnerPin := by
  intro H Q sponge hs hp mem r toprfKey home leaseCfg roster credShape editPin gatePin studioPin
    post a b meta0Dg meta1Dg w hder hreg hst hPin hTopQ hHomeQ hRosCh hDA hA hC hF hSQ hSet
  rcases directoryEditChild_verified hs hp mem r hder hreg hst toprfKey home leaseCfg roster credShape editPin gatePin studioPin
    hPin hTopQ hHomeQ hRosCh hDA hA hC post a b meta0Dg meta1Dg w hF hSQ hSet with hBr |
    ⟨pre, inst, nonce, _, _, _, _, act, _, pay, stmt, spubPath, mlDsaBase, _, _, _, _, _, _,
      hPreCfg, hBoundV, hBoundCh, hDirPre, hPostV, _, _, _, _, _, _, _, _, _, _, _, _, _, hTr, hAu⟩
  · exact Or.inl hBr
  · refine Or.inr ⟨pre, inst, nonce, act, pay, stmt, spubPath, mlDsaBase,
      hPreCfg, hBoundV, hBoundCh, hDirPre, hPostV, hTr.stmtAndEdit.2.2.2, ?_, hAu⟩
    rintro ⟨h01, hm2⟩
    have h012 : w 0 = 0#64 ∨ w 0 = 1#64 ∨ w 0 = 2#64 := by rcases h01 with h | h; exact .inl h; exact .inr (.inl h)
    exact ((hTr.onRegEnqDrain h012).2.2.2.2.2.2.2.1 h01 hm2).2.2

#assert_std_axioms editEntryM_bwp editChild_run directoryEditChild_run directoryEditChild_verified
  tooth_edit_child_binds_pin_trees_and_mldsa44

end PanZk.Zkvm.SolanaSquared.DirectoryEditChild

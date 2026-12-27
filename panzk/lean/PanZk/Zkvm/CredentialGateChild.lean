-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrameSound
import PanZk.Zkvm.CredentialGate

/-!
# Pinned Credential Gate Receiver (`gatePin`)

The transparent child state book invoked by `SolanaSquaredDirectoryLeg.entryM`
for `.scoped` (`code = 2`) and `.trade` (`code = 3`) via `requireChildM`.

Inside the VM, this book:
1. Opens the immutable account `config` (`dwAt 6`) and its `authority` root
   (`chain [dirAuthority, credHidingShape]`), pinning the non-zero hiding
   verifier descriptor `sem_vm/verifier/credential/verifier.desc`.
2. Opens the request binding `bound` (`dwAt 2`) and the pre-state `Frame`
   and `Doors` commitment (`hashD standing (hashD history oldTags)`).
3. Opens `standing` into the venue's `CredentialPolicy`, `Era` roots,
   256-bit `revokedRoot`, and canonical 50-byte `policyDigest`.
   Note that `standing` (including `revokedRoot`) is pinned in the door's
   `Doors` commitment at genesis; no on-ledger revocation transition updates
   `standing` yet.
4. Verifies every `CredentialGate.Admits` policy check on the 47 public words
   `pub_io`, checks mode-specific scope/tag/port constraints, and walks a
   256-bit empty-leaf path proving `scopeTag` is absent from `revokedRoot`.
   - For `.scoped` (`code = 2`), `scope ≠ 0` and `scopeTag ≠ 0`, so the 256-bit
     path proves the presentation's actual `scopeTag` is unrevoked.
   - For `.trade` (`code = 3`), `scope = 0`, `scopeTag = 0`, and `port ≠ 0`, so
     the 256-bit path opens index `0` and says nothing about credential revocation
     (standard credential doors refuse trades whenever anything is revoked).
     Moreover, `.trade` only checks `port ≠ 0` and does not couple `port` to a
     spend leg of the same transaction; `.trade` must not be advertised as
     L1-proved until spend coupling is wired.
5. Invokes `childM hidingBase` on the pinned `credHidingShape` descriptor and
   compares all 47 `pub_io` words AND all 8 little-endian words of the 62-byte
   `UniformBlindVcCircuit::machine_context(&binding)` (`CONTEXT_TAG || binding`).
6. Recomputes `fact` and settles to `hashD post fact` (`StateAbi ⟨4, 0⟩`).
-/
namespace PanZk.Zkvm.SolanaSquared.CredentialGateChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp regionC_id)
open PanZk.Zkvm.SolanaSquared.DirectoryFrame
  (Wire Frame commitM commitM_bwp siblings ExtendsPath)
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine has_of machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

/-- Little-endian words of `CONTEXT_TAG = b"panzk-zkvm/uniform-blind-vc/v1"` (30 bytes). -/
def ctxTag0 : Word := 0x6b7a2d6b7a6e6170#64
def ctxTag1 : Word := 0x6f66696e752f6d76#64
def ctxTag2 : Word := 0x646e696c622d6d72#64
def ctxTag3 : Word := 0x000031762f63762d#64

/-- Pure specification of the 8 little-endian 64-bit words of
`CONTEXT_TAG (30B) || binding (32B)` (62 bytes, zero-padded in high 16 bits of word 7). -/
def packContext (b : Dg) : List Word :=
  [ ctxTag0,
    ctxTag1,
    ctxTag2,
    ctxTag3 ^^^ (b.a <<< 48),
    (b.a >>> 16) ^^^ (b.b <<< 48),
    (b.b >>> 16) ^^^ (b.c <<< 48),
    (b.c >>> 16) ^^^ (b.d <<< 48),
    b.d >>> 16 ]

/-- Constant 4-word Mosaic VK digest of a `SlabCircuit` (matches `Mosaic.constantKey`). -/
def circuitVk (c : Dsig.Compiler.SlabCircuit.SlabCircuit) : Dg :=
  let bytes := Dsig.Compiler.MosaicVk.circuitMosaicVk ⟨c, []⟩
  let atByte := fun i => PanZk.Zkvm.MosaicVkRegistry.packWord64LE ((bytes.drop i).take 8)
  ⟨atByte 0, atByte 8, atByte 16, atByte 24⟩

/-- Pack `CONTEXT_TAG (30B) || binding (32B)` into 8 little-endian `u64` words. -/
def packContextM (b : DW) : SemM (List Wire) := do
  let w0 ← constW ctxTag0
  let w1 ← constW ctxTag1
  let w2 ← constW ctxTag2
  let t3 ← constW ctxTag3
  let aLo ← shlW b.a 48
  let w3 ← xorW t3 aLo
  let aHi ← shrW b.a 16
  let bLo ← shlW b.b 48
  let w4 ← xorW aHi bLo
  let bHi ← shrW b.b 16
  let cLo ← shlW b.c 48
  let w5 ← xorW bHi cLo
  let cHi ← shrW b.c 16
  let dLo ← shlW b.d 48
  let w6 ← xorW cHi dLo
  let w7 ← shrW b.d 16
  return [w0, w1, w2, w3, w4, w5, w6, w7]

/-- Climb a single 256-bit Merkle path limb (64 levels), LSB first. -/
def emptyLimbM (cur : DW) (cursor : Wire) : List DW → SemM DW
  | [] => pure cur
  | s :: rest => do
    let side ← bit0W cursor
    let nxt ← hashD (← muxD side s cur) (← muxD side cur s)
    emptyLimbM nxt (← shrW cursor 1) rest

/-- Prove that `index` holds an empty leaf (`0`) in a 256-bit sparse Merkle root. -/
def emptyPath256M (index root z : DW) (sibling : Nat → DW) : SemM Unit := do
  let a ← emptyLimbM z index.a (siblings sibling 0)
  let b ← emptyLimbM a index.b (siblings sibling 64)
  let c ← emptyLimbM b index.c (siblings sibling 128)
  let d ← emptyLimbM c index.d (siblings sibling 192)
  sameD d root

/-- Compare a list of wires against consecutive words of `o` starting at `start`. -/
def checkWordsM (o : Wire) (start : Nat) : List Wire → SemM Unit
  | [] => pure ()
  | w :: rest => do
    requireEqW w (← wordM o start)
    checkWordsM o (start + 1) rest

/-- Verify the pinned hiding `UniformBlindVc` child (`sem_vm/verifier/credential/verifier.desc`)
at `base`, checking its descriptor name `shape`, all 47 `pub_io` words, and all 8 packed
context words (`CONTEXT_TAG || binding`). -/
def receiveCredentialM (base : Wire) (shape : DW) (pubWords : List Wire) (binding : DW) : SemM Unit := do
  let o ← childM base
  sameD shape (← fourM (fun i => wordM o (0 + i)) 0)
  checkWordsM o nameWords pubWords
  let ctx ← packContextM binding
  checkWordsM o (nameWords + pubWords.length) ctx

/-- Check `disclosed[i] == shown[i]` whenever bit `i` of `mustShow` is set. -/
def checkShownAttrM (mustShow : Wire) (i : Nat) (shown disclosed : Wire) : SemM Unit := do
  let shifted ← shrW mustShow (UInt8.ofNat i)
  let bit ← bit0W shifted
  let expected ← muxW bit shown disclosed
  requireEqW disclosed expected

/-- Entry region (`id = 9`, `StateAbi ⟨4, 0⟩`) of the pinned credential gate receiver.

Heap layout (2 words per cons cell):
- Cells `0..34` (`68` words = `block 0..16`):
  - `0`: `tx`, `1`: `key`, `2`: `⟨nonce, slot, hidingBase, code⟩`
  - `3`: `authority`, `4`: `editPin`, `5`: `gatePin`, `6`: `studioPin`
  - `7`: `directory`, `8`: `studio`, `9`: `doors`, `10`: `standing`, `11`: `history`
  - `12`: `inst`, `13`: `dirAuthority`, `14`: `credHidingShape`, `15`: `oldTags`, `16`: `post`
- Cells `34..54` (`40` words = `sBlock 0..9`, opening `standing`):
  - `0`: `issuerPkDigest`, `1`: `capRootDigest`, `2`: `credRoot`, `3`: `regRoot`, `4`: `revokedRoot`
  - `5`: `⟨schemaId, issuerEpoch, mustShow, portFlag⟩`
  - `6`: `⟨shown0, shown1, shown2, shown3⟩`
  - `7`: `⟨shown4, shown5, rangeLo, rangeHi⟩`
  - `8`: `policyDigestLo`, `9`: `policyDigestHi` (50-byte `policy.digest()`, high 48 bits of word 2 and all of word 3 zero)
- Cells `54..80` (`52` words = `w 0..51`): `pub_io[0..47]`, `w 47 = 0`, `subject = dg 48`.
- Cells `80..592` (`1024` words = `256` 4-word siblings for `revokedRoot` non-membership of `scopeTag`).
-/
def gateEntryM : SemM Wire := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let header := (← cellsM zero 34).toArray
  let x := fun i => header[i]?.getD zero
  let block := fun i => (⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩ : DW)
  let tx := block 0
  let key := block 1
  let nonce := x 8
  let slot := x 9
  let hidingBase := x 10
  let code := x 11
  let authority := block 3
  let dirAuthority := block 13
  let credHidingShape := block 14
  let standing := block 10
  let history := block 11
  let inst := block 12
  let oldTags := block 15
  let post := block 16
  -- 1. Pin config (`dwAt 6`) and immutable authority -> `credHidingShape`.
  let config ← chainM z [authority, block 4, block 5, block 6]
  sameD config (dwAt 6)
  sameD (← chainM z [dirAuthority, credHidingShape]) authority
  requireW (← ~w (← eqD credHidingShape z))
  -- 2. Pin `bound` (`dwAt 2`), pre-frame, `doors`, and `code ∈ {2, 3}`.
  let pre ← commitM (block 7) (block 8) (block 9) config
  let bound ← chainM pre [inst, tx, key, ⟨nonce, slot, code, zero⟩]
  sameD bound (dwAt 2)
  let isScoped ← eqW code (← constW 2#64)
  let isTrade ← eqW code (← constW 3#64)
  requireW (← orW isScoped isTrade)
  sameD (block 9) (← hashD standing (← hashD history oldTags))
  -- 3. Open `standing` into policy + era + revocation root + canonical 50B policy digest.
  let sCells ← constW 34#64
  let sArr := (← cellsM sCells 20).toArray
  let sw := fun i => sArr[i]?.getD zero
  let sBlock := fun i => (⟨sw (4 * i), sw (4 * i + 1), sw (4 * i + 2), sw (4 * i + 3)⟩ : DW)
  sameD standing (← chainM z ((List.range 10).map sBlock))
  let issuerPk := sBlock 0
  let capRoot := sBlock 1
  let credRoot := sBlock 2
  let regRoot := sBlock 3
  let revokedRoot := sBlock 4
  let schemaId := sw 20
  let issuerEpoch := sw 21
  let mustShow := sw 22
  let portFlag := sw 23
  let rangeLo := sw 30
  let rangeHi := sw 31
  let policyLo := sBlock 8
  let policyHi := sBlock 9
  requireEqW policyHi.d zero
  requireEqW (← shrW policyHi.c 16) zero
  -- 4. Read 47 `pub_io` words + padding zero + 4-word `subject` + 256 revocation siblings.
  let pCells ← constW 54#64
  let pArr := (← cellsM pCells (26 + 512)).toArray
  let w := fun i => pArr[i]?.getD zero
  let dg := fun i => (⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩ : DW)
  requireEqW (w 47) zero
  -- 5. Enforce every `CredentialGate.Admits` policy clause.
  sameD (dg 0) credRoot
  sameD (dg 4) issuerPk
  requireEqW (w 8) schemaId
  requireEqW (w 9) issuerEpoch
  requireEqW (← andW (w 10) mustShow) mustShow
  checkShownAttrM mustShow 0 (sw 24) (w 11)
  checkShownAttrM mustShow 1 (sw 25) (w 12)
  checkShownAttrM mustShow 2 (sw 26) (w 13)
  checkShownAttrM mustShow 3 (sw 27) (w 14)
  checkShownAttrM mustShow 4 (sw 28) (w 15)
  checkShownAttrM mustShow 5 (sw 29) (w 16)
  requireLeW rangeLo (w 17)
  requireLeW (w 18) rangeHi
  sameD (dg 27) capRoot
  sameD (dg 31) regRoot
  requireLeW slot (w 41)
  let scope := dg 19
  let tag := dg 23
  let port := dg 43
  let subject := dg 48
  let scopeNz ← ~w (← eqD scope z)
  let tagNz ← ~w (← eqD tag z)
  let portNz ← ~w (← eqD port z)
  -- `.scoped` requires `scope ≠ 0` and `tag ≠ 0`.
  requireW (← orW isTrade scopeNz)
  requireW (← orW isTrade tagNz)
  -- `.trade` requires `scope = 0`, `tag = 0`, and `port ≠ 0`.
  requireW (← orW isScoped (← ~w scopeNz))
  requireW (← orW isScoped (← ~w tagNz))
  requireW (← orW isScoped portNz)
  -- Policy `port` flag requires `port ≠ 0`.
  requireW (← orW (← isZeroW portFlag) portNz)
  -- 6. Prove `tag` is absent from `revokedRoot` via 256-level empty-leaf opening.
  emptyPath256M tag revokedRoot z (fun i => dg (52 + 4 * i))
  -- 7. Invoke the pinned hiding credential verifier child (`sem_vm/verifier/credential/verifier.desc`).
  requireLtW zero hidingBase
  let binding ← chainM z [policyLo, policyHi, scope, subject]
  receiveCredentialM hidingBase credHidingShape ((List.range 47).map w) binding
  -- 8. Recompute `fact` and settle to `hashD post fact` (`StateAbi ⟨4, 0⟩`).
  let vk ← Mosaic.constantKey (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2)
  let fact ← chainM z (vk :: standing :: (List.range 13).map (fun j => dg (4 * j)))
  let settled ← hashD post fact
  let root ← allocD settled
  return (← consAllocW root.fromHashPtr zero).fromConsPtr

def gateEntryId : Nat := 9

def credentialGateChildBook : SemBook :=
  { name := "ssq_credential_gate_child"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := TransparentMachine.machineBook.srcs ++
      [SemM.regionC gateEntryId "credential_gate_child" 1 8 gateEntryM] }

def emit (dir : String) : IO Unit := do
  let b := credentialGateChildBook
  unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
      b.srcs.any (fun src => src.regionId == gateEntryId) &&
      b.regions.all (fun r => decide (SemVmLinks.RegionWF b r)) do
    throw (IO.userError "invalid credential_gate_child state book")
  IO.FS.writeBinFile s!"{dir}/credential_gate_child.semstate" (encodeStateBook b ⟨4, 0⟩)

/-! ## Soundness (`SemBWP` & `BookSem` Extraction) -/

/-- A verified hiding credential proof at heap base `base`, matching descriptor `shape`,
the 47 public statement words `pubWords`, and the 8 packed context words `ctxWords`. -/
def CredentialChildVerified (C : SRec → Prop) (mem : Heap) (base : Word)
    (shape : Dg) (pubWords ctxWords : List Word) : Prop :=
  Closing.Checked C mem base shape ∧
    (∀ j, j < pubWords.length → Closing.outOf mem base (nameWords + j) = pubWords.getD j 0#64) ∧
    (∀ j, j < ctxWords.length →
      Closing.outOf mem base (nameWords + pubWords.length + j) = ctxWords.getD j 0#64)

/-- Complete opened standing structure matching `standing = chain H [...]`. -/
structure OpenedStanding where
  issuerPk : Dg
  capRoot : Dg
  credRoot : Dg
  regRoot : Dg
  revokedRoot : Dg
  schemaId : Word
  issuerEpoch : Word
  mustShow : Word
  portFlag : Word
  shown0 : Word
  shown1 : Word
  shown2 : Word
  shown3 : Word
  shown4 : Word
  shown5 : Word
  rangeLo : Word
  rangeHi : Word
  policyLo : Dg
  policyHi : Dg

def OpenedStanding.shownAt (s : OpenedStanding) : Nat → Word
  | 0 => s.shown0
  | 1 => s.shown1
  | 2 => s.shown2
  | 3 => s.shown3
  | 4 => s.shown4
  | 5 => s.shown5
  | _ => 0#64

def OpenedStanding.blocks (s : OpenedStanding) : List Dg :=
  [ s.issuerPk, s.capRoot, s.credRoot, s.regRoot, s.revokedRoot,
    ⟨s.schemaId, s.issuerEpoch, s.mustShow, s.portFlag⟩,
    ⟨s.shown0, s.shown1, s.shown2, s.shown3⟩,
    ⟨s.shown4, s.shown5, s.rangeLo, s.rangeHi⟩,
    s.policyLo, s.policyHi ]

/-- Structured postcondition proved by `gateEntryM_bwp` and `credentialGateChild_run`. -/
def GateChildRun (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (boundCfg config : Dg) (retPtr : Word) : Prop :=
  ∃ (dirAuth credShape : Dg) (editPin gatePin studioPin : Dg)
    (preF : Frame) (standing history oldTags post : Dg)
    (tx key inst : Dg) (nonce slot code hidingBase : Word)
    (st : OpenedStanding) (w : Nat → Word),
    let auth := chain H [dirAuth, credShape]
    let pubWords := (List.range 47).map w
    let scope : Dg := ⟨w 19, w 20, w 21, w 22⟩
    let tag : Dg := ⟨w 23, w 24, w 25, w 26⟩
    let port : Dg := ⟨w 43, w 44, w 45, w 46⟩
    let subject : Dg := ⟨w 48, w 49, w 50, w 51⟩
    let binding := chain H [st.policyLo, st.policyHi, scope, subject]
    let vk := circuitVk (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2)
    let fact := chain H (vk :: standing :: (List.range 13).map (fun j => ⟨w (4*j), w (4*j+1), w (4*j+2), w (4*j+3)⟩))
    config = chain H [auth, editPin, gatePin, studioPin] ∧
    ChainIn H Q Dg.zero [auth, editPin, gatePin, studioPin] ∧
    ChainIn H Q Dg.zero [dirAuth, credShape] ∧
    credShape ≠ Dg.zero ∧
    preF.config = config ∧
    boundCfg = chainFrom H (preF.commit H) [inst, tx, key, ⟨nonce, slot, code, 0#64⟩] ∧
    ChainIn H Q (preF.commit H) [inst, tx, key, ⟨nonce, slot, code, 0#64⟩] ∧
    (code = 2#64 ∨ code = 3#64) ∧
    preF.doors = H standing (H history oldTags) ∧
    Q standing (H history oldTags) ∧
    Q history oldTags ∧
    standing = chain H st.blocks ∧
    ChainIn H Q Dg.zero st.blocks ∧
    st.policyHi.d = 0#64 ∧ st.policyHi.c >>> 16 = 0#64 ∧
    w 47 = 0#64 ∧
    (⟨w 0, w 1, w 2, w 3⟩ : Dg) = st.credRoot ∧
    (⟨w 4, w 5, w 6, w 7⟩ : Dg) = st.issuerPk ∧
    w 8 = st.schemaId ∧ w 9 = st.issuerEpoch ∧
    (w 10 &&& st.mustShow) = st.mustShow ∧
    (∀ i, i < 6 → st.mustShow.getLsbD i = true → w (11 + i) = st.shownAt i) ∧
    st.rangeLo.toNat ≤ (w 17).toNat ∧ (w 18).toNat ≤ st.rangeHi.toNat ∧
    (⟨w 27, w 28, w 29, w 30⟩ : Dg) = st.capRoot ∧
    (⟨w 31, w 32, w 33, w 34⟩ : Dg) = st.regRoot ∧
    slot.toNat ≤ (w 41).toNat ∧
    (code = 2#64 → scope ≠ Dg.zero ∧ tag ≠ Dg.zero) ∧
    (code = 3#64 → scope = Dg.zero ∧ tag = Dg.zero ∧ port ≠ Dg.zero) ∧
    (st.portFlag ≠ 0#64 → port ≠ Dg.zero) ∧
    (∃ l : List Dg, l.length = 256 ∧ Path H Q l tag.nat Dg.zero st.revokedRoot) ∧
    0 < hidingBase.toNat ∧
    CredentialChildVerified C mem hidingBase credShape pubWords (packContext binding) ∧
    recAt mem (mem retPtr).1 = H post fact

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem extend_cons_empty {s a b x y : Dg} {l : List Dg} {i : Nat}
    (left : a = if decide (i % 2 = 1) then s else x)
    (right : b = if decide (i % 2 = 1) then x else s)
    (hash : Q a b) (h : ExtendsPath H Q l (i / 2) (H a b) y) :
    ExtendsPath H Q (s :: l) i x y := by
  intro tail hi r p
  have step := h tail hi r p
  simp only [List.cons_append, List.length_cons, Nat.pow_succ, Nat.mul_right_comm (2 ^ l.length) 2 hi]
  rw [Path, show (i + 2 ^ l.length * hi * 2) % 2 = i % 2 by omega,
    show (i + 2 ^ l.length * hi * 2) / 2 = i / 2 + 2 ^ l.length * hi by omega]
  by_cases bit : i % 2 = 1 <;> simp [bit] at left right ⊢ <;> subst a <;> subst b <;> exact ⟨hash, step⟩

private theorem four_limbs_empty {la lb lc ld : List Dg}
    (ha : la.length = 64) (hb : lb.length = 64) (hc : lc.length = 64) (hd : ld.length = 64)
    {x v a b c r : Dg}
    (pa : ExtendsPath H Q la x.a.toNat v a)
    (pb : ExtendsPath H Q lb x.b.toNat a b)
    (pc : ExtendsPath H Q lc x.c.toNat b c)
    (pd : ExtendsPath H Q ld x.d.toNat c r) :
    Path H Q (la ++ (lb ++ (lc ++ ld))) x.nat v r := by
  have p := pa _ _ _ (pb _ _ _ (pc _ _ _ (pd [] 0 r ⟨rfl, rfl⟩)))
  simp only [ha, hb, hc, hd, List.append_nil, Nat.mul_zero, Nat.add_zero] at p
  exact p

private theorem odd_bit_word (w : Word) : w.getLsbD 0 = decide (w.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

private theorem half_word (w : Word) : (w >>> (1 : UInt8).toNat).toNat = w.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight]
  have h1 : (1 : UInt8).toNat = 1 := rfl
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem packContextM_bwp {b : DW} (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (packContextM b) (fun o m _ =>
      n ≤ m ∧ (∀ w ∈ o, w.id < m) ∧ o.map (fun w => V w.id) = packContext (b.v V)) := by
  obtain ⟨ha, hbb, hc, hd⟩ := hb
  unfold packContextM
  bstep w0 hw0
  bstep w1 hw1
  bstep w2 hw2
  bstep t3 ht3
  bstep aLo haLo
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro w3 _ _ _ ⟨_, _, _, hw3⟩
  bstep aHi haHi
  bstep bLo hbLo
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro w4 _ _ _ ⟨_, _, _, hw4⟩
  bstep bHi hbHi
  bstep cLo hcLo
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro w5 _ _ _ ⟨_, _, _, hw5⟩
  bstep cHi hcHi
  bstep dLo hdLo
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro w6 _ _ _ ⟨_, _, _, hw6⟩
  bstep w7 hw7
  refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have h48 : (48 : UInt8).toNat = 48 := rfl
    have h16 : (16 : UInt8).toNat = 16 := rfl
    simp only [List.map_cons, List.map_nil, packContext, DW.v,
      hw0, hw1, hw2, hw3, ht3, haLo, hw4, haHi, hbLo, hw5, hbHi, hcLo, hw6, hcHi, hdLo, hw7, h48, h16]

theorem checkWordsM_bwp {o : Wire} (ho : o.id < n) (start : Nat) (ws : List Wire)
    (hws : ∀ w ∈ ws, w.id < n) :
    SemBWP mem sponge C V g true n es (checkWordsM o start ws) (fun _ m _ =>
      n ≤ m ∧ ∀ j, j < ws.length → heapStream mem (V o.id) (start + j) = (ws.map (fun w => V w.id)).getD j 0#64) := by
  induction ws generalizing start n es with
  | nil =>
    unfold checkWordsM
    refine .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ h => by cases h⟩
  | cons w rest ih =>
    obtain ⟨hw, hrest⟩ := List.forall_mem_cons.mp hws
    unfold checkWordsM
    refine (wordM_bwp ho start).step ?_
    intro mw _ _ _ ⟨_, hmw, hvmw⟩
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ _ _ _ ⟨_, _, heq⟩
    refine (ih (by omega) (start + 1) (fun u hu => Nat.lt_of_lt_of_le (hrest u hu) (by omega))).weaken ?_
    intro _ _ _ _ ⟨_, htail⟩
    refine ⟨by omega, fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.map_cons, List.getD_cons_zero]
      exact (hvmw.symm.trans (heq rfl).symm)
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      have ht := htail j' hj'
      rw [show start + (j' + 1) = start + 1 + j' by omega]
      simpa [List.map_cons, List.getD_cons_succ] using ht

theorem receiveCredentialM_bwp {base : Wire} {shape : DW} {pubWords : List Wire} {binding : DW}
    (hb : base.id < n) (hs : shape.Lt n) (hp : ∀ w ∈ pubWords, w.id < n) (hbi : binding.Lt n) :
    SemBWP mem sponge C V g true n es (receiveCredentialM base shape pubWords binding)
      (fun _ m _ => n ≤ m ∧
        CredentialChildVerified C mem (V base.id) (shape.v V)
          (pubWords.map (fun w => V w.id)) (packContext (binding.v V))) := by
  unfold receiveCredentialM
  refine SemBWP.step (childM_bwp hb) ?_
  intro o _ _ _ ⟨_, ho, ev, lt, call, hst⟩
  have stream : heapStream mem (V o.id) = Closing.outOf mem (V base.id) := by rw [hst]; rfl
  bfrag fourM_bwp (by omega) 0 0 with name eName
  refine SemBWP.step (sameD_bwp (hs.mono (by omega)) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hName⟩
  refine (checkWordsM_bwp (by omega) nameWords pubWords (fun w hw => Nat.lt_of_lt_of_le (hp w hw) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hPub⟩
  refine (packContextM_bwp (hbi.mono (by omega))).step ?_
  intro ctx _ _ _ ⟨_, hctxLt, hctxVal⟩
  refine (checkWordsM_bwp (by omega) (nameWords + pubWords.length) ctx hctxLt).weaken ?_
  intro _ _ _ _ ⟨_, hCtx⟩
  rw [stream] at eName hPub hCtx
  refine ⟨by omega, ⟨ev, lt, call, ((hName rfl).trans eName).symm⟩, ?_, ?_⟩
  · intro j hj
    rw [List.length_map] at hj
    exact hPub j hj
  · intro j hj
    rw [← hctxVal] at hj ⊢
    rw [List.length_map] at hj ⊢
    exact hCtx j hj

theorem emptyLimbM_bwp (hs : IsComp H Q sponge) (ls : List DW)
    {cur : DW} {cursor : Wire} (hc : cur.Lt n) (hi : cursor.id < n)
    (hl : ∀ s ∈ ls, s.Lt n) (bound : (V cursor.id).toNat < 2 ^ ls.length) :
    SemBWP mem sponge C V g true n es (emptyLimbM cur cursor ls) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ ExtendsPath H Q (ls.map (DW.v V)) (V cursor.id).toNat (cur.v V) (o.v V)) := by
  induction ls generalizing cur cursor n es with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at bound
    have hz : (V cursor.id).toNat = 0 := by omega
    unfold emptyLimbM
    refine .pure fun _ _ _ => ⟨Nat.le_refl n, hc, fun tail hi r p => by simpa [hz] using p⟩
  | cons s rest ih =>
    obtain ⟨hss, hrest⟩ := List.forall_mem_cons.mp hl
    unfold emptyLimbM
    bstep side hside
    refine (muxD_bwp (by omega) (hss.mono (by omega)) (hc.mono (by omega))).step ?_
    intro l _ _ _ ⟨_, bl, el⟩
    refine (muxD_bwp (by omega) (hc.mono (by omega)) (hss.mono (by omega))).step ?_
    intro r _ _ _ ⟨_, br, er⟩
    refine (hashD_bwp hs (bl.mono (by omega)) br).step ?_
    intro nxt _ _ _ ⟨_, bn, hnxt⟩
    bstep j hj
    have ⟨en, hq⟩ := hnxt rfl
    have hdiv : (V j.id).toNat = (V cursor.id).toNat / 2 := by rw [hj]; exact half_word _
    refine (ih (cur := nxt) (cursor := j) (bn.mono (by omega)) (by omega) (fun u hu => (hrest u hu).mono (by omega)) ?_).weaken ?_
    · rw [hdiv]; rw [List.length_cons, Nat.pow_succ] at bound; omega
    intro o _ _ _ ⟨_, bo, hpath⟩
    rw [hdiv, en] at hpath
    rw [hside, maskOf_getLsbD_zero, odd_bit_word] at el er
    exact ⟨by omega, bo, extend_cons_empty el er hq hpath⟩

theorem emptyPath256M_bwp (hs : IsComp H Q sponge) {index root z : DW} {sibling : Nat → DW}
    (hi : index.Lt n) (hr : root.Lt n) (hz : z.Lt n) (hzero : z.v V = Dg.zero)
    (hl : ∀ i < 256, (sibling i).Lt n) :
    SemBWP mem sponge C V g true n es (emptyPath256M index root z sibling) (fun _ m _ =>
      n ≤ m ∧ ∃ l : List Dg, l.length = 256 ∧ Path H Q l (index.v V).nat Dg.zero (root.v V)) := by
  have inR : ∀ (off m : Nat), off ≤ 192 → n ≤ m → ∀ u ∈ siblings sibling off, u.Lt m := by
    intro off m hoff hle u hu
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hu
    exact (hl _ (by have := List.mem_range.mp hi'; omega)).mono hle
  unfold emptyPath256M
  refine (emptyLimbM_bwp hs _ hz hi.a (inR 0 n (by decide) (Nat.le_refl n))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro a _ _ _ ⟨_, ha, pa⟩
  refine (emptyLimbM_bwp hs _ ha (Nat.lt_of_lt_of_le hi.b (by omega)) (inR 64 _ (by decide) (by omega))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro b _ _ _ ⟨_, hb, pb⟩
  refine (emptyLimbM_bwp hs _ hb (Nat.lt_of_lt_of_le hi.c (by omega)) (inR 128 _ (by decide) (by omega))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro c _ _ _ ⟨_, hc, pc⟩
  refine (emptyLimbM_bwp hs _ hc (Nat.lt_of_lt_of_le hi.d (by omega)) (inR 192 _ (by decide) (by omega))
    (by simp only [siblings, List.length_map, List.length_range]; exact BitVec.isLt _)).step ?_
  intro d _ _ _ ⟨_, hd, pd⟩
  refine (sameD_bwp hd (hr.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  have heq := hsame rfl
  rw [hzero] at pa
  rw [heq] at pd
  refine ⟨by omega, _, ?_, four_limbs_empty (by simp [siblings]) (by simp [siblings])
    (by simp [siblings]) (by simp [siblings]) pa pb pc pd⟩
  simp [siblings]

theorem checkShownAttrM_bwp {mustShow shown disclosed : Wire} (i : Nat) (hi : i < 64)
    (hm : mustShow.id < n) (hs : shown.id < n) (hd : disclosed.id < n) :
    SemBWP mem sponge C V g true n es (checkShownAttrM mustShow i shown disclosed) (fun _ m _ =>
      n ≤ m ∧ ((V mustShow.id).getLsbD i = true → V disclosed.id = V shown.id)) := by
  unfold checkShownAttrM
  bstep sh hsh
  bstep bit hbit
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro exp _ _ _ ⟨_, _, _, hexp⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, heq⟩
  refine ⟨by omega, fun hlsb => ?_⟩
  have h0 : (V bit.id).getLsbD 0 = true := by
    rw [hbit, maskOf_getLsbD_zero, hsh, BitVec.getLsbD_ushiftRight]
    have hnat : (UInt8.ofNat i).toNat = i := by
      simp [Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide : 64 < 256))]
    simpa [hnat] using hlsb
  have hres := heq rfl
  rw [hexp, h0] at hres
  simpa using hres

private theorem constD4_bwp (f : Nat → Word) :
    SemBWP mem sponge C V g true n es
      (do return (⟨← constW (f 0), ← constW (f 8), ← constW (f 16), ← constW (f 24)⟩ : DW))
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = ⟨f 0, f 8, f 16, f 24⟩) := by
  bstep a ha
  bstep b hb
  bstep c hc
  bstep d hd
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
  simp [DW.v, ha, hb, hc, hd]

theorem constantKey_bwp (c : Dsig.Compiler.SlabCircuit.SlabCircuit) :
    SemBWP mem sponge C V g true n es (Mosaic.constantKey c) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = circuitVk c) :=
  constD4_bwp (fun i => PanZk.Zkvm.MosaicVkRegistry.packWord64LE
    (((Dsig.Compiler.MosaicVk.circuitMosaicVk ⟨c, []⟩).drop i).take 8))

private theorem arrayGetD_lt {l : List Wire} {z : Wire} {k : Nat}
    (hl : ∀ u ∈ l, u.id < k) (hz : z.id < k) (i : Nat) :
    (l.toArray[i]?.getD z).id < k := by
  have hq : l.toArray[i]? = l[i]? := by simp
  rw [hq]
  cases h : l[i]? with
  | none => exact hz
  | some u => exact hl u (List.mem_of_getElem? h)

private theorem dw_fn_lt {f : Nat → Wire} {k : Nat} (hf : ∀ i, (f i).id < k) (i : Nat) :
    (⟨f i, f (i + 1), f (i + 2), f (i + 3)⟩ : DW).Lt k :=
  ⟨hf i, hf (i + 1), hf (i + 2), hf (i + 3)⟩

private theorem dwAt_lt {k m : Nat} (hk : k + 3 < m) : (dwAt k).Lt m :=
  ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩

private theorem or_mask_true {a b : Bool} (h : (maskOf a ||| maskOf b).getLsbD 0 = true) :
    a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all [maskOf]

private theorem not_mask_true {a : Bool} (h : (~~~maskOf a).getLsbD 0 = true) : a = false := by
  cases a <;> simp_all [maskOf]

set_option maxHeartbeats 4000000 in
theorem gateEntryM_bwp (hs : IsComp H Q sponge) (hn : 10 ≤ n) :
    SemBWP mem sponge C V g true n es gateEntryM (fun ret m _ =>
      n ≤ m ∧ ret.id < m ∧ GateChildRun H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V ret.id)) := by
  unfold gateEntryM
  bstep zero hzero
  have hzLt : ∀ {k}, zero.id < k → (⟨zero, zero, zero, zero⟩ : DW).Lt k := fun h => ⟨h, h, h, h⟩
  have hzVal : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext hzero hzero hzero hzero
  refine (cellsM_bwp 34 (by omega)).step ?_
  intro headerCells nH _ _ ⟨_, _, hHLt⟩
  let x : Nat → Wire := fun i => headerCells.toArray[i]?.getD zero
  let block : Nat → DW := fun i => ⟨x (4 * i), x (4 * i + 1), x (4 * i + 2), x (4 * i + 3)⟩
  have hxLt : ∀ i, (x i).id < nH := arrayGetD_lt hHLt (by omega)
  have hblkLt : ∀ {m}, nH ≤ m → ∀ i, (block i).Lt m := fun hm i => (dw_fn_lt hxLt (4 * i)).mono hm
  -- 1. Config & authority -> credHidingShape.
  refine (chainM_bwp hs [block 3, block 4, block 5, block 6] (hzLt (by omega))
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hblkLt (Nat.le_refl _) 3
      · exact hblkLt (Nat.le_refl _) 4
      · exact hblkLt (Nat.le_refl _) 5
      · exact hblkLt (Nat.le_refl _) 6)).step ?_
  intro config _ _ _ ⟨_, hCfgLt, hCfgEq⟩
  refine (sameD_bwp hCfgLt (dwAt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_, hCfgPin⟩
  refine (chainM_bwp hs [block 13, block 14] (hzLt (by omega))
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hblkLt (by omega) 13
      · exact hblkLt (by omega) 14)).step ?_
  intro authW _ _ _ ⟨_, hAuthLt, hAuthEq⟩
  refine (sameD_bwp hAuthLt (hblkLt (by omega) 3)).step ?_
  intro _ _ _ _ ⟨_, hAuthPin⟩
  refine (eqD_bwp (hblkLt (by omega) 14) (hzLt (by omega))).step ?_
  intro csZero _ _ _ ⟨_, hcsZero, hvcsZero⟩
  refine (SemBWP.of_semWP (wp_notW hcsZero)).step ?_
  intro csNz _ _ _ ⟨_, hcsNz, _, hvcsNz⟩
  refine (SemBWP.of_semWP (wp_requireW hcsNz)).step ?_
  intro _ _ _ _ ⟨_, _, hcsReq⟩
  have hCredNe : (block 14).v V ≠ Dg.zero := by
    intro h
    have h1 := hcsReq rfl
    rw [hvcsNz, BitVec.getLsbD_not, hvcsZero, hzVal, h] at h1
    simp at h1
  -- 2. Pre-frame, bound, code ∈ {2, 3}, doors.
  refine (commitM_bwp hs (hblkLt (by omega) 7) (hblkLt (by omega) 8)
    (hblkLt (by omega) 9) (hCfgLt.mono (by omega))).step ?_
  intro pre _ _ _ ⟨_, hPreLt, hPreEq, _⟩
  let tagDW : DW := ⟨x 8, x 9, x 11, zero⟩
  have hTagDWLt : ∀ {m}, nH ≤ m → tagDW.Lt m := fun hm =>
    ⟨Nat.lt_of_lt_of_le (hxLt 8) hm, Nat.lt_of_lt_of_le (hxLt 9) hm,
     Nat.lt_of_lt_of_le (hxLt 11) hm, by dsimp [tagDW]; omega⟩
  refine (chainM_bwp hs [block 12, block 0, block 1, tagDW] hPreLt
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hblkLt (by omega) 12
      · exact hblkLt (by omega) 0
      · exact hblkLt (by omega) 1
      · exact hTagDWLt (by omega))).step ?_
  intro bound _ _ _ ⟨_, hBoundLt, hBoundEq⟩
  refine (sameD_bwp hBoundLt (dwAt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_, hBoundPin⟩
  bstep c2 hc2
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (hxLt 11) (by omega)) (by omega))).step ?_
  intro isScoped _ _ _ ⟨_, hScLt, _, hvSc⟩
  bstep c3 hc3
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (hxLt 11) (by omega)) (by omega))).step ?_
  intro isTrade _ _ _ ⟨_, hTrLt, _, hvTr⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro modeOk _ _ _ ⟨_, hModeLt, _, hvMode⟩
  refine (SemBWP.of_semWP (wp_requireW hModeLt)).step ?_
  intro _ _ _ _ ⟨_, _, hModeReq⟩
  have hCode : V (x 11).id = 2#64 ∨ V (x 11).id = 3#64 := by
    have h1 := hModeReq rfl
    rw [hvMode, hvSc, hvTr, hc2, hc3] at h1
    rcases or_mask_true h1 with h | h
    · exact Or.inl (of_decide_eq_true h)
    · exact Or.inr (of_decide_eq_true h)
  refine (hashD_bwp hs (hblkLt (by omega) 11) (hblkLt (by omega) 15)).step ?_
  intro histTags _ _ _ ⟨_, hHTLt, hHTEq⟩
  refine (hashD_bwp hs (hblkLt (by omega) 10) hHTLt).step ?_
  intro doorsW _ _ _ ⟨_, hDoorsLt, hDoorsEq⟩
  refine (sameD_bwp (hblkLt (by omega) 9) hDoorsLt).step ?_
  intro _ _ _ _ ⟨_, hDoorsPin⟩
  -- 3. Standing opening.
  bstep sCells hsCells
  refine (cellsM_bwp 20 (by omega)).step ?_
  intro sList nS _ _ ⟨_, _, hSLt⟩
  let sw : Nat → Wire := fun i => sList.toArray[i]?.getD zero
  let sBlock : Nat → DW := fun i => ⟨sw (4 * i), sw (4 * i + 1), sw (4 * i + 2), sw (4 * i + 3)⟩
  have hswLt : ∀ i, (sw i).id < nS := arrayGetD_lt hSLt (by omega)
  have hsBlkLt : ∀ {m}, nS ≤ m → ∀ i, (sBlock i).Lt m := fun hm i => (dw_fn_lt hswLt (4 * i)).mono hm
  refine (chainM_bwp hs ((List.range 10).map sBlock) (hzLt (by omega))
    (fun y hy => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact hsBlkLt (Nat.le_refl _) i)).step ?_
  intro stChain _ _ _ ⟨_, hStCLt, hStCEq⟩
  refine (sameD_bwp (hblkLt (by omega) 10) hStCLt).step ?_
  intro _ _ _ _ ⟨_, hStPin⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hswLt 39) (by omega)) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hPolD⟩
  refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le (hswLt 38) (by omega)))).step ?_
  intro polCSh _ _ _ ⟨_, _, _, hPolCSh⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hPolC⟩
  -- 4. Pub_io + subject + revocation siblings.
  bstep pCells hpCells
  refine (cellsM_bwp (26 + 512) (by omega)).step ?_
  intro pList nP _ _ ⟨_, _, hPLt⟩
  let w : Nat → Wire := fun i => pList.toArray[i]?.getD zero
  let dg : Nat → DW := fun i => ⟨w i, w (i + 1), w (i + 2), w (i + 3)⟩
  have hwLt : ∀ i, (w i).id < nP := arrayGetD_lt hPLt (by omega)
  have hdgLt : ∀ {m}, nP ≤ m → ∀ i, (dg i).Lt m := fun hm i => (dw_fn_lt hwLt i).mono hm
  refine (SemBWP.of_semWP (wp_requireEqW (hwLt 47) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hw47⟩
  -- 5. Admits checks.
  refine (sameD_bwp (hdgLt (by omega) 0) (hsBlkLt (by omega) 2)).step ?_
  intro _ _ _ _ ⟨_, hCredR⟩
  refine (sameD_bwp (hdgLt (by omega) 4) (hsBlkLt (by omega) 0)).step ?_
  intro _ _ _ _ ⟨_, hIssPk⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hwLt 8) (by omega)) (Nat.lt_of_lt_of_le (hswLt 20) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hSchema⟩
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hwLt 9) (by omega)) (Nat.lt_of_lt_of_le (hswLt 21) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hEpoch⟩
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (hwLt 10) (by omega)) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)))).step ?_
  intro maskAnd _ _ _ ⟨_, _, _, hvMaskAnd⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hMaskReq⟩
  refine (checkShownAttrM_bwp 0 (by decide) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)) (Nat.lt_of_lt_of_le (hswLt 24) (by omega)) (Nat.lt_of_lt_of_le (hwLt 11) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hSh0⟩
  refine (checkShownAttrM_bwp 1 (by decide) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)) (Nat.lt_of_lt_of_le (hswLt 25) (by omega)) (Nat.lt_of_lt_of_le (hwLt 12) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hSh1⟩
  refine (checkShownAttrM_bwp 2 (by decide) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)) (Nat.lt_of_lt_of_le (hswLt 26) (by omega)) (Nat.lt_of_lt_of_le (hwLt 13) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hSh2⟩
  refine (checkShownAttrM_bwp 3 (by decide) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)) (Nat.lt_of_lt_of_le (hswLt 27) (by omega)) (Nat.lt_of_lt_of_le (hwLt 14) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hSh3⟩
  refine (checkShownAttrM_bwp 4 (by decide) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)) (Nat.lt_of_lt_of_le (hswLt 28) (by omega)) (Nat.lt_of_lt_of_le (hwLt 15) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hSh4⟩
  refine (checkShownAttrM_bwp 5 (by decide) (Nat.lt_of_lt_of_le (hswLt 22) (by omega)) (Nat.lt_of_lt_of_le (hswLt 29) (by omega)) (Nat.lt_of_lt_of_le (hwLt 16) (by omega))).step ?_
  intro _ _ _ _ ⟨_, hSh5⟩
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hswLt 30) (by omega)) (Nat.lt_of_lt_of_le (hwLt 17) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hRngLo⟩
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hwLt 18) (by omega)) (Nat.lt_of_lt_of_le (hswLt 31) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hRngHi⟩
  refine (sameD_bwp (hdgLt (by omega) 27) (hsBlkLt (by omega) 1)).step ?_
  intro _ _ _ _ ⟨_, hCapR⟩
  refine (sameD_bwp (hdgLt (by omega) 31) (hsBlkLt (by omega) 3)).step ?_
  intro _ _ _ _ ⟨_, hRegR⟩
  refine (SemBWP.of_semWP (wp_requireLeW (Nat.lt_of_lt_of_le (hxLt 9) (by omega)) (Nat.lt_of_lt_of_le (hwLt 41) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hExp⟩
  -- Scope, tag, port mode guards.
  refine (eqD_bwp (hdgLt (by omega) 19) (hzLt (by omega))).step ?_
  intro scZ _ _ _ ⟨_, hscZ, hvscZ⟩
  refine (SemBWP.of_semWP (wp_notW hscZ)).step ?_
  intro scopeNz _ _ _ ⟨_, hscNz, _, hvscNz⟩
  refine (eqD_bwp (hdgLt (by omega) 23) (hzLt (by omega))).step ?_
  intro tgZ _ _ _ ⟨_, htgZ, hvtgZ⟩
  refine (SemBWP.of_semWP (wp_notW htgZ)).step ?_
  intro tagNz _ _ _ ⟨_, htgNz, _, hvtgNz⟩
  refine (eqD_bwp (hdgLt (by omega) 43) (hzLt (by omega))).step ?_
  intro ptZ _ _ _ ⟨_, hptZ, hvptZ⟩
  refine (SemBWP.of_semWP (wp_notW hptZ)).step ?_
  intro portNz _ _ _ ⟨_, hptNz, _, hvptNz⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro g1 _ _ _ ⟨_, hg1, _, hvg1⟩
  refine (SemBWP.of_semWP (wp_requireW hg1)).step ?_
  intro _ _ _ _ ⟨_, _, hr1⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro g2 _ _ _ ⟨_, hg2, _, hvg2⟩
  refine (SemBWP.of_semWP (wp_requireW hg2)).step ?_
  intro _ _ _ _ ⟨_, _, hr2⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro scZ2 _ _ _ ⟨_, hscZ2, _, hvscZ2⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro g3 _ _ _ ⟨_, hg3, _, hvg3⟩
  refine (SemBWP.of_semWP (wp_requireW hg3)).step ?_
  intro _ _ _ _ ⟨_, _, hr3⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro tgZ2 _ _ _ ⟨_, htgZ2, _, hvtgZ2⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro g4 _ _ _ ⟨_, hg4, _, hvg4⟩
  refine (SemBWP.of_semWP (wp_requireW hg4)).step ?_
  intro _ _ _ _ ⟨_, _, hr4⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro g5 _ _ _ ⟨_, hg5, _, hvg5⟩
  refine (SemBWP.of_semWP (wp_requireW hg5)).step ?_
  intro _ _ _ _ ⟨_, _, hr5⟩
  refine (SemBWP.of_semWP (wp_isZeroW (Nat.lt_of_lt_of_le (hswLt 23) (by omega)))).step ?_
  intro pfZ _ _ _ ⟨_, hpfZ, _, hvpfZ⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro g6 _ _ _ ⟨_, hg6, _, hvg6⟩
  refine (SemBWP.of_semWP (wp_requireW hg6)).step ?_
  intro _ _ _ _ ⟨_, _, hr6⟩
  -- 6. Revocation 256-bit empty-leaf opening.
  refine (emptyPath256M_bwp hs (hdgLt (by omega) 23) (hsBlkLt (by omega) 4) (hzLt (by omega)) hzVal
    (fun i _ => hdgLt (by omega) (52 + 4 * i))).step ?_
  intro _ _ _ _ ⟨_, hRevPath⟩
  -- 7. Hiding credential child verifier.
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (Nat.lt_of_lt_of_le (hxLt 10) (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, hBasePos⟩
  refine (chainM_bwp hs [sBlock 8, sBlock 9, dg 19, dg 48] (hzLt (by omega))
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hsBlkLt (by omega) 8
      · exact hsBlkLt (by omega) 9
      · exact hdgLt (by omega) 19
      · exact hdgLt (by omega) 48)).step ?_
  intro bindingW _ _ _ ⟨_, hBindLt, hBindEq⟩
  refine (receiveCredentialM_bwp (Nat.lt_of_lt_of_le (hxLt 10) (by omega)) (hblkLt (by omega) 14)
    (fun u hu => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact Nat.lt_of_lt_of_le (hwLt i) (by omega))
    hBindLt).step ?_
  intro _ _ _ _ ⟨_, hChildOk⟩
  -- 8. Fact + settled_root.
  refine (constantKey_bwp (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2)).step ?_
  intro vkW _ _ _ ⟨_, hVkLt, hVkVal⟩
  refine (chainM_bwp hs (vkW :: block 10 :: (List.range 13).map (fun j => dg (4 * j))) (hzLt (by omega))
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hVkLt.mono (by omega)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hblkLt (by omega) 10
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          exact hdgLt (by omega) (4 * j))).step ?_
  intro factW _ _ _ ⟨_, hFactLt, hFactEq⟩
  refine (hashD_bwp hs (hblkLt (by omega) 16) hFactLt).step ?_
  intro settledW _ _ _ ⟨_, hSettledLt, hSettledEq⟩
  refine (allocD_bwp hSettledLt).step ?_
  intro rootPtr _ _ _ ⟨_, hRootLt, hRootMem⟩
  refine (bwp_consAllocW (by simpa [W.fromHashPtr] using hRootLt) (by omega)).step ?_
  intro retCell _ _ _ ⟨_, hRetLt, hRetMem, _⟩
  refine .pure fun _ _ _ => ⟨by omega, by simpa [W.fromConsPtr] using hRetLt, ?_⟩
  -- Assemble `GateChildRun`.
  have hCfgVal : (dwAt 6).v V = chain H [chain H [(block 13).v V, (block 14).v V], (block 4).v V, (block 5).v V, (block 6).v V] := by
    have h1 := (hCfgEq rfl).1
    have h2 := (hAuthEq rfl).1
    rw [hzVal] at h1 h2
    have h3 : (block 3).v V = chain H [(block 13).v V, (block 14).v V] := (hAuthPin rfl).symm.trans h2
    have h4 : (dwAt 6).v V = config.v V := (hCfgPin rfl).symm
    simpa [chain, h3] using h4.trans h1
  have hCfgChain : ChainIn H Q Dg.zero [chain H [(block 13).v V, (block 14).v V], (block 4).v V, (block 5).v V, (block 6).v V] := by
    have h1 := (hCfgEq rfl).2
    have h2 := (hAuthEq rfl).1
    rw [hzVal] at h1 h2
    have h3 : (block 3).v V = chain H [(block 13).v V, (block 14).v V] := (hAuthPin rfl).symm.trans h2
    simpa [h3] using h1
  have hAuthChain : ChainIn H Q Dg.zero [(block 13).v V, (block 14).v V] := by
    have h2 := (hAuthEq rfl).2
    rw [hzVal] at h2
    simpa using h2
  have hBoundVal : (dwAt 2).v V = chainFrom H (Frame.commit ⟨(block 7).v V, (block 8).v V, (block 9).v V, (dwAt 6).v V⟩ H)
      [(block 12).v V, (block 0).v V, (block 1).v V, ⟨V (x 8).id, V (x 9).id, V (x 11).id, 0#64⟩] := by
    have hb1 := (hBoundEq rfl).1
    have hbp := (hBoundPin rfl).symm
    have hcp := hCfgPin rfl
    rw [hPreEq, hcp] at hb1
    simpa [tagDW, DW.v, hzero] using hbp.trans hb1
  have hBoundChain : ChainIn H Q (Frame.commit ⟨(block 7).v V, (block 8).v V, (block 9).v V, (dwAt 6).v V⟩ H)
      [(block 12).v V, (block 0).v V, (block 1).v V, ⟨V (x 8).id, V (x 9).id, V (x 11).id, 0#64⟩] := by
    have hb2 := (hBoundEq rfl).2
    have hcp := hCfgPin rfl
    rw [hPreEq, hcp] at hb2
    simpa [tagDW, DW.v, hzero] using hb2
  have hDoorsVal : (block 9).v V = H ((block 10).v V) (H ((block 11).v V) ((block 15).v V)) := by
    have hd1 := (hDoorsEq rfl).1
    have hht := (hHTEq rfl).1
    exact (hDoorsPin rfl).trans (hd1.trans (by rw [hht]))
  have hDoorsQ : Q ((block 10).v V) (H ((block 11).v V) ((block 15).v V)) := by
    have hd2 := (hDoorsEq rfl).2
    have hht := (hHTEq rfl).1
    rwa [hht] at hd2
  have hHTQ : Q ((block 11).v V) ((block 15).v V) := (hHTEq rfl).2
  let stVal : OpenedStanding :=
    { issuerPk := (sBlock 0).v V, capRoot := (sBlock 1).v V, credRoot := (sBlock 2).v V,
      regRoot := (sBlock 3).v V, revokedRoot := (sBlock 4).v V,
      schemaId := V (sw 20).id, issuerEpoch := V (sw 21).id,
      mustShow := V (sw 22).id, portFlag := V (sw 23).id,
      shown0 := V (sw 24).id, shown1 := V (sw 25).id, shown2 := V (sw 26).id,
      shown3 := V (sw 27).id, shown4 := V (sw 28).id, shown5 := V (sw 29).id,
      rangeLo := V (sw 30).id, rangeHi := V (sw 31).id,
      policyLo := (sBlock 8).v V, policyHi := (sBlock 9).v V }
  have hStVal : (block 10).v V = chain H stVal.blocks := by
    have h1 := (hStCEq rfl).1
    rw [hzVal] at h1
    have h2 := (hStPin rfl).trans h1
    simpa [chain, OpenedStanding.blocks, stVal, sBlock, DW.v, List.range, List.range.loop] using h2
  have hStChain : ChainIn H Q Dg.zero stVal.blocks := by
    have h2 := (hStCEq rfl).2
    rw [hzVal] at h2
    simpa [OpenedStanding.blocks, stVal, sBlock, DW.v, List.range, List.range.loop] using h2
  have hShownAll : ∀ i, i < 6 → stVal.mustShow.getLsbD i = true → V (w (11 + i)).id = stVal.shownAt i := by
    intro i hi hbit
    match i with
    | 0 => exact hSh0 hbit
    | 1 => exact hSh1 hbit
    | 2 => exact hSh2 hbit
    | 3 => exact hSh3 hbit
    | 4 => exact hSh4 hbit
    | 5 => exact hSh5 hbit
  have hScImpl : V (x 11).id = 2#64 → (dg 19).v V ≠ Dg.zero ∧ (dg 23).v V ≠ Dg.zero := by
    intro h2
    have hnt : decide (V (x 11).id = 3#64) = false := by rw [h2]; decide
    constructor
    · intro hEq
      have h1 := hr1 rfl
      rw [hvg1, BitVec.getLsbD_or, hvTr, maskOf_getLsbD_zero, hc3, hnt, hvscNz, BitVec.getLsbD_not, hvscZ, hzVal, hEq] at h1
      simp at h1
    · intro hEq
      have h1 := hr2 rfl
      rw [hvg2, BitVec.getLsbD_or, hvTr, maskOf_getLsbD_zero, hc3, hnt, hvtgNz, BitVec.getLsbD_not, hvtgZ, hzVal, hEq] at h1
      simp at h1
  have hTrImpl : V (x 11).id = 3#64 → (dg 19).v V = Dg.zero ∧ (dg 23).v V = Dg.zero ∧ (dg 43).v V ≠ Dg.zero := by
    intro h3
    have hns : decide (V (x 11).id = 2#64) = false := by rw [h3]; decide
    refine ⟨?_, ?_, ?_⟩
    · exact Classical.byContradiction fun hNe => by
        have h1 := hr3 rfl
        rw [hvg3, BitVec.getLsbD_or, hvSc, maskOf_getLsbD_zero, hc2, hns, hvscZ2, BitVec.getLsbD_not, hvscNz, BitVec.getLsbD_not, hvscZ, hzVal] at h1
        simp [hNe] at h1
    · exact Classical.byContradiction fun hNe => by
        have h1 := hr4 rfl
        rw [hvg4, BitVec.getLsbD_or, hvSc, maskOf_getLsbD_zero, hc2, hns, hvtgZ2, BitVec.getLsbD_not, hvtgNz, BitVec.getLsbD_not, hvtgZ, hzVal] at h1
        simp [hNe] at h1
    · intro hEq
      have h1 := hr5 rfl
      rw [hvg5, BitVec.getLsbD_or, hvSc, maskOf_getLsbD_zero, hc2, hns, hvptNz, BitVec.getLsbD_not, hvptZ, hzVal, hEq] at h1
      simp at h1
  have hPfImpl : stVal.portFlag ≠ 0#64 → (dg 43).v V ≠ Dg.zero := by
    intro hne hEq
    have h1 := hr6 rfl
    have hnz : decide (V (sw 23).id = 0#64) = false := decide_eq_false hne
    rw [hvg6, BitVec.getLsbD_or, hvpfZ, maskOf_getLsbD_zero, hnz, hvptNz, BitVec.getLsbD_not, hvptZ, hzVal, hEq] at h1
    simp at h1
  have hBindVal : bindingW.v V = chain H [stVal.policyLo, stVal.policyHi, (dg 19).v V, (dg 48).v V] := by
    have hb1 := (hBindEq rfl).1
    rw [hzVal] at hb1
    simpa [chain, stVal] using hb1
  have hFactVal : factW.v V = chain H (circuitVk (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) ::
      (block 10).v V :: (List.range 13).map (fun j => (dg (4 * j)).v V)) := by
    have hf1 := (hFactEq rfl).1
    simp only [List.map_cons, List.map_map, Function.comp_def, hzVal, hVkVal, chain] at hf1 ⊢
    exact hf1
  have hRetVal : recAt mem (mem (V retCell.id)).1 = H ((block 16).v V) (factW.v V) := by
    have hcons : mem (V retCell.id) = (V rootPtr.fromHashPtr.id, V zero.id) := hRetMem rfl
    have hrec : recAt mem (V rootPtr.id) = settledW.v V := hRootMem rfl
    rw [hcons]
    simpa [W.fromHashPtr, hrec] using (hSettledEq rfl).1
  have h16 : (16 : UInt8).toNat = 16 := rfl
  refine ⟨(block 13).v V, (block 14).v V, (block 4).v V, (block 5).v V, (block 6).v V,
    ⟨(block 7).v V, (block 8).v V, (block 9).v V, (dwAt 6).v V⟩,
    (block 10).v V, (block 11).v V, (block 15).v V, (block 16).v V,
    (block 0).v V, (block 1).v V, (block 12).v V,
    V (x 8).id, V (x 9).id, V (x 11).id, V (x 10).id,
    stVal, (fun i => V (w i).id),
    hCfgVal, hCfgChain, hAuthChain, hCredNe, rfl, hBoundVal, hBoundChain, hCode, hDoorsVal, hDoorsQ, hHTQ, hStVal, hStChain,
    (hPolD rfl).trans hzero, by simpa [stVal, sBlock, DW.v, hPolCSh, h16, hzero] using hPolC rfl,
    (hw47 rfl).trans hzero, hCredR rfl, hIssPk rfl, hSchema rfl, hEpoch rfl,
    by simpa [hvMaskAnd] using hMaskReq rfl, hShownAll, hRngLo rfl, hRngHi rfl,
    hCapR rfl, hRegR rfl, hExp rfl, hScImpl, hTrImpl, hPfImpl, hRevPath,
    by simpa [hzero] using hBasePos rfl, ?_, ?_⟩
  · rw [hBindVal] at hChildOk
    simpa [w, List.map_map, Function.comp_def, dg, DW.v] using hChildOk
  · rw [hFactVal] at hRetVal
    simpa [W.fromConsPtr, dg, DW.v] using hRetVal

theorem credentialGateChild_ids :
    credentialGateChildBook.srcs.map (·.regionId) = List.range 10 := by
  change (machineBook.srcs ++ [SemM.regionC 9 _ 1 8 _]).map (·.regionId) = List.range 10
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, regionC_id]
  rfl

/-- `credentialGateChildBook` carries the full `TransparentMachine` verifier regions `0..8`. -/
theorem credentialGateChild_is_machine : IsMachine credentialGateChildBook := by
  have key := has_of credentialGateChildBook 10 (by decide) credentialGateChild_ids
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

private theorem credentialGateChild_entrySrc {src : SemSrc}
    (hsrc : src ∈ credentialGateChildBook.srcs)
    (hid : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 gateEntryId) :
    src = SemM.regionC gateEntryId "credential_gate_child" 1 8 gateEntryM := by
  have hids := credentialGateChild_ids
  have hsmall : ∀ s ∈ credentialGateChildBook.srcs, s.regionId < 2 ^ 64 := by
    intro s hm
    have := List.mem_map_of_mem (f := (·.regionId)) hm
    rw [hids, List.mem_range] at this
    exact Nat.lt_trans this (by decide)
  have hz : src.regionId = 9 := by
    have e := congrArg BitVec.toNat hid
    rw [gateEntryId] at e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hsmall src hsrc),
      Nat.mod_eq_of_lt (by decide)] at e
  have hget : credentialGateChildBook.srcs[9]? =
      some (SemM.regionC gateEntryId "credential_gate_child" 1 8 gateEntryM) := by
    simp [credentialGateChildBook, machineBook]
  exact has_of credentialGateChildBook 10 (by decide) hids 9 _ hget src hsrc (by rw [hz])

/-- **Whole-book soundness of `credentialGateChildBook`**: every accepted `BookSem`
run from `gateEntryId` with status `0` satisfies `GateChildRun`, binding the config,
standing, `Admits` policy checks, revocation non-membership, hiding child verifier,
and `settled_root = H post fact`. -/
theorem credentialGateChild_run (hs : IsComp H Q sponge)
    (mem : Heap) (r : SRec) (hder : BookSem credentialGateChildBook mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 gateEntryId) (hst : r.status = 0#64) :
    GateChildRun H Q (fun c => BookSem credentialGateChildBook mem sponge c) mem
      (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid0, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hsrcEq := credentialGateChild_entrySrc hsrc (hid0.trans hreg)
    rw [hsrcEq] at hclen hret hstatus hfilt hlogOk
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC gateEntryId "credential_gate_child" 1 8 gateEntryM)
        r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (fun c => BookSem credentialGateChildBook mem sponge c) qr := by
      intro qr hqr
      exact ⟨hlogOk qr hqr, fun c hc => hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
    have res := meets_of_bwp (sponge := sponge)
      (K := fun c => BookSem credentialGateChildBook mem sponge c) (mem := mem)
      (P := fun _ _ cs ret => GateChildRun H Q (fun c => BookSem credentialGateChildBook mem sponge c) mem
        (dgAt cs 0) (dgAt cs 4) ret)
      gateEntryId "credential_gate_child" 1 8 gateEntryM
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hcfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact (gateEntryM_bwp hs (by decide : 10 ≤ 11)).weaken fun _ _ _ _ ⟨_, _, hrun⟩ => by rwa [hpre, hcfg] at hrun)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    exact hret ▸ res

/-- **Real hiding ZKU1 proof extraction from the deployed config pin and request**:
given an accepted `BookSem credentialGateChildBook` run over `realSponge 12 dom` whose carry
`dgAt r.carry 4` is the pinned config `chain H [chain H [dirAuth, nameOf 12 D], editPin, gatePin, studioPin]`
for a descriptor `D` satisfying `describes D c = true` with `c.stated.length = 55`,
either `Book.Broken H Q` (a sponge collision), or a descriptor-name collision on `nameOf 12`,
or there exist a pre-state `Frame` `preF`, request fields `(inst, tx, key, nonce, slot, code)`,
doors `(standing, history, oldTags)` and `post`, heap address `base > 0`, opened standing `st`,
public words `w`, and `TransparentMachine.IsProof c S` tied to `dgAt r.carry 0`, `dgAt r.carry 4`,
and `recAt mem (mem r.ret).1`, whose 55 stated words equal
`(List.range 47).map w ++ packContext (chain H [st.policyLo, st.policyHi, scope, subject])`
and satisfy every `Admits` clause for `standing` at `slot`, mode constraints, and the
256-bit `revokedRoot` empty-leaf path. -/
theorem credentialGateChild_hiding_proof {dom : UInt8} (hs : IsComp H Q (realSponge 12 dom))
    (mem : Heap) (r : SRec) (hder : BookSem credentialGateChildBook mem (realSponge 12 dom) r)
    (hreg : r.region = BitVec.ofNat 64 gateEntryId) (hst : r.status = 0#64)
    (D : List Word) (c : Child) (desc : describes D c = true) (hStLen : c.stated.length = 55)
    (dirAuth editPin gatePin studioPin : Dg)
    (hPin : dgAt r.carry 4 = chain H [chain H [dirAuth, dgS (fun j => (nameOf 12 D).getD j 0#64) 0], editPin, gatePin, studioPin])
    (hAskAuth : ChainIn H Q Dg.zero [dirAuth, dgS (fun j => (nameOf 12 D).getD j 0#64) 0])
    (hAskCfg : ChainIn H Q Dg.zero [chain H [dirAuth, dgS (fun j => (nameOf 12 D).getD j 0#64) 0], editPin, gatePin, studioPin]) :
    Book.Broken H Q ∨
    (∃ base : Word, 0 < base.toNat ∧ readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
    ∃ (preF : Frame) (standing history oldTags post inst tx key : Dg) (nonce slot code base : Word)
      (st : OpenedStanding) (w : Nat → Word) (S : Streams),
      let pubWords := (List.range 47).map w
      let scope : Dg := ⟨w 19, w 20, w 21, w 22⟩
      let tag : Dg := ⟨w 23, w 24, w 25, w 26⟩
      let port : Dg := ⟨w 43, w 44, w 45, w 46⟩
      let subject : Dg := ⟨w 48, w 49, w 50, w 51⟩
      let ctxWords := packContext (chain H [st.policyLo, st.policyHi, scope, subject])
      let vk := circuitVk (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2)
      let fact := chain H (vk :: standing :: (List.range 13).map (fun j => ⟨w (4*j), w (4*j+1), w (4*j+2), w (4*j+3)⟩))
      preF.config = dgAt r.carry 4 ∧
      dgAt r.carry 0 = chainFrom H (preF.commit H) [inst, tx, key, ⟨nonce, slot, code, 0#64⟩] ∧
      ChainIn H Q (preF.commit H) [inst, tx, key, ⟨nonce, slot, code, 0#64⟩] ∧
      preF.doors = H standing (H history oldTags) ∧
      Q standing (H history oldTags) ∧
      Q history oldTags ∧
      standing = chain H st.blocks ∧
      ChainIn H Q Dg.zero st.blocks ∧
      recAt mem (mem r.ret).1 = H post fact ∧
      0 < base.toNat ∧
      (code = 2#64 ∨ code = 3#64) ∧
      IsProof c S ∧
      (∀ j x, c.stated[j]? = some x → Closing.outOf mem base (nameWords + j) = S 0 x) ∧
      (∀ j x, c.stated[j]? = some x → S 0 x = (pubWords ++ ctxWords).getD j 0#64) ∧
      st.policyHi.d = 0#64 ∧ st.policyHi.c >>> 16 = 0#64 ∧ w 47 = 0#64 ∧
      (⟨w 0, w 1, w 2, w 3⟩ : Dg) = st.credRoot ∧
      (⟨w 4, w 5, w 6, w 7⟩ : Dg) = st.issuerPk ∧
      w 8 = st.schemaId ∧ w 9 = st.issuerEpoch ∧
      (w 10 &&& st.mustShow) = st.mustShow ∧
      (∀ i, i < 6 → st.mustShow.getLsbD i = true → w (11 + i) = st.shownAt i) ∧
      st.rangeLo.toNat ≤ (w 17).toNat ∧ (w 18).toNat ≤ st.rangeHi.toNat ∧
      (⟨w 27, w 28, w 29, w 30⟩ : Dg) = st.capRoot ∧
      (⟨w 31, w 32, w 33, w 34⟩ : Dg) = st.regRoot ∧
      slot.toNat ≤ (w 41).toNat ∧
      (code = 2#64 → scope ≠ Dg.zero ∧ tag ≠ Dg.zero) ∧
      (code = 3#64 → scope = Dg.zero ∧ tag = Dg.zero ∧ port ≠ Dg.zero) ∧
      (st.portFlag ≠ 0#64 → port ≠ Dg.zero) ∧
      (∃ l : List Dg, l.length = 256 ∧ Path H Q l tag.nat Dg.zero st.revokedRoot) := by
  by_cases hBroken : Book.Broken H Q
  · exact Or.inl hBroken
  · obtain ⟨dirAuth', credShape', editPin', gatePin', studioPin', preF, standing, history, oldTags, post,
      tx, key, inst, nonce, slot, code, hidingBase, st, w,
      hCfgVal, hCfgChain, hAuthChain, _, hPreCfg, hBoundVal, hBoundChain, hCode, hDoorsVal, hDoorsQ, hHTQ, hStVal, hStChain,
      hPolD, hPolC, hw47,
      hCredR, hIssPk, hSchema, hEpoch, hMask, hShown, hRngLo, hRngHi, hCapR, hRegR, hExp,
      hScImpl, hTrImpl, hPfImpl, hRevPath, hPos, hVer, hRet⟩ :=
      credentialGateChild_run hs mem r hder hreg hst
    have hCfgList := chain_eq hBroken hCfgChain hAskCfg (hCfgVal.symm.trans hPin)
    have hAuthEq : chain H [dirAuth', credShape'] = chain H [dirAuth, dgS (fun j => (nameOf 12 D).getD j 0#64) 0] :=
      (List.cons.inj hCfgList).1
    have hAuthList := chain_eq hBroken hAuthChain hAskAuth hAuthEq
    have hShapeEq : credShape' = dgS (fun j => (nameOf 12 D).getD j 0#64) 0 :=
      (List.cons.inj (List.cons.inj hAuthList).2).1
    rcases called_proof credentialGateChild_is_machine hVer.1.even hVer.1.low hVer.1.call
        (hVer.1.name.trans hShapeEq) c desc with hcoll | ⟨S, hP, hSt⟩
    · exact Or.inr (Or.inl ⟨hidingBase, hPos, hcoll⟩)
    · refine Or.inr (Or.inr ⟨preF, standing, history, oldTags, post, inst, tx, key, nonce, slot, code, hidingBase, st, w, S,
        hPreCfg, hBoundVal, hBoundChain, hDoorsVal, hDoorsQ, hHTQ, hStVal, hStChain, hRet,
        hPos, hCode, hP, hSt, ?_,
        hPolD, hPolC, hw47, hCredR, hIssPk, hSchema, hEpoch, hMask, hShown, hRngLo, hRngHi,
        hCapR, hRegR, hExp, hScImpl, hTrImpl, hPfImpl, hRevPath⟩)
      intro j x hxj
      have hjLt : j < 55 := by
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hxj
        omega
      have hOut := hSt j x hxj
      let pubWords := (List.range 47).map w
      let ctxWords := packContext (chain H [st.policyLo, st.policyHi, ⟨w 19, w 20, w 21, w 22⟩, ⟨w 48, w 49, w 50, w 51⟩])
      have hPubLen : pubWords.length = 47 := by simp [pubWords]
      have hCtxLen : ctxWords.length = 8 := by simp [ctxWords, packContext]
      by_cases hj47 : j < 47
      · have h1 : Closing.outOf mem hidingBase (nameWords + j) = pubWords.getD j 0#64 :=
          hVer.2.1 j (by simpa [pubWords] using hj47)
        have h2 : (pubWords ++ ctxWords).getD j 0#64 = pubWords.getD j 0#64 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < pubWords.length)]
        exact hOut.symm.trans (h1.trans h2.symm)
      · have hj8 : j - 47 < 8 := by omega
        have h1 : Closing.outOf mem hidingBase (nameWords + 47 + (j - 47)) = ctxWords.getD (j - 47) 0#64 :=
          hVer.2.2 (j - 47) (by simpa [ctxWords, packContext] using hj8)
        have hIdx : nameWords + 47 + (j - 47) = nameWords + j := by omega
        rw [hIdx] at h1
        have h2 : (pubWords ++ ctxWords).getD j 0#64 = ctxWords.getD (j - 47) 0#64 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pubWords.length ≤ j), hPubLen]
        exact hOut.symm.trans (h1.trans h2.symm)

/-- **Tooth**: under the deployed config pin `chain H [chain H [dirAuth, credPin], editPin, gatePin, studioPin]`,
`credentialGateChildBook` cannot accept without either a sponge collision (`Book.Broken H Q`) or
a pre-state `Frame`/request/doors/standing binding to `dgAt r.carry 0` and `dgAt r.carry 4` together with
a verified hiding child call at `base > 0` for the exact pinned `credPin` whose 47 `pub_io` words
and 8 packed `CONTEXT_TAG || binding` words match the opened standing `st` and policy words `w`. -/
#tooth tooth_gate_child_requires_hiding_proof :
    ∀ {H : Comp} {Q : Asked} {sponge : SpongeRel}, IsComp H Q sponge →
      ∀ (mem : Heap) (r : SRec) (dirAuth credPin editPin gatePin studioPin : Dg),
      BookSem credentialGateChildBook mem sponge r →
      r.region = BitVec.ofNat 64 gateEntryId → r.status = 0#64 →
      dgAt r.carry 4 = chain H [chain H [dirAuth, credPin], editPin, gatePin, studioPin] →
      ChainIn H Q Dg.zero [dirAuth, credPin] →
      ChainIn H Q Dg.zero [chain H [dirAuth, credPin], editPin, gatePin, studioPin] →
      Book.Broken H Q ∨
      ∃ (preF : Frame) (standing history oldTags post inst tx key : Dg) (nonce slot code base : Word)
        (st : OpenedStanding) (w : Nat → Word),
        preF.config = dgAt r.carry 4 ∧
        dgAt r.carry 0 = chainFrom H (preF.commit H) [inst, tx, key, ⟨nonce, slot, code, 0#64⟩] ∧
        ChainIn H Q (preF.commit H) [inst, tx, key, ⟨nonce, slot, code, 0#64⟩] ∧
        preF.doors = H standing (H history oldTags) ∧
        standing = chain H st.blocks ∧
        credPin ≠ Dg.zero ∧ 0 < base.toNat ∧
        CredentialChildVerified (fun c => BookSem credentialGateChildBook mem sponge c) mem base credPin
          ((List.range 47).map w)
          (packContext (chain H [st.policyLo, st.policyHi, ⟨w 19, w 20, w 21, w 22⟩, ⟨w 48, w 49, w 50, w 51⟩])) ∧
        recAt mem (mem r.ret).1 = H post (chain H (
          circuitVk (PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2) ::
          standing :: (List.range 13).map (fun j => ⟨w (4*j), w (4*j+1), w (4*j+2), w (4*j+3)⟩))) := by
  intro H Q sponge hs mem r dirAuth credPin editPin gatePin studioPin hder hreg hst hPin hAskAuth hAskCfg
  by_cases hBroken : Book.Broken H Q
  · exact Or.inl hBroken
  · obtain ⟨dirAuth', credShape', _, _, _, preF, standing, history, oldTags, post,
      tx, key, inst, nonce, slot, code, hidingBase, st, w,
      hCfgVal, hCfgChain, hAuthChain, hNe, hPreCfg, hBoundVal, hBoundChain, _, hDoorsVal, _, _, hStVal, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPos, hVer, hRet⟩ :=
      credentialGateChild_run hs mem r hder hreg hst
    have hCfgList := chain_eq hBroken hCfgChain hAskCfg (hCfgVal.symm.trans hPin)
    have hAuthEq : chain H [dirAuth', credShape'] = chain H [dirAuth, credPin] := (List.cons.inj hCfgList).1
    have hAuthList := chain_eq hBroken hAuthChain hAskAuth hAuthEq
    have hShapeEq : credShape' = credPin := (List.cons.inj (List.cons.inj hAuthList).2).1
    rw [hShapeEq] at hNe hVer
    exact Or.inr ⟨preF, standing, history, oldTags, post, inst, tx, key, nonce, slot, code, hidingBase, st, w,
      hPreCfg, hBoundVal, hBoundChain, hDoorsVal, hStVal, hNe, hPos, hVer, hRet⟩

end

#assert_std_axioms packContextM_bwp checkWordsM_bwp receiveCredentialM_bwp
  emptyLimbM_bwp emptyPath256M_bwp checkShownAttrM_bwp constantKey_bwp
  gateEntryM_bwp credentialGateChild_is_machine credentialGateChild_run
  credentialGateChild_hiding_proof tooth_gate_child_requires_hiding_proof

end PanZk.Zkvm.SolanaSquared.CredentialGateChild

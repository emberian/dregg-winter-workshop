-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemBookLookFree
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.GigacircuitShardOps
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SbpfZkExec`: the statement of an sBPF run, and the parts its regions share

* The settled root over every public word of a run (`sbpfSettledRoot`), injective when the sponge
  has no collision (`sbpfSettledRoot_inj`), and the end of the entry region that computes it
  (`settleSP`): the boundary accumulator of the RAM words and the bus commitment
  `gigacircuit_sparse_ram_merge.sembook` consumes.
* The word operations and `SP` helpers the regions use, and the hash chain of the code and the
  read-only bytes (`R_7`).
* The settlement relation proved as one word circuit (`sbpf_lifted_token_settlement.wprog`).

The regions that execute instructions, and the book, are `PanZk.Zkvm.SbpfChiplets`.
-/

namespace PanZk.Zkvm.SbpfZkExec

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.GigacircuitSparseRam

set_option autoImplicit false

/-! ## 1. Domain Constants & `settled_root` Injectivity -/

/-- Domain tag `"SBPFPROG"` authenticating sBPF ISA version, bytecode words, and entry PC. -/
def domSbpfProg : BitVec 64 := 0x5342504650524F47#64
/-- Domain tag `"SBPFREGS"` authenticating initial registers `r1..r10`. -/
def domSbpfRegs : BitVec 64 := 0x5342504652454753#64
/-- Domain tag `"SBPFSTLD"` authenticating the shard's public IO and `"GIGARAM1"` bus commitment. -/
def domSbpfSettled : BitVec 64 := 0x5342504653544C44#64
/-- Canonical `DRGLINK/BUS/v1` domain prefix `"DRGLINK/"`. -/
def domDrgLinkA : BitVec 64 := 0x2F4B4E494C475244#64
/-- Canonical `DRGLINK/BUS/v1` domain suffix `"BUS/v1\0\0"`. -/
def domDrgLinkB : BitVec 64 := 0x000031762F535542#64
/-- `"GIGARAM1"` bus schema shared with `gigacircuit_sparse_ram_merge.sembook`. -/
def schemaGigaRamBus : BitVec 64 := 0x314D415241474947#64
/-- `"GIGASUM1"` summary domain shared with `gigacircuit_sparse_ram_merge.sembook`. -/
def domGigaSummary : BitVec 64 := 0x314D555341474947#64

/-- 256-bit (`4 × 64`-bit) digest tuple. -/
abbrev SbpfHash256 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
/-- 384-bit (`6 × 64`-bit) `DRGLINK/BUS/v1` commitment tuple. -/
abbrev SbpfHash384 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
/-- 64-byte (`8 × 64`-bit) block input to 12-round `TurboSHAKE12`. -/
abbrev SbpfBlock64 :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
/-- Idealized 64-byte → 32-byte sponge compression oracle. -/
abbrev SbpfSponge64 := SbpfBlock64 → SbpfHash256

/-- The 64-byte input block hashed by `sbpfHashPair H a b`. -/
def sbpfHashPairBlock (a b : SbpfHash256) : SbpfBlock64 :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

def sbpfHashPair (H : SbpfSponge64) (a b : SbpfHash256) : SbpfHash256 :=
  H (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

/-- Two distinct sponge blocks among the finite list `qs` collide under `H`. -/
def SbpfCollisionIn (H : SbpfSponge64) (qs : List SbpfBlock64) : Prop :=
  ∃ x ∈ qs, ∃ y ∈ qs, x ≠ y ∧ H x = H y

private theorem sbpfHashPair_inj {H : SbpfSponge64} {qs : List SbpfBlock64}
    {a₁ b₁ a₂ b₂ : SbpfHash256}
    (h₁ : sbpfHashPairBlock a₁ b₁ ∈ qs) (h₂ : sbpfHashPairBlock a₂ b₂ ∈ qs)
    (h : sbpfHashPair H a₁ b₁ = sbpfHashPair H a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ SbpfCollisionIn H qs := by
  if hblk : sbpfHashPairBlock a₁ b₁ = sbpfHashPairBlock a₂ b₂ then
    rcases a₁ with ⟨a10, a11, a12, a13⟩
    rcases b₁ with ⟨b10, b11, b12, b13⟩
    rcases a₂ with ⟨a20, a21, a22, a23⟩
    rcases b₂ with ⟨b20, b21, b22, b23⟩
    simp only [sbpfHashPairBlock, Prod.mk.injEq] at hblk
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hblk
    subst e0 e1 e2 e3 e4 e5 e6 e7
    exact Or.inl ⟨rfl, rfl⟩
  else
    exact Or.inr ⟨sbpfHashPairBlock a₁ b₁, h₁, sbpfHashPairBlock a₂ b₂, h₂, hblk, h⟩

/-- Pure specification of `sbpf_zk_exec`'s 256-bit `settled_root`, binding `(progDig, initRegsDig,
preDictDig, postDictDig, sbfVer, exitCode, cuUsed, bus48)` under `H`. -/
def sbpfSettledRoot (H : SbpfSponge64)
    (progDig initRegsDig preDictDig postDictDig : SbpfHash256)
    (sbfVer exitCode cuUsed : BitVec 64)
    (bus48 : SbpfHash384) : SbpfHash256 :=
  let progRegsH := sbpfHashPair H progDig initRegsDig
  let ramH := sbpfHashPair H preDictDig postDictDig
  let metaBusLo := H (domSbpfSettled, sbfVer, exitCode, cuUsed,
                      bus48.1, bus48.2.1, bus48.2.2.1, bus48.2.2.2.1)
  let metaBusHi := H (domSbpfSettled ^^^ 1#64, bus48.2.2.2.2.1, bus48.2.2.2.2.2, 0#64,
                      metaBusLo.1, metaBusLo.2.1, metaBusLo.2.2.1, metaBusLo.2.2.2)
  sbpfHashPair H (sbpfHashPair H progRegsH ramH) metaBusHi

/-- The 6 sponge blocks queried by `sbpfSettledRoot`. -/
def sbpfSettledRootBlocks (H : SbpfSponge64)
    (progDig initRegsDig preDictDig postDictDig : SbpfHash256)
    (sbfVer exitCode cuUsed : BitVec 64)
    (bus48 : SbpfHash384) : List SbpfBlock64 :=
  let bProgRegs := sbpfHashPairBlock progDig initRegsDig
  let progRegsH := H bProgRegs
  let bRam := sbpfHashPairBlock preDictDig postDictDig
  let ramH := H bRam
  let bLeft := sbpfHashPairBlock progRegsH ramH
  let leftH := H bLeft
  let bMetaLo : SbpfBlock64 :=
    (domSbpfSettled, sbfVer, exitCode, cuUsed,
     bus48.1, bus48.2.1, bus48.2.2.1, bus48.2.2.2.1)
  let metaBusLo := H bMetaLo
  let bMetaHi : SbpfBlock64 :=
    (domSbpfSettled ^^^ 1#64, bus48.2.2.2.2.1, bus48.2.2.2.2.2, 0#64,
     metaBusLo.1, metaBusLo.2.1, metaBusLo.2.2.1, metaBusLo.2.2.2)
  let metaBusHi := H bMetaHi
  [bProgRegs, bRam, bLeft, bMetaLo, bMetaHi, sbpfHashPairBlock leftH metaBusHi]

/-- Located collision-resistance injectivity of `sbpfSettledRoot` over all 8 committed public-IO
fields: either all 8 inputs agree, or two distinct blocks among the 12 sponge blocks queried
by the two roots collide under `H`. -/
theorem sbpfSettledRoot_inj {H : SbpfSponge64}
    {p₁ p₂ r₁ r₂ pr₁ pr₂ po₁ po₂ : SbpfHash256}
    {v₁ v₂ e₁ e₂ c₁ c₂ : BitVec 64}
    {b₁ b₂ : SbpfHash384}
    (heq : sbpfSettledRoot H p₁ r₁ pr₁ po₁ v₁ e₁ c₁ b₁ =
           sbpfSettledRoot H p₂ r₂ pr₂ po₂ v₂ e₂ c₂ b₂) :
    (p₁ = p₂ ∧ r₁ = r₂ ∧ pr₁ = pr₂ ∧ po₁ = po₂ ∧
     v₁ = v₂ ∧ e₁ = e₂ ∧ c₁ = c₂ ∧ b₁ = b₂) ∨
    SbpfCollisionIn H
      (sbpfSettledRootBlocks H p₁ r₁ pr₁ po₁ v₁ e₁ c₁ b₁ ++
       sbpfSettledRootBlocks H p₂ r₂ pr₂ po₂ v₂ e₂ c₂ b₂) := by
  let qs := sbpfSettledRootBlocks H p₁ r₁ pr₁ po₁ v₁ e₁ c₁ b₁ ++
            sbpfSettledRootBlocks H p₂ r₂ pr₂ po₂ v₂ e₂ c₂ b₂
  have hmemL : ∀ x ∈ sbpfSettledRootBlocks H p₁ r₁ pr₁ po₁ v₁ e₁ c₁ b₁, x ∈ qs :=
    fun _ hx => List.mem_append_left _ hx
  have hmemR : ∀ x ∈ sbpfSettledRootBlocks H p₂ r₂ pr₂ po₂ v₂ e₂ c₂ b₂, x ∈ qs :=
    fun _ hx => List.mem_append_right _ hx
  unfold sbpfSettledRoot at heq
  rcases sbpfHashPair_inj (hmemL _ (by simp [sbpfSettledRootBlocks, sbpfHashPair, sbpfHashPairBlock]))
      (hmemR _ (by simp [sbpfSettledRootBlocks, sbpfHashPair, sbpfHashPairBlock])) heq with ⟨hleft, hhi⟩ | hcol
  · rcases sbpfHashPair_inj (hmemL _ (by simp [sbpfSettledRootBlocks, sbpfHashPair, sbpfHashPairBlock]))
        (hmemR _ (by simp [sbpfSettledRootBlocks, sbpfHashPair, sbpfHashPairBlock])) hleft with ⟨hpr, hram⟩ | hcol
    · rcases sbpfHashPair_inj (hmemL _ (by simp [sbpfSettledRootBlocks, sbpfHashPairBlock]))
          (hmemR _ (by simp [sbpfSettledRootBlocks, sbpfHashPairBlock])) hpr with ⟨hp, hr⟩ | hcol
      · rcases sbpfHashPair_inj (hmemL _ (by simp [sbpfSettledRootBlocks, sbpfHashPairBlock]))
            (hmemR _ (by simp [sbpfSettledRootBlocks, sbpfHashPairBlock])) hram with ⟨hpre, hpost⟩ | hcol
        · let bHi₁ : SbpfBlock64 :=
            (domSbpfSettled ^^^ 1#64, b₁.2.2.2.2.1, b₁.2.2.2.2.2, 0#64,
             (H (domSbpfSettled, v₁, e₁, c₁, b₁.1, b₁.2.1, b₁.2.2.1, b₁.2.2.2.1)).1,
             (H (domSbpfSettled, v₁, e₁, c₁, b₁.1, b₁.2.1, b₁.2.2.1, b₁.2.2.2.1)).2.1,
             (H (domSbpfSettled, v₁, e₁, c₁, b₁.1, b₁.2.1, b₁.2.2.1, b₁.2.2.2.1)).2.2.1,
             (H (domSbpfSettled, v₁, e₁, c₁, b₁.1, b₁.2.1, b₁.2.2.1, b₁.2.2.2.1)).2.2.2)
          let bHi₂ : SbpfBlock64 :=
            (domSbpfSettled ^^^ 1#64, b₂.2.2.2.2.1, b₂.2.2.2.2.2, 0#64,
             (H (domSbpfSettled, v₂, e₂, c₂, b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1)).1,
             (H (domSbpfSettled, v₂, e₂, c₂, b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1)).2.1,
             (H (domSbpfSettled, v₂, e₂, c₂, b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1)).2.2.1,
             (H (domSbpfSettled, v₂, e₂, c₂, b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1)).2.2.2)
          if hblkHi : bHi₁ = bHi₂ then
            simp only [bHi₁, bHi₂, Prod.mk.injEq] at hblkHi
            obtain ⟨_, hb4, hb5, _, m0, m1, m2, m3⟩ := hblkHi
            let bLo₁ : SbpfBlock64 := (domSbpfSettled, v₁, e₁, c₁, b₁.1, b₁.2.1, b₁.2.2.1, b₁.2.2.2.1)
            let bLo₂ : SbpfBlock64 := (domSbpfSettled, v₂, e₂, c₂, b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1)
            have hloEq : H bLo₁ = H bLo₂ := Prod.ext m0 (Prod.ext m1 (Prod.ext m2 m3))
            if hblkLo : bLo₁ = bLo₂ then
              simp only [bLo₁, bLo₂, Prod.mk.injEq] at hblkLo
              obtain ⟨_, hv, he, hc, hb0, hb1, hb2, hb3⟩ := hblkLo
              have hbEq : b₁ = b₂ :=
                Prod.ext hb0 (Prod.ext hb1 (Prod.ext hb2 (Prod.ext hb3 (Prod.ext hb4 hb5))))
              exact Or.inl ⟨hp, hr, hpre, hpost, hv, he, hc, hbEq⟩
            else
              exact Or.inr ⟨bLo₁, hmemL _ (by simp [sbpfSettledRootBlocks, bLo₁]),
                            bLo₂, hmemR _ (by simp [sbpfSettledRootBlocks, bLo₂]), hblkLo, hloEq⟩
          else
            exact Or.inr ⟨bHi₁, hmemL _ (by simp [sbpfSettledRootBlocks, bHi₁]),
                          bHi₂, hmemR _ (by simp [sbpfSettledRootBlocks, bHi₂]), hblkHi, hhi⟩
        · exact Or.inr hcol
      · exact Or.inr hcol
    · exact Or.inr hcol
  · exact Or.inr hcol

/-! ## 2. `SemDsl` Hardware Primitives for `sBPF v0..v3` -/

/-- Arithmetic right shift by constant `s` bits in `SemM`. -/
def sarW (a : W .u64) (s : UInt8) : SemM (W .u64) :=
  emitW .u64 (.shift a.id (.sar s))

/-- Full 128-bit unsigned `64×64 → 128` multiplication `(lo64, hi64)` (`IntMulCo`). -/
def mulLoHiW (a b : W .u64) : SemM (W .u64 × W .u64) := fun _ => do
  let lo ← CertSP.emitOp (.mul a.id b.id) rfl
  return (⟨lo⟩, ⟨lo + 1⟩)

/-- Zero-extend low 32 bits to 64 bits (`1` `WordAndRow`). -/
def zext32W (w : W .u64) : SemM (W .u64) := do
  let m32 ← constW 0xFFFF_FFFF#64
  (w &&w m32)

/-- Sign-extend low 32 bits to 64 bits (`0` `WordAndRow`s, pure linear shifts). -/
def sext32W (w : W .u64) : SemM (W .u64) := do
  let hi ← shlW w 32
  sarW hi 32

/-- The run's layout words sit in three header cells of the arena, read by the entry region into
the statement and by the call and memory regions where they are used:
cell `18` = `(textVaddr, roVaddr)`, cell `19` = `(gaps, stackLen)`, cell `20` = `(heapLen, inputLen)`.
`textVaddr` is the address `callx` counts slots from, `roVaddr` the address of the read-only data,
`gaps` (`0` or `1`) whether every stack frame is followed by an unmapped frame, and the three
lengths the byte sizes of the stack, the heap and the input. -/
def sbpfCfgCell : BitVec 64 := 18#64

/-! ## 3. The hash chain, and helpers of the entry and dictionary regions -/

/-- **`R_7`: `sbpf_code_hash` (`cost = 1`, `ncarry = 5`).**
Hashes all `numCodePairs` 2-slot cons cells of the sBPF bytecode text into `codeHash`. -/
def sbpfCodeHashProg : SemM (W .hashPtr) := do
  let idx ← arg0W
  let numPairs ← arg1W
  let codeBase ← carryInW 0
  let h0 ← carryInW 1; let h1 ← carryInW 2; let h2 ← carryInW 3; let h3 ← carryInW 4
  let one ← constW 1#64
  let selfId ← constW 7#64
  let cellPtr ← (codeBase +w idx)
  let (cw0, cw1) ← consReadW cellPtr.toConsPtr
  let nh ← hash8W h0 h1 h2 h3 cw0 cw1 idx one
  let idx1 ← addKW idx 1#64
  let more ← (idx1 <w numPairs)
  sem_if more then do
    let r ← callNextW selfId idx1 numPairs [codeBase, nh.1, nh.2.1, nh.2.2.1, nh.2.2.2]
    return r.toHashPtr
  else
    hashAllocW nh.1 nh.2.1 nh.2.2.1 nh.2.2.2

def readCellsSP (en c n : Nat) : SP (List Nat) := do
  let mut out : List Nat := []
  for k in List.range n do
    let p ← SP.addK c (BitVec.ofNat 64 k)
    let (a, b) ← SP.consRead en p
    out := out ++ [a, b]
  return out

def neqWordsSP (xs ys : List Nat) : SP Nat := do
  let mut acc ← SP.const 0#64
  for (x, y) in xs.zip ys do
    let d ← SP.neZero (← SP.xor x y)
    acc ← SP.or acc d
  return acc

def orAllSP (xs : List Nat) : SP Nat := do
  let mut acc ← SP.const 0#64
  for x in xs do
    acc ← SP.or acc x
  return acc

def ts12SP (en w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : SP (List Nat) := do
  let (a0, a1, a2, a3) ← SP.hash64 en [w0, w1, w2, w3, w4, w5, w6, w7]
  return [a0, a1, a2, a3]

def packExt5SP (en : Nat) (ws : List Nat) : SP Nat := do
  let hp ← SP.hashAlloc en (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)
  SP.consAlloc en hp (ws.getD 4 0)

def unpackExt5SP (en cPtr : Nat) : SP (List Nat) := do
  let (hp, w4) ← SP.consRead en cPtr
  let (w0, w1, w2, w3) ← SP.hashRead en hp
  return [w0, w1, w2, w3, w4]

def extNonZeroMaskSP (e : Nat) : SP Nat := do
  let ws ← SP.extToWords e
  let o ← orAllSP ws
  SP.neZero o

def ramFactorSbpfSP (alpha alpha2 gamma addr val : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let t1 ← SP.extMul alpha (← SP.extFromWords [addr, z, z, z, z])
  let t2 ← SP.extMul alpha2 (← SP.extFromWords [val, z, z, z, z])
  SP.extLin 0 [(gamma, 0), (t1, 0), (t2, 0)]

def gigaSummary256SbpfSP (en sIdx eIdx : Nat) (preD postD : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let dr ← ts12SP en (preD.getD 0 z) (preD.getD 1 z) (preD.getD 2 z) (preD.getD 3 z)
    (postD.getD 0 z) (postD.getD 1 z) (postD.getD 2 z) (postD.getD 3 z)
  ts12SP en (← SP.const domGigaSummary) sIdx eIdx (dr.getD 0 z) (dr.getD 1 z) (dr.getD 2 z) (dr.getD 3 z) z

def drglinkCommit48SbpfSP (en schema : Nat) (payload salt : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let dA ← SP.const domDrgLinkA
  let dB ← SP.const domDrgLinkB
  let dA1 ← SP.const (domDrgLinkA ^^^ 1#64)
  let six ← SP.const 6#64
  let p0 := payload.getD 0 z; let p1 := payload.getD 1 z
  let p2 := payload.getD 2 z; let p3 := payload.getD 3 z
  let s0 := salt.getD 0 z; let s1 := salt.getD 1 z
  let s2 := salt.getD 2 z; let s3 := salt.getD 3 z
  let sh ← ts12SP en dA dB schema s0 s1 s2 s3 six
  let cLo ← ts12SP en (sh.getD 0 z) (sh.getD 1 z) (sh.getD 2 z) (sh.getD 3 z) p0 p1 p2 p3
  let x0 ← SP.xor p0 s0; let x1 ← SP.xor p1 s1
  let x2 ← SP.xor p2 s2; let x3 ← SP.xor p3 s3
  let cHi ← ts12SP en dA1 schema x0 x1 x2 x3 (cLo.getD 0 z) (cLo.getD 1 z)
  return cLo ++ (cHi.take 2)

/-- The end of the entry region: the boundary accumulator over the dictionary's products, the bus
commitment, and the settled root over every public word. -/
def settleSP (one z shardIdx sbfVer nDict pChal pAcc exitCode cuUsed hasDict topPtr : Nat)
    (progDig initRegsDig salt claimedBus48 : List Nat) : SP Nat := do
  let (pD, pP) ← SP.consRead hasDict topPtr
  let (pPrD, pPoD) ← SP.consRead hasDict pD
  let (pPrP, pPoP) ← SP.consRead hasDict pP
  let (prd0, prd1, prd2, prd3) ← SP.hashRead hasDict pPrD
  let (pod0, pod1, pod2, pod3) ← SP.hashRead hasDict pPoD
  let preD ← [prd0, prd1, prd2, prd3].mapM fun w => SP.mux hasDict w z
  let postD ← [pod0, pod1, pod2, pod3].mapM fun w => SP.mux hasDict w z

  let fsOut ← SP.perm ([shardIdx, nDict] ++ progDig ++ initRegsDig ++ preD ++ postD ++
    [← SP.const 0x1F#64, ← SP.const 0x8000000000000000#64] ++ List.replicate 5 z)
  let chalW ← readCellsSP hasDict pChal 5
  let rawPrePW ← unpackExt5SP hasDict pPrP
  let rawPostPW ← unpackExt5SP hasDict pPoP
  let safePrePW := [← SP.mux hasDict (rawPrePW.getD 0 z) one,
                    ← SP.mux hasDict (rawPrePW.getD 1 z) z,
                    ← SP.mux hasDict (rawPrePW.getD 2 z) z,
                    ← SP.mux hasDict (rawPrePW.getD 3 z) z,
                    ← SP.mux hasDict (rawPrePW.getD 4 z) z]
  let safePostPW := [← SP.mux hasDict (rawPostPW.getD 0 z) one,
                     ← SP.mux hasDict (rawPostPW.getD 1 z) z,
                     ← SP.mux hasDict (rawPostPW.getD 2 z) z,
                     ← SP.mux hasDict (rawPostPW.getD 3 z) z,
                     ← SP.mux hasDict (rawPostPW.getD 4 z) z]
  let preP ← SP.extFromWords safePrePW
  let postP ← SP.extFromWords safePostPW
  let rawAccW ← readCellsSP hasDict pAcc 3
  let safeAccW := [← SP.mux hasDict (rawAccW.getD 0 z) one,
                   ← SP.mux hasDict (rawAccW.getD 1 z) z,
                   ← SP.mux hasDict (rawAccW.getD 2 z) z,
                   ← SP.mux hasDict (rawAccW.getD 3 z) z,
                   ← SP.mux hasDict (rawAccW.getD 4 z) z]
  let accE ← SP.extFromWords safeAccW
  SP.trapIf (← SP.and hasDict (← orAllSP [
    ← neqWordsSP chalW (fsOut.take 10),
    ← SP.isZero (← extNonZeroMaskSP preP),
    ← extNonZeroMaskSP (← SP.extAdd (← SP.extMul accE preP) postP)]))

  let sum256 ← gigaSummary256SbpfSP one shardIdx (← SP.addK shardIdx 1#64) preD postD
  let bus48 ← drglinkCommit48SbpfSP one (← SP.const schemaGigaRamBus) sum256 salt
  SP.trapIf (← neqWordsSP claimedBus48 bus48)

  let progRegsH ← ts12SP one (progDig.getD 0 z) (progDig.getD 1 z) (progDig.getD 2 z) (progDig.getD 3 z)
    (initRegsDig.getD 0 z) (initRegsDig.getD 1 z) (initRegsDig.getD 2 z) (initRegsDig.getD 3 z)
  let ramH ← ts12SP one (preD.getD 0 z) (preD.getD 1 z) (preD.getD 2 z) (preD.getD 3 z)
    (postD.getD 0 z) (postD.getD 1 z) (postD.getD 2 z) (postD.getD 3 z)
  let leftH ← ts12SP one (progRegsH.getD 0 z) (progRegsH.getD 1 z) (progRegsH.getD 2 z) (progRegsH.getD 3 z)
    (ramH.getD 0 z) (ramH.getD 1 z) (ramH.getD 2 z) (ramH.getD 3 z)
  let metaBusLo ← ts12SP one (← SP.const domSbpfSettled) sbfVer exitCode cuUsed
    (bus48.getD 0 z) (bus48.getD 1 z) (bus48.getD 2 z) (bus48.getD 3 z)
  let metaBusHi ← ts12SP one (← SP.const (domSbpfSettled ^^^ 1#64)) (bus48.getD 4 z) (bus48.getD 5 z) z
    (metaBusLo.getD 0 z) (metaBusLo.getD 1 z) (metaBusLo.getD 2 z) (metaBusLo.getD 3 z)
  let stH ← ts12SP one (leftH.getD 0 z) (leftH.getD 1 z) (leftH.getD 2 z) (leftH.getD 3 z)
    (metaBusHi.getD 0 z) (metaBusHi.getD 1 z) (metaBusHi.getD 2 z) (metaBusHi.getD 3 z)
  SP.hashAlloc one (stH.getD 0 z) (stH.getD 1 z) (stH.getD 2 z) (stH.getD 3 z)

def sbpfCodeHashSrc : SemSrc := SemM.regionC 7 "sbpf_code_hash" 1 5 sbpfCodeHashProg

/-! ## 4. The settlement relation as a word circuit -/

/-- **Lifted Basic-Block `sBPF` Token-2022 / DeFi Settlement Region (`0` `mulRows`, pure 64-bit `WPRG` v1).** -/
def sbpfLiftedSettlementProg : SemM (W .u64) := do
  let expectedDigestLo ← arg0W
  let expectedDigestHi ← arg1W
  let srcPre       ← carryInW 0
  let srcPost      ← carryInW 1
  let dstPre       ← carryInW 2
  let dstPost      ← carryInW 3
  let feeVaultPre  ← carryInW 4
  let feeVaultPost ← carryInW 5
  let grossAmt     ← carryInW 6
  let netAmt       ← carryInW 7
  let feeAmt       ← carryInW 8
  let maxFee       ← carryInW 9
  let minNetOut    ← carryInW 10
  let authOk       ← carryInW 11
  let one ← constW 1#64
  requireEqW authOk one
  requireLeW feeAmt maxFee
  requireLeW minNetOut netAmt
  requireLeW grossAmt srcPre
  requireEqW (← (srcPre -w grossAmt)) srcPost
  let splitSum ← (netAmt +w feeAmt)
  requireLeW netAmt splitSum
  requireEqW splitSum grossAmt
  let newDst ← (dstPre +w netAmt)
  requireLeW dstPre newDst
  requireEqW newDst dstPost
  let newVault ← (feeVaultPre +w feeAmt)
  requireLeW feeVaultPre newVault
  requireEqW newVault feeVaultPost
  let s1 ← shlW srcPost 1
  let s2 ← shlW dstPre 2
  let s3 ← shlW dstPost 3
  let x1 ← (srcPre ^w s1)
  let x2 ← (x1 ^w s2)
  let foldLo ← (x2 ^w s3)
  let v1 ← shlW feeVaultPost 1
  let v2 ← shlW grossAmt 2
  let v3 ← shlW feeAmt 3
  let y1 ← (feeVaultPre ^w v1)
  let y2 ← (y1 ^w v2)
  let foldHi ← (y2 ^w v3)
  requireEqW foldLo expectedDigestLo
  requireEqW foldHi expectedDigestHi
  return netAmt

def sbpfLiftedSettlementSrc : SemSrc :=
  SemM.regionC 0 "sbpf_lifted_token_settlement" 1 12 sbpfLiftedSettlementProg

def sbpfLiftedSettlementCircuit : WordCircuit :=
  (SemReg.compile sbpfLiftedSettlementSrc).circuit

/-- Emit `sbpf_lifted_token_settlement.wprog`. -/
def emitSettlement (outDir : String) : IO Unit := do
  let wc := sbpfLiftedSettlementCircuit
  let bytes := encodeWordCircuitWprg wc
  let path := s!"{outDir}/sbpf_lifted_token_settlement.wprog"
  IO.FS.writeBinFile path bytes
  IO.println s!"EMITTED {path} (words={wc.numWords}, andRows={wc.andRows.length}, bytes={bytes.size})"

end PanZk.Zkvm.SbpfZkExec

#assert_std_axioms
  PanZk.Zkvm.SbpfZkExec.sbpfSettledRoot_inj

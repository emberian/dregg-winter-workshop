import PanZk.Zkvm.Rv64ImGptSpec
import PanZk.Zkvm.SemBookLookFree
import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.Zkvm.Rv64ImGptMmap` — `SemDsl` Ragged `RV64IM + GptCNode + Mmap` Regions, Static Lifter & Soundness

Imports `PanZk.Zkvm.Rv64ImGptSpec` (`rv64Step`, `gptTranslate`, `gptTranslate_guard_skip_sound`,
`gptTranslate_capability_no_ambient_authority`) and compiles the 10-region `rv64ImGptBook` (`SVB6`
`rv64im_gpt_mmap.sembook`), proves `mmap_verified_proof_object_bus_sound`,
`liftRv64BasicBlock_refines_steps`, whole-book `rv64ImGptBook` soundness, and negative `#tooth`
circuit refuters.
-/

namespace PanZk.Zkvm.Rv64ImGptMmap

open PanZk.Compile.TwistRam
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks exprHash_inj_on)

set_option autoImplicit false

/-! ## 3. `DRGLINK/BUS/v1` 48-Byte Commitments, `.zolean` Reflection, & `SemDsl` Regions -/

/-- Domain tag `"RV64RMEV"` for rolling `TwistRam` `RamEvent` stream hashing. -/
def domRv64RamEv : BitVec 64 := 0x52563634524D4556#64
/-- Domain tag `"RV64MMHI"` for the upper half of 48-byte `MmapVerifiedProofData` `objDigest48`. -/
def domRv64MmapHi : BitVec 64 := 0x525636344D4D4849#64
/-- Domain tag `"RV64PRTL"` for `MmapSemanticPortal` native accelerator & statement hashing. -/
def domRv64Portal : BitVec 64 := 0x525636345052544C#64
/-- Domain tag `"RV64PROG"` binding ELF text words + GPT address space + boot regs (`REVIEW_05 #6`). -/
def domRv64Prog : BitVec 64 := 0x5256363450524F47#64
/-- Domain tag `"RV64STLD"` binding `(preMemRoot, postMemRoot, progGptDigest, finalA0, evAcc, mmapC48, portalC48)` in `settled_root`. -/
def domRv64Settled : BitVec 64 := 0x5256363453544C44#64
/-- Canonical `.zolean` `DRGLINK/BUS/v1` proposition schema `"PROPV1"`. -/
def schemaZoleanPropV1 : BitVec 64 := 0x000050524F505631#64
/-- Canonical `MmapSemanticPortal` `DRGLINK/BUS/v1` schema `"PRTLV1"`. -/
def schemaPortalBusV1 : BitVec 64 := 0x00005052544C5631#64

private theorem hash256_ext_rv {a b : Hash256}
    (h0 : a.1 = b.1) (h1 : a.2.1 = b.2.1) (h2 : a.2.2.1 = b.2.2.1) (h3 : a.2.2.2 = b.2.2.2) :
    a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  subst h0 h1 h2 h3; rfl

private theorem hash384_proj_rv {a b : Hash384} (h : a = b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧
    a.2.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2 = b.2.2.2.2.2 := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Salted 48-byte (`384`-bit, `6 × u64`) `DRGLINK/BUS/v1` commitment matching `ZoleanBusWitness::commit48`. -/
def rv64BusCommit48 (H : Sponge64) (schema : BitVec 64) (payload salt : Hash256) : Hash384 :=
  let sh := H (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let cLo := hashPair H sh payload
  let cHi := H (domDrgLinkA ^^^ 1#64, schema,
                payload.1 ^^^ salt.1, payload.2.1 ^^^ salt.2.1,
                payload.2.2.1 ^^^ salt.2.2.1, payload.2.2.2 ^^^ salt.2.2.2,
                cLo.1, cLo.2.1)
  (cLo.1, cLo.2.1, cLo.2.2.1, cLo.2.2.2, cHi.1, cHi.2.1)

/-- Non-vacuous finite-`Q` injectivity of `rv64BusCommit48`. -/
theorem rv64BusCommit48_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {sc₁ sc₂ : BitVec 64} {p₁ s₁ p₂ s₂ : Hash256}
    (hQ₁ : ∀ b ∈ drglinkBusCommit48Blocks H sc₁ p₁ s₁, Q b)
    (hQ₂ : ∀ b ∈ drglinkBusCommit48Blocks H sc₂ p₂ s₂, Q b)
    (heq : rv64BusCommit48 H sc₁ p₁ s₁ = rv64BusCommit48 H sc₂ p₂ s₂) :
    sc₁ = sc₂ ∧ p₁ = p₂ ∧ s₁ = s₂ := by
  unfold rv64BusCommit48 at heq
  obtain ⟨c0, c1, c2, c3, _, _⟩ := hash384_proj_rv heq
  obtain ⟨hsh, hp⟩ := hH.hashPair_inj
    (hQ₁ _ (by simp [drglinkBusCommit48Blocks]))
    (hQ₂ _ (by simp [drglinkBusCommit48Blocks]))
    (hash256_ext_rv c0 c1 c2 c3)
  obtain ⟨_, _, hsc, s0, s1, s2, s3, _⟩ := block64_eq
    (hH _ _ (hQ₁ _ (by simp [drglinkBusCommit48Blocks]))
            (hQ₂ _ (by simp [drglinkBusCommit48Blocks])) hsh)
  exact ⟨hsc, hp, hash256_ext_rv s0 s1 s2 s3⟩

/-- Located collision-or-injectivity of `rv64BusCommit48` over its 4 queried sponge blocks. -/
theorem rv64BusCommit48_inj {H : Sponge64}
    {sc₁ sc₂ : BitVec 64} {p₁ s₁ p₂ s₂ : Hash256}
    (heq : rv64BusCommit48 H sc₁ p₁ s₁ = rv64BusCommit48 H sc₂ p₂ s₂) :
    (sc₁ = sc₂ ∧ p₁ = p₂ ∧ s₁ = s₂) ∨
    CollisionAmong H
      (· ∈ drglinkBusCommit48Blocks H sc₁ p₁ s₁ ++ drglinkBusCommit48Blocks H sc₂ p₂ s₂) := by
  rcases collisionAmong_or_injOn H
      (· ∈ drglinkBusCommit48Blocks H sc₁ p₁ s₁ ++ drglinkBusCommit48Blocks H sc₂ p₂ s₂) with hCol | hInj
  · exact Or.inr hCol
  · exact Or.inl (rv64BusCommit48_inj_on hInj
      (fun _ hb => List.mem_append_left _ hb)
      (fun _ hb => List.mem_append_right _ hb) heq)

/-- 48-byte (`384`-bit) `objDigest48` over an 8-word (`64`-byte) zero-copy `MmapVerifiedProofData` frame. -/
def mmapObjDigest48 (H : Sponge64) (numWords : BitVec 64) (loQuad hiQuad : Hash256) : Hash384 :=
  let dLo := hashPair H loQuad hiQuad
  let dHi := H (domRv64MmapHi, numWords,
                loQuad.1 ^^^ hiQuad.1, loQuad.2.1 ^^^ hiQuad.2.1,
                loQuad.2.2.1 ^^^ hiQuad.2.2.1, loQuad.2.2.2 ^^^ hiQuad.2.2.2,
                dLo.1, dLo.2.1)
  (dLo.1, dLo.2.1, dLo.2.2.1, dLo.2.2.2, dHi.1, dHi.2.1)

/-- Located collision-or-injectivity of `mmapObjDigest48` on its two `dLo` sponge blocks. -/
theorem mmapObjDigest48_words_inj {H : Sponge64}
    {n₁ n₂ : BitVec 64} {l₁ h₁ l₂ h₂ : Hash256}
    (heq : mmapObjDigest48 H n₁ l₁ h₁ = mmapObjDigest48 H n₂ l₂ h₂) :
    (l₁ = l₂ ∧ h₁ = h₂) ∨
    CollisionAmong H (· ∈ [hashPairBlock l₁ h₁, hashPairBlock l₂ h₂]) := by
  unfold mmapObjDigest48 at heq
  obtain ⟨c0, c1, c2, c3, _, _⟩ := hash384_proj_rv heq
  have hdLo : H (hashPairBlock l₁ h₁) = H (hashPairBlock l₂ h₂) := hash256_ext_rv c0 c1 c2 c3
  if hblk : hashPairBlock l₁ h₁ = hashPairBlock l₂ h₂ then
    rcases l₁ with ⟨a0, a1, a2, a3⟩; rcases h₁ with ⟨b0, b1, b2, b3⟩
    rcases l₂ with ⟨c0', c1', c2', c3'⟩; rcases h₂ with ⟨d0, d1, d2, d3⟩
    simp only [hashPairBlock, Prod.mk.injEq] at hblk
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hblk
    subst e0 e1 e2 e3 e4 e5 e6 e7
    exact Or.inl ⟨rfl, rfl⟩
  else
    exact Or.inr ⟨hashPairBlock l₁ h₁, hashPairBlock l₂ h₂,
      List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, hblk, hdLo⟩

/-- Reflected `.zolean` 4-word predicate proposition `App^4 (Const constId []) (LitNat w0..w3)`. -/
def rv64PredExpr (constId : Nat) (w : Hash256) : PanZk.ZkLean.Expr :=
  .app (.app (.app (.app (.const constId [])
    (.lit (.natVal w.1.toNat)))
    (.lit (.natVal w.2.1.toNat)))
    (.lit (.natVal w.2.2.1.toNat)))
    (.lit (.natVal w.2.2.2.toNat))

theorem rv64PredExpr_bounded64 (constId : Nat) (hId : constId < 2 ^ 64) (w : Hash256) :
    exprBounded64 (rv64PredExpr constId w) :=
  ⟨⟨⟨⟨⟨hId, fun _ h => nomatch h⟩, w.1.isLt⟩, w.2.1.isLt⟩, w.2.2.1.isLt⟩, w.2.2.2.isLt⟩

/-- Direct closed-form `TurboShake12` computation of `exprHash H env (rv64PredExpr constId w)`. -/
def rv64PredExprHashDirect (H : Sponge64) (constId : BitVec 64) (w : Hash256) : Hash256 :=
  let lu := H (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
  let hHead := H (domExprNode, 3#64, constId, 0#64, lu.1, lu.2.1, lu.2.2.1, lu.2.2.2)
  let hL0 := H (domExprNode, 8#64, w.1, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p0 := hashPair H hHead hL0
  let hA0 := H (domExprNode, 4#64, p0.1, p0.2.1, p0.2.2.1, p0.2.2.2, 0#64, 0#64)
  let hL1 := H (domExprNode, 8#64, w.2.1, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p1 := hashPair H hA0 hL1
  let hA1 := H (domExprNode, 4#64, p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, 0#64, 0#64)
  let hL2 := H (domExprNode, 8#64, w.2.2.1, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p2 := hashPair H hA1 hL2
  let hA2 := H (domExprNode, 4#64, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2, 0#64, 0#64)
  let hL3 := H (domExprNode, 8#64, w.2.2.2, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p3 := hashPair H hA2 hL3
  H (domExprNode, 4#64, p3.1, p3.2.1, p3.2.2.1, p3.2.2.2, 0#64, 0#64)

theorem rv64PredExprHashDirect_eq_exprHash (H : Sponge64) (env : PanZk.ZkLean.Env)
    (constId : Nat) (hNoCtor : isCtorConst env constId = false) (w : Hash256) :
    rv64PredExprHashDirect H (BitVec.ofNat 64 constId) w =
      exprHash H env (rv64PredExpr constId w) := by
  have hC : exprSummaryWord env (.const constId []) = 3#64 := by
    simp [exprSummaryWord, exprTag, PanZk.ZkLean.Expr.hasFVar, PanZk.ZkLean.Expr.levels,
      isCtorNF, hNoCtor, PanZk.ZkLean.Expr.bvarRange]
  have hL : ∀ n : Nat, exprSummaryWord env (.lit (.natVal n)) = 8#64 := fun n => by
    simp [exprSummaryWord, exprTag, PanZk.ZkLean.Expr.hasFVar, PanZk.ZkLean.Expr.levels,
      isCtorNF, PanZk.ZkLean.Expr.bvarRange]
  have hA : ∀ f a : PanZk.ZkLean.Expr,
      f.hasFVar = false → a.hasFVar = false → f.levels = [] → a.levels = [] →
      isCtorNF env f = false → f.bvarRange = 0 → a.bvarRange = 0 →
      exprSummaryWord env (.app f a) = 4#64 := fun f a a1 a2 a3 a4 a5 a6 a7 => by
    simp [exprSummaryWord, exprTag, PanZk.ZkLean.Expr.hasFVar, PanZk.ZkLean.Expr.levels,
      isCtorNF, PanZk.ZkLean.Expr.bvarRange, a1, a2, a3, a4, a5, a6, a7]
  have hW : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  simp only [rv64PredExprHashDirect, rv64PredExpr, exprHash, lvlListHash, hC, hL, hW, List.length_nil]
  rw [hA (.const constId []) (.lit (.natVal w.1.toNat)) rfl rfl rfl rfl (by simp [isCtorNF, hNoCtor]) rfl rfl]
  rw [hA _ (.lit (.natVal w.2.1.toNat)) rfl rfl rfl rfl (by simp [isCtorNF, hNoCtor]) rfl rfl]
  rw [hA _ (.lit (.natVal w.2.2.1.toNat)) rfl rfl rfl rfl (by simp [isCtorNF, hNoCtor]) rfl rfl]
  rw [hA _ (.lit (.natVal w.2.2.2.toNat)) rfl rfl rfl rfl (by simp [isCtorNF, hNoCtor]) rfl rfl]

/-- Final 256-bit `sem_vm` `settled_root` binding `(preMemRoot, postMemRoot, progGptDigest, finalA0, evAcc, mmapC48, portalC48)`. -/
def rv64SettledRoot (H : Sponge64) (preMem postMem progDig evAcc : Hash256)
    (finalA0 : BitVec 64) (mmapC48 portalC48 : Hash384) : Hash256 :=
  let memH := hashPair H preMem postMem
  let mBus := H (domRv64Settled, finalA0,
                 mmapC48.1, mmapC48.2.1, mmapC48.2.2.1, mmapC48.2.2.2.1, mmapC48.2.2.2.2.1, mmapC48.2.2.2.2.2)
  let pBus := H (domRv64Settled ^^^ 1#64, evAcc.1 ^^^ evAcc.2.1,
                 portalC48.1, portalC48.2.1, portalC48.2.2.1, portalC48.2.2.2.1, portalC48.2.2.2.2.1, portalC48.2.2.2.2.2)
  let evProgH := hashPair H progDig evAcc
  let ioH := hashPair H evProgH (hashPair H mBus pBus)
  hashPair H memH ioH

/-- The 7 sponge input blocks queried by `rv64SettledRoot`. -/
def rv64SettledRootBlocks (H : Sponge64) (preMem postMem progDig evAcc : Hash256)
    (finalA0 : BitVec 64) (mmapC48 portalC48 : Hash384) : List Block64 :=
  let bMem := hashPairBlock preMem postMem
  let memH := H bMem
  let bM : Block64 := (domRv64Settled, finalA0,
    mmapC48.1, mmapC48.2.1, mmapC48.2.2.1, mmapC48.2.2.2.1, mmapC48.2.2.2.2.1, mmapC48.2.2.2.2.2)
  let mBus := H bM
  let bP : Block64 := (domRv64Settled ^^^ 1#64, evAcc.1 ^^^ evAcc.2.1,
    portalC48.1, portalC48.2.1, portalC48.2.2.1, portalC48.2.2.2.1, portalC48.2.2.2.2.1, portalC48.2.2.2.2.2)
  let pBus := H bP
  let bBP := hashPairBlock mBus pBus
  let bpH := H bBP
  let bEvProg := hashPairBlock progDig evAcc
  let evProgH := H bEvProg
  let bIo := hashPairBlock evProgH bpH
  let ioH := H bIo
  [bMem, bM, bP, bBP, bEvProg, bIo, hashPairBlock memH ioH]

/-- Non-vacuous finite-`Q` injectivity of `rv64SettledRoot`. -/
theorem rv64SettledRoot_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {pre₁ pre₂ post₁ post₂ prog₁ prog₂ ev₁ ev₂ : Hash256} {a₁ a₂ : BitVec 64}
    {m₁ m₂ p₁ p₂ : Hash384}
    (hQ₁ : ∀ b ∈ rv64SettledRootBlocks H pre₁ post₁ prog₁ ev₁ a₁ m₁ p₁, Q b)
    (hQ₂ : ∀ b ∈ rv64SettledRootBlocks H pre₂ post₂ prog₂ ev₂ a₂ m₂ p₂, Q b)
    (heq : rv64SettledRoot H pre₁ post₁ prog₁ ev₁ a₁ m₁ p₁ = rv64SettledRoot H pre₂ post₂ prog₂ ev₂ a₂ m₂ p₂) :
    pre₁ = pre₂ ∧ post₁ = post₂ ∧ prog₁ = prog₂ ∧ ev₁ = ev₂ ∧ a₁ = a₂ ∧ m₁ = m₂ ∧ p₁ = p₂ := by
  unfold rv64SettledRoot at heq
  obtain ⟨hmem, hio⟩ := hH.hashPair_inj
    (hQ₁ _ (by simp [rv64SettledRootBlocks, hashPair, hashPairBlock]))
    (hQ₂ _ (by simp [rv64SettledRootBlocks, hashPair, hashPairBlock])) heq
  obtain ⟨hpre, hpost⟩ := hH.hashPair_inj
    (hQ₁ _ (by simp [rv64SettledRootBlocks, hashPairBlock]))
    (hQ₂ _ (by simp [rv64SettledRootBlocks, hashPairBlock])) hmem
  obtain ⟨hevProg, hbp⟩ := hH.hashPair_inj
    (hQ₁ _ (by simp [rv64SettledRootBlocks, hashPair, hashPairBlock]))
    (hQ₂ _ (by simp [rv64SettledRootBlocks, hashPair, hashPairBlock])) hio
  obtain ⟨hprog, hev⟩ := hH.hashPair_inj
    (hQ₁ _ (by simp [rv64SettledRootBlocks, hashPairBlock]))
    (hQ₂ _ (by simp [rv64SettledRootBlocks, hashPairBlock])) hevProg
  obtain ⟨hm, hp⟩ := hH.hashPair_inj
    (hQ₁ _ (by simp [rv64SettledRootBlocks, hashPairBlock]))
    (hQ₂ _ (by simp [rv64SettledRootBlocks, hashPairBlock])) hbp
  obtain ⟨_, ha, m0, m1, m2, m3, m4, m5⟩ := block64_eq
    (hH _ _ (hQ₁ _ (by simp [rv64SettledRootBlocks])) (hQ₂ _ (by simp [rv64SettledRootBlocks])) hm)
  obtain ⟨_, _, p0, p1, p2, p3, p4, p5⟩ := block64_eq
    (hH _ _ (hQ₁ _ (by simp [rv64SettledRootBlocks])) (hQ₂ _ (by simp [rv64SettledRootBlocks])) hp)
  rcases m₁ with ⟨ma0, ma1, ma2, ma3, ma4, ma5⟩
  rcases m₂ with ⟨mb0, mb1, mb2, mb3, mb4, mb5⟩
  rcases p₁ with ⟨pa0, pa1, pa2, pa3, pa4, pa5⟩
  rcases p₂ with ⟨pb0, pb1, pb2, pb3, pb4, pb5⟩
  simp only at m0 m1 m2 m3 m4 m5 p0 p1 p2 p3 p4 p5
  subst m0 m1 m2 m3 m4 m5 p0 p1 p2 p3 p4 p5
  exact ⟨hpre, hpost, hprog, hev, ha, rfl, rfl⟩

/-- Located collision-or-injectivity of `rv64SettledRoot` over its 14 queried sponge blocks. -/
theorem rv64SettledRoot_inj {H : Sponge64}
    {pre₁ pre₂ post₁ post₂ prog₁ prog₂ ev₁ ev₂ : Hash256} {a₁ a₂ : BitVec 64}
    {m₁ m₂ p₁ p₂ : Hash384}
    (heq : rv64SettledRoot H pre₁ post₁ prog₁ ev₁ a₁ m₁ p₁ = rv64SettledRoot H pre₂ post₂ prog₂ ev₂ a₂ m₂ p₂) :
    (pre₁ = pre₂ ∧ post₁ = post₂ ∧ prog₁ = prog₂ ∧ ev₁ = ev₂ ∧ a₁ = a₂ ∧ m₁ = m₂ ∧ p₁ = p₂) ∨
    CollisionAmong H
      (· ∈ rv64SettledRootBlocks H pre₁ post₁ prog₁ ev₁ a₁ m₁ p₁ ++
           rv64SettledRootBlocks H pre₂ post₂ prog₂ ev₂ a₂ m₂ p₂) := by
  rcases collisionAmong_or_injOn H
      (· ∈ rv64SettledRootBlocks H pre₁ post₁ prog₁ ev₁ a₁ m₁ p₁ ++
           rv64SettledRootBlocks H pre₂ post₂ prog₂ ev₂ a₂ m₂ p₂) with hCol | hInj
  · exact Or.inr hCol
  · exact Or.inl (rv64SettledRoot_inj_on hInj
      (fun _ hb => List.mem_append_left _ hb)
      (fun _ hb => List.mem_append_right _ hb) heq)

/-! ### `SemDsl` Hardware Primitives & Ragged `RV64IM + GptCNode + Mmap` Regions -/

/-- Arithmetic right shift by `s` bits in `SemM`. -/
def sarW (a : W .u64) (s : UInt8) : SemM (W .u64) :=
  emitW .u64 (.shift a.id (.sar s))

/-- Full 128-bit unsigned 64×64 multiplication `(lo64, hi64)` (`SOp.mul`) in `SemM`. -/
def mulLoHiW (a b : W .u64) : SemM (W .u64 × W .u64) := fun _ => do
  let lo ← CertSP.emitOp (.mul a.id b.id) rfl
  return (⟨lo⟩, ⟨lo + 1⟩)

/-- 32-to-64 sign extension in 2 linear shift wires (`0` AND gates). -/
def sext32W (w : W .u64) : SemM (W .u64) := do
  let hi ← shlW w 32
  sarW hi 32

/-- 6-stage dynamic 64-bit left barrel shifter (`x <<< (sh &&& 63)`). -/
def sllVarW (x sh : W .u64) : SemM (W .u64) := do
  let b0 ← bit0W sh;              let t0 ← shlW x 1;   let s0 ← muxW b0 t0 x
  let q1 ← shrW sh 1; let b1 ← bit0W q1; let t1 ← shlW s0 2;  let s1 ← muxW b1 t1 s0
  let q2 ← shrW sh 2; let b2 ← bit0W q2; let t2 ← shlW s1 4;  let s2 ← muxW b2 t2 s1
  let q3 ← shrW sh 3; let b3 ← bit0W q3; let t3 ← shlW s2 8;  let s3 ← muxW b3 t3 s2
  let q4 ← shrW sh 4; let b4 ← bit0W q4; let t4 ← shlW s3 16; let s4 ← muxW b4 t4 s3
  let q5 ← shrW sh 5; let b5 ← bit0W q5; let t5 ← shlW s4 32; muxW b5 t5 s4

/-- 6-stage dynamic 64-bit logical right barrel shifter (`x >>> (sh &&& 63)`). -/
def srlVarW (x sh : W .u64) : SemM (W .u64) := do
  let b0 ← bit0W sh;              let t0 ← shrW x 1;   let s0 ← muxW b0 t0 x
  let q1 ← shrW sh 1; let b1 ← bit0W q1; let t1 ← shrW s0 2;  let s1 ← muxW b1 t1 s0
  let q2 ← shrW sh 2; let b2 ← bit0W q2; let t2 ← shrW s1 4;  let s2 ← muxW b2 t2 s1
  let q3 ← shrW sh 3; let b3 ← bit0W q3; let t3 ← shrW s2 8;  let s3 ← muxW b3 t3 s2
  let q4 ← shrW sh 4; let b4 ← bit0W q4; let t4 ← shrW s3 16; let s4 ← muxW b4 t4 s3
  let q5 ← shrW sh 5; let b5 ← bit0W q5; let t5 ← shrW s4 32; muxW b5 t5 s4

/-- 6-stage dynamic 64-bit arithmetic right barrel shifter (`x.sshiftRight (sh &&& 63)`). -/
def sraVarW (x sh : W .u64) : SemM (W .u64) := do
  let b0 ← bit0W sh;              let t0 ← sarW x 1;   let s0 ← muxW b0 t0 x
  let q1 ← shrW sh 1; let b1 ← bit0W q1; let t1 ← sarW s0 2;  let s1 ← muxW b1 t1 s0
  let q2 ← shrW sh 2; let b2 ← bit0W q2; let t2 ← sarW s1 4;  let s2 ← muxW b2 t2 s1
  let q3 ← shrW sh 3; let b3 ← bit0W q3; let t3 ← sarW s2 8;  let s3 ← muxW b3 t3 s2
  let q4 ← shrW sh 4; let b4 ← bit0W q4; let t4 ← sarW s3 16; let s4 ← muxW b4 t4 s3
  let q5 ← shrW sh 5; let b5 ← bit0W q5; let t5 ← sarW s4 32; muxW b5 t5 s4

/-- Dynamic `(1 <<< bits) - 1` bitmask in `SemM` (requires `bits < 64`). -/
def bitMaskVarW (bits : W .u64) : SemM (W .u64) := do
  let c64 ← constW 64#64
  requireLtW bits c64
  let one ← constW 1#64
  let p ← sllVarW one bits
  subW p one

/-- Zero-copy 64-bit word read from `arenaDataPtr` (`2` packed 64-bit words per cons cell). -/
def readArenaWord64W (arenaDataPtr wordIdx : W .u64) : SemM (W .u64) := do
  let halfIdx ← shrW wordIdx 1
  let cellPtr ← addW arenaDataPtr halfIdx
  let (w0, w1) ← consReadW cellPtr.toConsPtr
  let isOdd ← bit0W wordIdx
  muxW isOdd w1 w0

/-- Select 1 of 32 `RV64` registers (`[0#64, x1, ..., x31]`, `x0` hardwired `0#64`) by 5-bit `idx`. -/
def muxReg32W (z : W .u64) (regs31 : List (W .u64)) (idx : W .u64) : SemM (W .u64) := do
  let all32 : List (W .u64) := z :: (List.range 31).map (fun i => regs31.getD i z)
  let b0 ← bit0W idx
  let l1 ← (List.range 16).mapM fun i => muxW b0 (all32.getD (2 * i + 1) z) (all32.getD (2 * i) z)
  let s1 ← shrW idx 1; let b1 ← bit0W s1
  let l2 ← (List.range 8).mapM fun i => muxW b1 (l1.getD (2 * i + 1) z) (l1.getD (2 * i) z)
  let s2 ← shrW idx 2; let b2 ← bit0W s2
  let l3 ← (List.range 4).mapM fun i => muxW b2 (l2.getD (2 * i + 1) z) (l2.getD (2 * i) z)
  let s3 ← shrW idx 3; let b3 ← bit0W s3
  let l4 ← (List.range 2).mapM fun i => muxW b3 (l3.getD (2 * i + 1) z) (l3.getD (2 * i) z)
  let s4 ← shrW idx 4; let b4 ← bit0W s4
  muxW b4 (l4.getD 1 z) (l4.getD 0 z)

/-- Write `rdVal` to `rdIdx` across `x1..x31` (`x0` is never present in `regs31`, so writes to
`rdIdx = 0` are structurally a no-op!). On `isPortal`, also overwrites `x10 := pA0`, `x11 := pA1`. -/
def writebackRegs31W (regs31 : List (W .u64)) (z rdIdx rdVal : W .u64)
    (isPortal : W .mask) (pA0 pA1 : W .u64) : SemM (List (W .u64)) :=
  (List.range 31).mapM fun i => do
    let regNum := i + 1
    let rCur := regs31.getD i z
    let kW ← constW (BitVec.ofNat 64 regNum)
    let hit ← (rdIdx === kW)
    let afterRd ← muxW hit rdVal rCur
    if regNum == 10 then
      muxW isPortal pA0 afterRd
    else if regNum == 11 then
      muxW isPortal pA1 afterRd
    else
      return afterRd

/-- Wire tuple returned by `gptTranslateW` inside `SemM`. -/
structure GptResolvedW where
  backingKind : W .u64
  backingBase : W .u64
  backingMeta : W .u64
  wordIdx     : W .u64
  byteInWord  : W .u64

/-- **In-Circuit `seL4` Guarded Page Table Translator (`gptTranslateW`).**
Performs the path-compressed 2-level `GptCNode` walk in `SemM`:
1. Reads root `GptCNode` `(rg, rgBits, rrBits, rRights)` & `(leafTblPtr, numSlots, _, _)`;
2. Verifies `rgBits + rrBits ≤ 60`, checks `((vaddr >>> (64 - rgBits)) &&& bitMask(rgBits)) == rg`;
3. Indexes `slotIdx = (vaddr >>> (64 - (rgBits + rrBits))) &&& bitMask(rrBits)`, checks `slotIdx < numSlots`;
4. Reads leaf `GptCNode` at `leafTblPtr + 4 * slotIdx`, verifies `rgBits + rrBits + lgBits + lrBits == 64`
   and `3 ≤ lrBits`, checks `((vaddr >>> lrBits) &&& bitMask(lgBits)) == lg`;
5. Attenuates `effRights = rRights &&& lRights`, enforces `(effRights &&& reqRights) == reqRights`,
   backing capability confinement, and `wordIdx < backingNumWords`. -/
def gptTranslateW (gptRootPtr vaddr : W .u64) (reqRights : BitVec 64) : SemM GptResolvedW := do
  let z ← constW 0#64
  let c3 ← constW 3#64
  let c60 ← constW 60#64
  let c64 ← constW 64#64
  let reqW ← constW reqRights
  let (rGuard, rgBits, rrBits, rRights) ← hashReadW gptRootPtr.toHashPtr
  let p2 ← addKW gptRootPtr 2#64
  let (leafTblPtr, numSlots, _, _) ← hashReadW p2.toHashPtr
  let rTop ← (rgBits +w rrBits)
  requireLeW rTop c60
  let rGuardShift ← (c64 -w rgBits)
  let rGuardMask ← bitMaskVarW rgBits
  let vRg ← srlVarW vaddr rGuardShift
  let extRg ← (vRg &&w rGuardMask)
  requireEqW extRg rGuard
  let rRadixShift ← (c64 -w rTop)
  let rRadixMask ← bitMaskVarW rrBits
  let vRr ← srlVarW vaddr rRadixShift
  let slotIdx ← (vRr &&w rRadixMask)
  requireLtW slotIdx numSlots
  let slotOff ← shlW slotIdx 2
  let leafPtr ← (leafTblPtr +w slotOff)
  let (lGuard, lgBits, lrBits, lRights) ← hashReadW leafPtr.toHashPtr
  let lp2 ← addKW leafPtr 2#64
  let (bKind, bBase, bNumWords, bMeta) ← hashReadW lp2.toHashPtr
  requireLeW c3 lrBits
  requireLeW lrBits c60
  let rTopLg ← (rTop +w lgBits)
  let totalBits ← (rTopLg +w lrBits)
  requireEqW totalBits c64
  let lGuardMask ← bitMaskVarW lgBits
  let vLg ← srlVarW vaddr lrBits
  let extLg ← (vLg &&w lGuardMask)
  requireEqW extLg lGuard
  let effRights ← (rRights &&w lRights)
  let gotReq ← (effRights &&w reqW)
  requireEqW gotReq reqW
  -- Backing capability confinement (`0 = TwistRam`, `1 = MmapProofData`, `2 = SemanticPortal`):
  let isTwist ← (bKind === z)
  let k1 ← constW 1#64
  let k2 ← constW 2#64
  let isMmap ← (bKind === k1)
  let isPortal ← (bKind === k2)
  let isTwOrMm ← (isTwist ||w isMmap)
  let validKind ← (isTwOrMm ||w isPortal)
  requireW validKind
  let capInvW ← constW capInvoke
  let wrOrInvW ← constW (protWrite ||| capInvoke)
  let mapVerW ← constW mapVerifiedData
  let prtlReqW ← constW (protExec ||| capInvoke)
  let protWrW ← constW protWrite
  sem_when isTwist do
    let invBit ← (reqW &&w capInvW)
    requireEqW invBit z
  sem_when isMmap do
    let badBit ← (reqW &&w wrOrInvW)
    requireEqW badBit z
    let hasVer ← (effRights &&w mapVerW)
    requireEqW hasVer mapVerW
  sem_when isPortal do
    let wrBit ← (reqW &&w protWrW)
    requireEqW wrBit z
    let hasPrtl ← (reqW &&w prtlReqW)
    requireEqW hasPrtl prtlReqW
  let offMask ← bitMaskVarW lrBits
  let byteOff ← (vaddr &&w offMask)
  let wordIdx ← shrW byteOff 3
  let c7 ← constW 7#64
  let byteInWord ← (byteOff &&w c7)
  requireLtW wordIdx bNumWords
  return { backingKind := bKind, backingBase := bBase, backingMeta := bMeta, wordIdx, byteInWord }

/-- In-circuit salted 48-byte `DRGLINK/BUS/v1` `rv64BusCommit48` (`3` `hash8W` calls). -/
def rv64BusCommit48W (schemaW : W .u64)
    (p0 p1 p2 p3 s0 s1 s2 s3 : W .u64) :
    SemM (W .u64 × W .u64 × W .u64 × W .u64 × W .u64 × W .u64) := do
  let dA ← constW domDrgLinkA
  let dA1 ← constW (domDrgLinkA ^^^ 1#64)
  let dB ← constW domDrgLinkB
  let sixW ← constW 6#64
  let sh ← hash8W dA dB schemaW s0 s1 s2 s3 sixW
  let cLo ← hash8W sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 p0 p1 p2 p3
  let x0 ← (p0 ^w s0); let x1 ← (p1 ^w s1); let x2 ← (p2 ^w s2); let x3 ← (p3 ^w s3)
  let cHi ← hash8W dA1 schemaW x0 x1 x2 x3 cLo.1 cLo.2.1
  return (cLo.1, cLo.2.1, cLo.2.2.1, cLo.2.2.2, cHi.1, cHi.2.1)

/-- In-circuit `.zolean` `rv64PredExprHashDirect` (`14` `hash8W` calls). -/
def rv64PredExprHashW (constIdW w0 w1 w2 w3 : W .u64) :
    SemM (W .u64 × W .u64 × W .u64 × W .u64) := do
  let z ← constW 0#64
  let dLvl ← constW domLvlNode
  let dExp ← constW domExprNode
  let k3 ← constW 3#64; let k4 ← constW 4#64; let k5 ← constW 5#64; let k8 ← constW 8#64
  let lu ← hash8W dLvl k5 z z z z z z
  let hd ← hash8W dExp k3 constIdW z lu.1 lu.2.1 lu.2.2.1 lu.2.2.2
  let l0 ← hash8W dExp k8 w0 z z z z z
  let p0 ← hash8W hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 l0.1 l0.2.1 l0.2.2.1 l0.2.2.2
  let a0 ← hash8W dExp k4 p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 z z
  let l1 ← hash8W dExp k8 w1 z z z z z
  let p1 ← hash8W a0.1 a0.2.1 a0.2.2.1 a0.2.2.2 l1.1 l1.2.1 l1.2.2.1 l1.2.2.2
  let a1 ← hash8W dExp k4 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 z z
  let l2 ← hash8W dExp k8 w2 z z z z z
  let p2 ← hash8W a1.1 a1.2.1 a1.2.2.1 a1.2.2.2 l2.1 l2.2.1 l2.2.2.1 l2.2.2.2
  let a2 ← hash8W dExp k4 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 z z
  let l3 ← hash8W dExp k8 w3 z z z z z
  let p3 ← hash8W a2.1 a2.2.1 a2.2.2.1 a2.2.2.2 l3.1 l3.2.1 l3.2.2.1 l3.2.2.2
  hash8W dExp k4 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2 z z

/-! ### Ragged Per-Family `SemDsl` Regions (`R_2 .. R_7`, `R_1`, `R_0`) -/

/-- **`R_2`: `rv64_alu_bit_imm` (`AluBitImm` Ragged `SemDsl` Region, `cost = 1`).**
`arg0 = inst32`, `arg1 = pairPtr` holding `(rs1Val, rhsOrPc)` -> returns `rdVal`. -/
def rv64AluBitImmProg : SemM (W .u64) := do
  let inst ← arg0W
  let opPtr ← arg1W .consPtr
  requireZeroFieldW 32 32 inst
  let (rs1Val, rhsOrPc) ← consReadW opPtr
  let z ← constW 0#64; let one ← constW 1#64
  let op ← extractFieldW 0 7 inst
  let f3 ← extractFieldW 12 3 inst
  let f7 ← extractFieldW 25 7 inst
  let top6 ← extractFieldW 26 6 inst
  let immI ← do let s ← shlW inst 32; sarW s 52
  let maskU ← constW 0xFFFF_F000#64
  let rawU ← (inst &&w maskU)
  let immU ← sext32W rawU
  let m3f ← constW 0x3F#64; let m1f ← constW 0x1F#64; let m32 ← constW 0xFFFF_FFFF#64
  let sh6 ← (immI &&w m3f); let sh5 ← (immI &&w m1f); let rsh ← (rhsOrPc &&w m3f)
  sem_match_tag op with
  | 0x37#64 => return immU
  | 0x17#64 => addW rhsOrPc immU
  | 0x13#64 =>
    (sem_match_tag f3 with
    | 0#64 => addW rs1Val immI
    | 3#64 => do let c ← (rs1Val <w immI); muxW c one z
    | 4#64 => xorW rs1Val immI
    | 6#64 => orW rs1Val immI
    | 7#64 => andW rs1Val immI
    | 1#64 => do requireEqW top6 z; sllVarW rs1Val sh6
    | 5#64 =>
      (sem_match_tag top6 with
      | 0x00#64 => srlVarW rs1Val sh6
      | 0x10#64 => sraVarW rs1Val sh6))
  | 0x1B#64 =>
    (sem_match_tag f3 with
    | 0#64 => do let s ← addW rs1Val immI; sext32W s
    | 1#64 => do requireEqW f7 z; let l ← (rs1Val &&w m32); let s ← sllVarW l sh5; sext32W s
    | 5#64 =>
      (sem_match_tag f7 with
      | 0x00#64 => do let l ← (rs1Val &&w m32); let s ← srlVarW l sh5; sext32W s
      | 0x20#64 => do let sx ← sext32W rs1Val; sraVarW sx sh5))
  | 0x33#64 =>
    (sem_match_tag f3 with
    | 1#64 => do requireEqW f7 z; sllVarW rs1Val rsh
    | 3#64 => do requireEqW f7 z; let c ← (rs1Val <w rhsOrPc); muxW c one z
    | 4#64 => do requireEqW f7 z; xorW rs1Val rhsOrPc
    | 6#64 => do requireEqW f7 z; orW rs1Val rhsOrPc
    | 7#64 => do requireEqW f7 z; andW rs1Val rhsOrPc
    | 5#64 =>
      (sem_match_tag f7 with
      | 0x00#64 => srlVarW rs1Val rsh
      | 0x20#64 => sraVarW rs1Val rsh))

/-- **`R_3`: `rv64_add_sub_branch` (`AddSubBranch` Ragged `SemDsl` Region, `cost = 1`).**
`arg0 = inst32`, `arg1 = quadPtr` holding `(rs1Val, rs2Val, pc, 0)` -> returns `consAllocW rdVal nextPc`. -/
def rv64AddSubBranchProg : SemM (W .consPtr) := do
  let inst ← arg0W
  let qPtr ← arg1W .hashPtr
  requireZeroFieldW 32 32 inst
  let (rs1Val, rs2Val, pc, _) ← hashReadW qPtr
  let z ← constW 0#64; let one ← constW 1#64
  let pc4 ← addKW pc 4#64
  let signBit ← constW 0x8000_0000_0000_0000#64
  let sA ← (rs1Val ^w signBit); let sB ← (rs2Val ^w signBit)
  let sltMask ← (sA <w sB)
  let op ← extractFieldW 0 7 inst
  let f3 ← extractFieldW 12 3 inst
  let f7 ← extractFieldW 25 7 inst
  let (rdVal, nextPc) ← (sem_match_tag op with
  | 0x33#64 =>
    (sem_match_tag f3 with
    | 0#64 =>
      (sem_match_tag f7 with
      | 0x00#64 => do let v ← addW rs1Val rs2Val; return (v, pc4)
      | 0x20#64 => do let v ← subW rs1Val rs2Val; return (v, pc4))
    | 2#64 => do requireEqW f7 z; let v ← muxW sltMask one z; return (v, pc4))
  | 0x3B#64 => do
    requireEqW f3 z
    (sem_match_tag f7 with
    | 0x00#64 => do let s ← addW rs1Val rs2Val; let v ← sext32W s; return (v, pc4)
    | 0x20#64 => do let s ← subW rs1Val rs2Val; let v ← sext32W s; return (v, pc4))
  | 0x63#64 => do
    let b12 ← extractFieldW 31 1 inst; let b11 ← extractFieldW 7 1 inst
    let b10_5 ← extractFieldW 25 6 inst; let b4_1 ← extractFieldW 8 4 inst
    let s12 ← shlW b12 12; let s11 ← shlW b11 11; let s5 ← shlW b10_5 5; let s1 ← shlW b4_1 1
    let o1 ← (s12 ||w s11); let o2 ← (o1 ||w s5); let rawB ← (o2 ||w s1)
    let shB ← shlW rawB 51; let immB ← sarW shB 51
    let target ← addW pc immB
    let taken ← (sem_match_tag f3 with
    | 0#64 => (rs1Val === rs2Val)
    | 1#64 => do let eq ← (rs1Val === rs2Val); ~w eq
    | 4#64 => return sltMask
    | 5#64 => ~w sltMask
    | 6#64 => (rs1Val <w rs2Val)
    | 7#64 => (rs2Val <=w rs1Val))
    let npc ← muxW taken target pc4
    return (z, npc)
  | 0x6F#64 => do
    let j20 ← extractFieldW 31 1 inst; let j19_12 ← extractFieldW 12 8 inst
    let j11 ← extractFieldW 20 1 inst; let j10_1 ← extractFieldW 21 10 inst
    let s20 ← shlW j20 20; let s12 ← shlW j19_12 12; let s11 ← shlW j11 11; let s1 ← shlW j10_1 1
    let o1 ← (s20 ||w s12); let o2 ← (o1 ||w s11); let rawJ ← (o2 ||w s1)
    let shJ ← shlW rawJ 43; let immJ ← sarW shJ 43
    let npc ← addW pc immJ
    return (pc4, npc)
  | 0x67#64 => do
    requireEqW f3 z
    let immI ← do let s ← shlW inst 32; sarW s 52
    let sum ← addW rs1Val immI
    let clr ← constW (~~~1#64)
    let npc ← (sum &&w clr)
    return (pc4, npc))
  consAllocW rdVal nextPc

/-- **`R_4`: `rv64_mul_div` (`MulDiv` Ragged `SemDsl` Region, `cost = 1`).**
Uses native `64×64 → 128` `mulLoHiW` (`IntMulCo`):
- `MUL`, `MULHU`, `MULW`: direct 128-bit product `(lo, hi)`;
- `DIVU`, `REMU`: 1-witness `(qWit, rWit)` check `b * qWit + rWit == a ∧ rWit < b` (with 128-bit
  overflow & addition-carry guards `prodHi == 0 ∧ prodLo ≤ a`, and RISC-V `b == 0` spec). -/
def rv64MulDivProg : SemM (W .u64) := do
  let inst ← arg0W
  let qPtr ← arg1W .hashPtr
  requireZeroFieldW 32 32 inst
  let (a, b, qWit, rWit) ← hashReadW qPtr
  let z ← constW 0#64
  let one ← constW 1#64
  let all1 ← constW (BitVec.allOnes 64)
  let op ← extractFieldW 0 7 inst
  let f3 ← extractFieldW 12 3 inst
  let f7 ← extractFieldW 25 7 inst
  requireEqW f7 one
  let isDivOrRem ← do
    let c5 ← constW 5#64; let c7 ← constW 7#64
    let d5 ← (f3 === c5); let d7 ← (f3 === c7)
    (d5 ||w d7)
  let mulRhs ← muxW isDivOrRem qWit b
  let (prodLo, prodHi) ← mulLoHiW (← muxW isDivOrRem b a) mulRhs
  sem_match_tag op with
  | 0x33#64 =>
    (sem_match_tag f3 with
    | 0#64 => return prodLo
    | 3#64 => return prodHi
    | 5#64 => do
      let bZero ← (b === z)
      sem_if bZero then do
        requireEqW qWit all1
        requireEqW rWit a
        return all1
      else do
        requireEqW prodHi z
        requireLtW rWit b
        requireLeW prodLo a
        let sum ← (prodLo +w rWit)
        requireEqW sum a
        return qWit
    | 7#64 => do
      let bZero ← (b === z)
      sem_if bZero then do
        requireEqW qWit all1
        requireEqW rWit a
        return a
      else do
        requireEqW prodHi z
        requireLtW rWit b
        requireLeW prodLo a
        let sum ← (prodLo +w rWit)
        requireEqW sum a
        return rWit)
  | 0x3B#64 => do
    requireEqW f3 z
    sext32W prodLo

/-- **`R_5`: `rv64_gpt_load_store` (`GptLoadStore` Ragged `SemDsl` Region, `cost = 1`).**
Resolves `vaddr` through `gptTranslateW` and unifies:
- `FrameBacking.mutableTwistRam`: updates rolling `TurboShake12` `RamEvent` digest `evAcc'`;
- `FrameBacking.mmapVerifiedProofData`: zero-copy `readArenaWord64W` load (`0` Twist RAM events!). -/
def rv64GptLoadStoreProg : SemM (W .consPtr) := do
  let inst ← arg0W
  let qPtr ← arg1W .hashPtr
  requireZeroFieldW 32 32 inst
  let (rs1Val, rs2Val, gptRootPtr, ctxPair) ← hashReadW qPtr
  let (evAccPtr, twistOldWord) ← consReadW ctxPair.toConsPtr
  let (ev0, ev1, ev2, ev3) ← hashReadW evAccPtr.toHashPtr
  let z ← constW 0#64; let one ← constW 1#64; let c3 ← constW 3#64
  let op ← extractFieldW 0 7 inst
  let f3 ← extractFieldW 12 3 inst
  let m32 ← constW 0xFFFF_FFFF#64; let m8 ← constW 0xFF#64
  sem_match_tag op with
  | 0x03#64 => do
    let immI ← do let s ← shlW inst 32; sarW s 52
    let vaddr ← (rs1Val +w immI)
    let res ← gptTranslateW gptRootPtr vaddr protRead
    let isTwist ← (res.backingKind === z)
    let isMmap ← (res.backingKind === one)
    requireW (← (isTwist ||w isMmap))
    let mmapW ← sem_if isMmap then readArenaWord64W res.backingBase res.wordIdx else return z
    let w64 ← muxW isTwist twistOldWord mmapW
    let shBits ← shlW res.byteInWord 3
    let shifted ← srlVarW w64 shBits
    let rdVal ← (sem_match_tag f3 with
    | 3#64 => do requireEqW res.byteInWord z; return w64
    | 2#64 => do let a ← (res.byteInWord &&w c3); requireEqW a z; sext32W shifted
    | 6#64 => do let a ← (res.byteInWord &&w c3); requireEqW a z; (shifted &&w m32)
    | 4#64 => (shifted &&w m8))
    let newEvPtr ← sem_if isTwist then do
      let cellIdx ← (res.backingBase +w res.wordIdx)
      let addr8 ← shlW cellIdx 3
      let ev' ← hash8W ev0 ev1 ev2 ev3 one z addr8 w64
      let p ← hashAllocW ev'.1 ev'.2.1 ev'.2.2.1 ev'.2.2.2
      return (⟨p.id⟩ : W .u64)
    else
      return evAccPtr
    consAllocW rdVal newEvPtr
  | 0x23#64 => do
    let hi7 ← extractFieldW 25 7 inst; let lo5 ← extractFieldW 7 5 inst
    let sh7 ← shlW hi7 5; let rawS ← (sh7 ||w lo5)
    let s52 ← shlW rawS 52; let immS ← sarW s52 52
    let vaddr ← (rs1Val +w immS)
    let res ← gptTranslateW gptRootPtr vaddr (protRead ||| protWrite)
    requireEqW res.backingKind z
    let shBits ← shlW res.byteInWord 3
    let cellIdx ← (res.backingBase +w res.wordIdx)
    let addr8 ← shlW cellIdx 3
    -- Subword stores (`SW`/`SB`) authenticate `twistOldWord` via a Twist read event first:
    let isSub ← do let e3 ← (f3 === c3); ~w e3
    let midEv ← sem_if isSub then
      hash8W ev0 ev1 ev2 ev3 one z addr8 twistOldWord
    else
      return (ev0, ev1, ev2, ev3)
    let newW ← (sem_match_tag f3 with
    | 3#64 => do requireEqW res.byteInWord z; return rs2Val
    | 2#64 => do
      let a ← (res.byteInWord &&w c3); requireEqW a z
      let msk ← sllVarW m32 shBits; let nmsk ← ~w msk
      let v32 ← (rs2Val &&w m32); let vsh ← sllVarW v32 shBits
      let kept ← (twistOldWord &&w nmsk)
      (kept ||w vsh)
    | 0#64 => do
      let msk ← sllVarW m8 shBits; let nmsk ← ~w msk
      let v8 ← (rs2Val &&w m8); let vsh ← sllVarW v8 shBits
      let kept ← (twistOldWord &&w nmsk)
      (kept ||w vsh))
    let ev' ← hash8W midEv.1 midEv.2.1 midEv.2.2.1 midEv.2.2.2 one one addr8 newW
    let p ← hashAllocW ev'.1 ev'.2.1 ev'.2.2.1 ev'.2.2.2
    consAllocW z ⟨p.id⟩

/-- **`R_7`: `rv64_portal_accel` (Native `SemDsl` Semantic Portal Accelerator, `cost = 1`).**
Executes `evalNativePortal` in 1 native `SemDsl` activation (`1` 128-bit `mulLoHiW` + `1` `hash8W`). -/
def rv64PortalAccelProg : SemM (W .consPtr) := do
  let portalId ← arg0W
  let argsPtr ← arg1W .consPtr
  let (a0, a1) ← consReadW argsPtr
  let (prodLo, prodHi) ← mulLoHiW a0 a1
  let domW ← constW domRv64Portal
  let z ← constW 0#64; let one ← constW 1#64
  let d ← hash8W domW portalId a0 a1 prodLo prodHi z one
  let r0 ← (d.1 ^w prodLo)
  let r1 ← (d.2.1 ^w prodHi)
  consAllocW r0 r1

/-- **`R_6`: `rv64_portal_call` (`PortalCall` Ragged `SemDsl` Region, `cost = 2`).**
Resolves `targetVaddr` through `gptTranslateW` requiring `PROT_EXEC | CAP_INVOKE`, invokes `R_7`,
and authenticates the portal call against the leaf's 48-byte `DRGLINK/BUS/v1` `busPortCommit48`! -/
def rv64PortalCallProg : SemM (W .consPtr) := do
  let targetVaddr ← arg0W
  let qPtr ← arg1W .hashPtr
  let (a0, a1, gptRootPtr, _) ← hashReadW qPtr
  let z ← constW 0#64; let k2 ← constW 2#64; let r7Id ← constW 7#64
  let res ← gptTranslateW gptRootPtr targetVaddr (protExec ||| capInvoke)
  requireEqW res.backingKind k2
  requireEqW res.byteInWord z
  let argsPtr ← consAllocW a0 a1
  let outPtr ← callW r7Id res.backingBase ⟨argsPtr.id⟩
  let (retA0, retA1) ← consReadW outPtr.toConsPtr
  -- Authenticate portal `(portalId, a0, a1, retA0, retA1)` against leaf's 48B `DRGLINK/BUS/v1` port:
  let m0 := res.backingMeta
  let (schemaW, bc0, bc1, bc2) ← hashReadW m0.toHashPtr
  let m2 ← addKW m0 2#64
  let (bc3, bc4, bc5, _) ← hashReadW m2.toHashPtr
  let m4 ← addKW m0 4#64
  let (s0, s1, s2, s3) ← hashReadW m4.toHashPtr
  let domW ← constW domRv64Portal; let twoW ← constW 2#64
  let pay ← hash8W domW res.backingBase a0 a1 retA0 retA1 z twoW
  let gotC48 ← rv64BusCommit48W schemaW pay.1 pay.2.1 pay.2.2.1 pay.2.2.2 s0 s1 s2 s3
  requireEqW gotC48.1 bc0; requireEqW gotC48.2.1 bc1; requireEqW gotC48.2.2.1 bc2
  requireEqW gotC48.2.2.2.1 bc3; requireEqW gotC48.2.2.2.2.1 bc4; requireEqW gotC48.2.2.2.2.2 bc5
  return outPtr.toConsPtr

/-- **`R_1`: `rv64_step` (Cycle Stepper Carrying 31 Native 64-Bit Registers `x1..x31` + `pc`, `cost = 2`).**
`x0` is hardwired `0#64`; `x1..x31` are carried natively across `AdjacentLinkCo` `callNextW`. -/
def rv64StepProg : SemM (W .consPtr) := do
  let pc ← arg0W
  let tapePtr ← arg1W
  let regs31 ← (List.range 31).mapM fun i => carryInW i
  let gptRootPtr ← carryInW 31
  let evAccPtr ← carryInW 32
  let z ← constW 0#64; let one ← constW 1#64; let c3 ← constW 3#64; let c4 ← constW 4#64
  -- 1. Instruction fetch via `GptCNode` (`PROT_EXEC`, 4-byte aligned `pc`):
  let pcLow2 ← (pc &&w c3)
  requireEqW pcLow2 z
  let fRes ← gptTranslateW gptRootPtr pc protExec
  requireEqW fRes.backingKind one
  let code64 ← readArenaWord64W fRes.backingBase fRes.wordIdx
  let hiHalf ← (pc &&w c4)
  let isHiHalf ← neZeroW hiHalf
  let lo32 ← extractFieldW 0 32 code64
  let hi32 ← shrW code64 32
  let inst ← muxW isHiHalf hi32 lo32
  -- 2. Decode registers & read `[0#64, x1..x31]` (`x0` hardwired `0#64`):
  let op ← extractFieldW 0 7 inst
  let rdIdx ← extractFieldW 7 5 inst
  let f3 ← extractFieldW 12 3 inst
  let rs1Idx ← extractFieldW 15 5 inst
  let rs2Idx ← extractFieldW 20 5 inst
  let f7 ← extractFieldW 25 7 inst
  let rs1Val ← muxReg32W z regs31 rs1Idx
  let rs2Val ← muxReg32W z regs31 rs2Idx
  let x10 := regs31.getD 9 z
  let x11 := regs31.getD 10 z
  let x17 := regs31.getD 16 z
  let (hint0, hint1, nextTapePtr, isPortalJalrFlag) ← hashReadW tapePtr.toHashPtr
  -- 3. Exhaustive 6-way instruction family classification:
  let ecallK ← constW 0x0000_0073#64; let c93 ← constW 93#64
  let isEcall ← (inst === ecallK)
  let a7Zero ← (x17 === z); let a7Exit ← (x17 === c93)
  let isExitA7 ← (a7Zero ||w a7Exit)
  let isHalt ← (isEcall &&w isExitA7)
  let notExit ← ~w isExitA7
  let isEcallPortal ← (isEcall &&w notExit)
  let opJalr ← (op === (← constW 0x67#64))
  let pFlagMask ← bit0W isPortalJalrFlag
  let isJalrPortal ← (opJalr &&w pFlagMask)
  let isPortal ← (isEcallPortal ||w isJalrPortal)
  let notPFlag ← ~w pFlagMask
  let isNormalJalr ← (opJalr &&w notPFlag)
  let opLoad ← (op === (← constW 0x03#64)); let opStore ← (op === (← constW 0x23#64))
  let isMem ← (opLoad ||w opStore)
  let op33 ← (op === (← constW 0x33#64)); let op3B ← (op === (← constW 0x3B#64))
  let f7Mul ← (f7 === one)
  let isMulDiv ← ((← (op33 ||w op3B)) &&w f7Mul)
  let notMul ← ~w f7Mul
  let f3Zero ← (f3 === z); let f3Two ← (f3 === (← constW 2#64))
  let f3ZeroOrTwo ← (f3Zero ||w f3Two)
  let is33AddSub ← (op33 &&w (← (notMul &&w f3ZeroOrTwo)))
  let is3BAddSub ← (op3B &&w (← (notMul &&w f3Zero)))
  let opBr ← (op === (← constW 0x63#64)); let opJal ← (op === (← constW 0x6F#64))
  let ab1 ← (is33AddSub ||w is3BAddSub)
  let ab2 ← (ab1 ||w opBr)
  let ab3 ← (ab2 ||w opJal)
  let isAddBr ← (ab3 ||w isNormalJalr)
  let opImm ← (op === (← constW 0x13#64)); let opImmW ← (op === (← constW 0x1B#64))
  let opLui ← (op === (← constW 0x37#64)); let opAuipc ← (op === (← constW 0x17#64))
  let notAddSubF3 ← ~w f3ZeroOrTwo
  let is33Alu ← (op33 &&w (← (notMul &&w notAddSubF3)))
  let al1 ← (opImm ||w opImmW)
  let al2 ← (al1 ||w opLui)
  let al3 ← (al2 ||w opAuipc)
  let isAlu ← (al3 ||w is33Alu)
  let ac1 ← (isHalt ||w isAlu)
  let ac2 ← (ac1 ||w isAddBr)
  let ac3 ← (ac2 ||w isMulDiv)
  let ac4 ← (ac3 ||w isMem)
  let anyClass ← (ac4 ||w isPortal)
  requireW anyClass
  -- 4. Guarded ragged dispatch (`0` activations on untaken family regions!):
  let pc4 ← addKW pc 4#64
  let aluRes ← sem_if isAlu then do
    let rhs ← muxW opAuipc pc rs2Val
    let p ← consAllocW rs1Val rhs
    callW (← constW 2#64) inst ⟨p.id⟩
  else return z
  let (addBrVal, addBrPc) ← sem_if isAddBr then do
    let q ← hashAllocW rs1Val rs2Val pc z
    let outP ← callW (← constW 3#64) inst ⟨q.id⟩
    consReadW outP.toConsPtr
  else return (z, pc4)
  let mulRes ← sem_if isMulDiv then do
    let q ← hashAllocW rs1Val rs2Val hint0 hint1
    callW (← constW 4#64) inst ⟨q.id⟩
  else return z
  let (memVal, memEvPtr) ← sem_if isMem then do
    let ctxPair ← consAllocW evAccPtr hint0
    let q ← hashAllocW rs1Val rs2Val gptRootPtr ⟨ctxPair.id⟩
    let outP ← callW (← constW 5#64) inst ⟨q.id⟩
    consReadW outP.toConsPtr
  else return (z, evAccPtr)
  let (prtlA0, prtlA1) ← sem_if isPortal then do
    let immI ← do let s ← shlW inst 32; sarW s 52
    let jTgt ← ((← addW rs1Val immI) &&w (← constW (~~~1#64)))
    let tgt ← muxW isEcallPortal x17 jTgt
    let q ← hashAllocW x10 x11 gptRootPtr z
    let outP ← callW (← constW 6#64) tgt ⟨q.id⟩
    consReadW outP.toConsPtr
  else return (z, z)
  -- Verify `isNormalJalr` cannot silently skip a portal target (`backingKind != 2` checked by next fetch `backingKind == 1`!):
  let v1 ← muxW isAlu aluRes z
  let v2 ← muxW isAddBr addBrVal v1
  let v3 ← muxW isMulDiv mulRes v2
  let v4 ← muxW isMem memVal v3
  let rdVal ← muxW isJalrPortal pc4 v4
  let noRd1 ← (isEcallPortal ||w opStore)
  let noRd ← (noRd1 ||w opBr)
  let effRd ← muxW noRd z rdIdx
  let nextPc ← muxW isAddBr addBrPc pc4
  let nextEvPtr ← muxW isMem memEvPtr evAccPtr
  let nextRegs31 ← writebackRegs31W regs31 z effRd rdVal isPortal prtlA0 prtlA1
  sem_if isHalt then
    consAllocW x10 evAccPtr
  else do
    let hasNext ← neZeroW nextTapePtr
    requireW hasNext
    let r ← callNextW one nextPc nextTapePtr (nextRegs31 ++ [gptRootPtr, nextEvPtr])
    return r.toConsPtr

/-- **`R_9`: `rv64_gpt_code_hash` (`cost = 1`, `ncarry = 6`):**
Hashes every GPT leaf descriptor (`mode = 0`) and every ELF text code word pair (`mode = 1`),
binding guest code and guarded address space into `rv64SettledRoot` (`REVIEW_05 #6`). -/
def rv64GptCodeHashProg : SemM (W .hashPtr) := do
  let idx ← arg0W
  let endIdx ← arg1W
  let mode ← carryInW 0
  let basePtr ← carryInW 1
  let a0 ← carryInW 2; let a1 ← carryInW 3; let a2 ← carryInW 4; let a3 ← carryInW 5
  let z ← constW 0#64; let one ← constW 1#64; let selfId ← constW 9#64
  let more ← ltW idx endIdx
  sem_if more then do
    let isCode ← neZeroW mode
    let nextH ← sem_if isCode then do
      let p ← (basePtr +w idx)
      let (cw0, cw1) ← consReadW p.toConsPtr
      hash8W a0 a1 a2 a3 cw0 cw1 idx one
    else do
      let lp ← (basePtr +w (← shlW idx 2))
      let (g, gb, rb, rts) ← hashReadW lp.toHashPtr
      let (kind, dPtr, nW, _) ← hashReadW (← addKW lp 2#64).toHashPtr
      let backingId ← muxW (← eqW kind one) z dPtr
      let h1 ← hash8W a0 a1 a2 a3 g gb rb rts
      hash8W h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 kind nW idx backingId
    let nextIdx ← addKW idx 1#64
    let r ← callW selfId nextIdx endIdx [mode, basePtr, nextH.1, nextH.2.1, nextH.2.2.1, nextH.2.2.2]
    return r.toHashPtr
  else
    hashAllocW a0 a1 a2 a3

/-- **`R_0`: `rv64_boot_entry` (Boot Authenticator & `DRGLINK/BUS/v1` `settled_root` Pin, `cost = 3`).**
1. Authenticates the 8-word `MmapVerifiedProofData` object (`mNumW == 8`, `#11`) against `DRGLINK/BUS/v1`;
2. Computes canonical `programGptDigest` over boot regs, all GPT slots, and all ELF text words (`R_9`, `#6`);
3. Anchors `R_1` (`rv64_step`) at physical row `0` via `callRow0W 1` and binds everything in `settled_root`. -/
def rv64BootEntryProg : SemM (W .hashPtr) := do
  let cfgPtr ← arg0W
  let initA0 ← arg1W
  let z ← constW 0#64; let one ← constW 1#64
  let (initPc, gptRootPtr, mmapSlotIdx, initTapePtr) ← hashReadW cfgPtr.toHashPtr
  let preMem ← hashReadW (← addKW cfgPtr 2#64).toHashPtr
  let postMem ← hashReadW (← addKW cfgPtr 4#64).toHashPtr
  let (initSp, initA1, initA2, initA3) ← hashReadW (← addKW cfgPtr 6#64).toHashPtr
  let (initA7, portalMetaPtr) ← consReadW (← addKW cfgPtr 8#64).toConsPtr
  -- 1. Authenticate GPT root + `MmapVerifiedProofData` slot (`mNumW == 8`, `#11`) against 48B `DRGLINK/BUS/v1`:
  let (rG, rGB, rRB, rRts) ← hashReadW gptRootPtr.toHashPtr
  let gp2 ← addKW gptRootPtr 2#64
  let (leafTblPtr, numSlots, _, _) ← hashReadW gp2.toHashPtr
  requireLtW one numSlots
  requireLtW mmapSlotIdx numSlots
  let mLeafPtr ← (leafTblPtr +w (← shlW mmapSlotIdx 2))
  let (_, _, _, mRights) ← hashReadW mLeafPtr.toHashPtr
  let (mKind, mDataPtr, mNumW, mMetaPtr) ← hashReadW (← addKW mLeafPtr 2#64).toHashPtr
  requireEqW mKind one
  requireEqW mNumW (← constW 8#64)
  requireEqW (← (mRights &&w (← constW protWrite))) z
  let loQ ← hashReadW mDataPtr.toHashPtr
  let hiQ ← hashReadW (← addKW mDataPtr 2#64).toHashPtr
  let dLo ← hash8W loQ.1 loQ.2.1 loQ.2.2.1 loQ.2.2.2 hiQ.1 hiQ.2.1 hiQ.2.2.1 hiQ.2.2.2
  let _dHi ← hash8W (← constW domRv64MmapHi) mNumW
    (← (loQ.1 ^w hiQ.1)) (← (loQ.2.1 ^w hiQ.2.1))
    (← (loQ.2.2.1 ^w hiQ.2.2.1)) (← (loQ.2.2.2 ^w hiQ.2.2.2)) dLo.1 dLo.2.1
  let (mSchema, mb0, mb1, mb2) ← hashReadW mMetaPtr.toHashPtr
  let (mb3, mb4, mb5, mConstId) ← hashReadW (← addKW mMetaPtr 2#64).toHashPtr
  let (ms0, ms1, ms2, ms3) ← hashReadW (← addKW mMetaPtr 4#64).toHashPtr
  let eh ← rv64PredExprHashW mConstId dLo.1 dLo.2.1 dLo.2.2.1 dLo.2.2.2
  let gotMc ← rv64BusCommit48W mSchema eh.1 eh.2.1 eh.2.2.1 eh.2.2.2 ms0 ms1 ms2 ms3
  requireEqW gotMc.1 mb0; requireEqW gotMc.2.1 mb1; requireEqW gotMc.2.2.1 mb2
  requireEqW gotMc.2.2.2.1 mb3; requireEqW gotMc.2.2.2.2.1 mb4; requireEqW gotMc.2.2.2.2.2 mb5
  -- 1b. Hash boot config + all GPT leaves + all slot-1 ELF text words via `R_9` (`#6`):
  let b1 ← hash8W (← constW domRv64Prog) rG rGB rRB rRts numSlots initPc initSp
  let b2 ← hash8W b1.1 b1.2.1 b1.2.2.1 b1.2.2.2 initA1 initA2 initA3 initA7
  let r9Id ← constW 9#64
  let gptAccPtr ← callW r9Id z numSlots [z, leafTblPtr, b2.1, b2.2.1, b2.2.2.1, b2.2.2.2]
  let (ga0, ga1, ga2, ga3) ← hashReadW gptAccPtr.toHashPtr
  let (tKind, tDataPtr, tNumW, _) ← hashReadW (← addKW leafTblPtr 6#64).toHashPtr
  requireEqW tKind one
  let tPairs ← shrW (← addKW tNumW 1#64) 1
  let progDigPtr ← callW r9Id z tPairs [one, tDataPtr, ga0, ga1, ga2, ga3]
  let progDig ← hashReadW progDigPtr.toHashPtr
  -- 2. Read `portalBusCommit48` (`0` if unused, or verified by `R_6` when invoked) and launch `R_1`:
  let (_, pb0, pb1, pb2) ← hashReadW portalMetaPtr.toHashPtr
  let (pb3, pb4, pb5, _) ← hashReadW (← addKW portalMetaPtr 2#64).toHashPtr
  let initEvPtr ← hashAllocW (← constW domRv64RamEv) initPc initA0 z
  let initRegs31 : List (W .u64) := (List.range 31).map fun i =>
    let r := i + 1
    if r == 2 then initSp
    else if r == 10 then initA0
    else if r == 11 then initA1
    else if r == 12 then initA2
    else if r == 13 then initA3
    else if r == 17 then initA7
    else z
  let finPair ← callRow0W 1 initPc initTapePtr (initRegs31 ++ [gptRootPtr, ⟨initEvPtr.id⟩])
  let (finalA0, finEvPtr) ← consReadW finPair.toConsPtr
  let finEv ← hashReadW finEvPtr.toHashPtr
  -- 3. Compute & allocate `rv64SettledRoot`:
  let memH ← hash8W preMem.1 preMem.2.1 preMem.2.2.1 preMem.2.2.2 postMem.1 postMem.2.1 postMem.2.2.1 postMem.2.2.2
  let dSt ← constW domRv64Settled; let dSt1 ← constW (domRv64Settled ^^^ 1#64)
  let mBus ← hash8W dSt finalA0 mb0 mb1 mb2 mb3 mb4 mb5
  let evMix ← (finEv.1 ^w finEv.2.1)
  let pBus ← hash8W dSt1 evMix pb0 pb1 pb2 pb3 pb4 pb5
  let bpH ← hash8W mBus.1 mBus.2.1 mBus.2.2.1 mBus.2.2.2 pBus.1 pBus.2.1 pBus.2.2.1 pBus.2.2.2
  let evProgH ← hash8W progDig.1 progDig.2.1 progDig.2.2.1 progDig.2.2.2 finEv.1 finEv.2.1 finEv.2.2.1 finEv.2.2.2
  let ioH ← hash8W evProgH.1 evProgH.2.1 evProgH.2.2.1 evProgH.2.2.2 bpH.1 bpH.2.1 bpH.2.2.1 bpH.2.2.2
  let stH ← hash8W memH.1 memH.2.1 memH.2.2.1 memH.2.2.2 ioH.1 ioH.2.1 ioH.2.2.1 ioH.2.2.2
  hashAllocW stH.1 stH.2.1 stH.2.2.1 stH.2.2.2

/-! ## 4. Static Basic-Block Lifter (`liftRv64BasicBlockToSemDsl`) — Zero Fetch/Decode Tax! -/

/-- Straight-line `RV64IM` basic-block AST supported by `liftRv64BasicBlockToSemDsl`. -/
inductive Rv64BbInst where
  | addi  (rd rs1 : Nat) (imm : BitVec 64)
  | addiw (rd rs1 : Nat) (imm : BitVec 64)
  | xori  (rd rs1 : Nat) (imm : BitVec 64)
  | andi  (rd rs1 : Nat) (imm : BitVec 64)
  | slli  (rd rs1 : Nat) (sh  : UInt8)
  | srli  (rd rs1 : Nat) (sh  : UInt8)
  | add   (rd rs1 rs2 : Nat)
  | sub   (rd rs1 rs2 : Nat)
  | addw  (rd rs1 rs2 : Nat)
  | mul   (rd rs1 rs2 : Nat)
  deriving DecidableEq, Repr

/-- Pure single-instruction reference step on `(regs, pc)` matching `rv64Step` arithmetic semantics. -/
def evalBbInst (ins : Rv64BbInst) (regs : Rv64Regs) (pc : BitVec 64) : Rv64Regs × BitVec 64 :=
  let v := match ins with
    | .addi  _ s1 imm => readReg regs s1 + imm
    | .addiw _ s1 imm => sext32 (readReg regs s1 + imm)
    | .xori  _ s1 imm => readReg regs s1 ^^^ imm
    | .andi  _ s1 imm => readReg regs s1 &&& imm
    | .slli  _ s1 sh  => readReg regs s1 <<< sh.toNat
    | .srli  _ s1 sh  => readReg regs s1 >>> sh.toNat
    | .add   _ s1 s2  => readReg regs s1 + readReg regs s2
    | .sub   _ s1 s2  => readReg regs s1 - readReg regs s2
    | .addw  _ s1 s2  => sext32 (readReg regs s1 + readReg regs s2)
    | .mul   _ s1 s2  => readReg regs s1 * readReg regs s2
  let rd := match ins with
    | .addi d _ _ | .addiw d _ _ | .xori d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _
    | .add d _ _ | .sub d _ _ | .addw d _ _ | .mul d _ _ => d
  (writeReg regs rd v, pc + 4#64)

/-- Step-by-step reference execution across a straight-line basic block `bb`. -/
def evalBbSteps : List Rv64BbInst → Rv64Regs → BitVec 64 → Rv64Regs × BitVec 64
  | [], regs, pc => (regs, pc)
  | ins :: rest, regs, pc =>
    let (regs', pc') := evalBbInst ins regs pc
    evalBbSteps rest regs' pc'

/-- Read symbolic wire for register `r` (`x0` statically elided to `zW`). -/
def readSymReg (zW : W .u64) (symRegs : Nat → W .u64) (r : Nat) : W .u64 :=
  if r % 32 == 0 then zW else symRegs (r % 32)

/-- Update symbolic wire map for destination `rd` (writes to `x0` statically elided!). -/
def writeSymReg (zW : W .u64) (symRegs : Nat → W .u64) (rd : Nat) (valW : W .u64) : Nat → W .u64 :=
  fun r =>
    if r % 32 == 0 then zW
    else if r % 32 == rd % 32 then valW
    else symRegs (r % 32)

/-- Low 64 bits of unsigned 64×64 multiplication (`SOp.mul`) in `SemM`. -/
def mulLoOnlyW (a b : W .u64) : SemM (W .u64) :=
  emitW .u64 (.mul a.id b.id)

/-- Fuse one `Rv64BbInst` directly into pure `SemM` SSA ops (`0` fetch, `0` decode, `0` reg-mux!). -/
def liftBbInstW (zW : W .u64) (ins : Rv64BbInst) (symRegs : Nat → W .u64) (pcW : W .u64) :
    SemM ((Nat → W .u64) × W .u64) := do
  let valW ← match ins with
    | .addi  _ s1 imm => addKW (readSymReg zW symRegs s1) imm
    | .addiw _ s1 imm => do let s ← addKW (readSymReg zW symRegs s1) imm; sext32W s
    | .xori  _ s1 imm => do let k ← constW imm; xorW (readSymReg zW symRegs s1) k
    | .andi  _ s1 imm => do let k ← constW imm; andW (readSymReg zW symRegs s1) k
    | .slli  _ s1 sh  => shlW (readSymReg zW symRegs s1) sh
    | .srli  _ s1 sh  => shrW (readSymReg zW symRegs s1) sh
    | .add   _ s1 s2  => addW (readSymReg zW symRegs s1) (readSymReg zW symRegs s2)
    | .sub   _ s1 s2  => subW (readSymReg zW symRegs s1) (readSymReg zW symRegs s2)
    | .addw  _ s1 s2  => do let s ← addW (readSymReg zW symRegs s1) (readSymReg zW symRegs s2); sext32W s
    | .mul   _ s1 s2  => mulLoOnlyW (readSymReg zW symRegs s1) (readSymReg zW symRegs s2)
  let rd := match ins with
    | .addi d _ _ | .addiw d _ _ | .xori d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _
    | .add d _ _ | .sub d _ _ | .addw d _ _ | .mul d _ _ => d
  let pcW' ← addKW pcW 4#64
  return (writeSymReg zW symRegs rd valW, pcW')

/-- **Static Basic-Block Lifter (`liftRv64BasicBlockToSemDsl`).**
Fuses an entire straight-line `List Rv64BbInst` directly into `SemM` SSA operations. -/
def liftRv64BasicBlockW (zW : W .u64) :
    List Rv64BbInst → (Nat → W .u64) → W .u64 → SemM ((Nat → W .u64) × W .u64)
  | [], symRegs, pcW => return (symRegs, pcW)
  | ins :: rest, symRegs, pcW => do
    let (symRegs', pcW') ← liftBbInstW zW ins symRegs pcW
    liftRv64BasicBlockW zW rest symRegs' pcW'

/-- Compile a straight-line basic block `bb` into a standalone `SemM (W .hashPtr)` region taking
`(arg0 = initA0 = x10, arg1 = initA1 = x11)` at `initPc` and allocating `(x10', x11', x12', pc')`. -/
def liftRv64BasicBlockToSemDsl (initPc : BitVec 64) (bb : List Rv64BbInst) : SemM (W .hashPtr) := do
  let a0 ← arg0W
  let a1 ← arg1W
  let z ← constW 0#64
  let pc0 ← constW initPc
  let initSym : Nat → W .u64 := fun r =>
    if r == 10 then a0 else if r == 11 then a1 else z
  let (finSym, finPc) ← liftRv64BasicBlockW z bb initSym pc0
  hashAllocW (readSymReg z finSym 10) (readSymReg z finSym 11) (readSymReg z finSym 12) finPc

/-- Non-toy 8-instruction straight-line `RV64IM` basic block (including `x0` overwrite attempt,
64-bit `MUL`, 32-bit `ADDIW` sign-extension, shifts, XOR, and SUB) compiled into `R_8`! -/
def demoStaticBb : List Rv64BbInst :=
  [ .addi  0  10 999#64                -- attempt to clobber `x0` (statically & dynamically stays `0`!)
  , .addi  5  10 7#64                  -- `t0 (x5) := a0 + 7`
  , .slli  6  11 3                     -- `t1 (x6) := a1 << 3`
  , .mul   7  5  6                     -- `t2 (x7) := (a0 + 7) * (a1 << 3)`
  , .addiw 12 7  0xFFFF_FFFF_8000_0001#64 -- `a2 (x12) := sext32(t2 + 0x8000_0001)`
  , .xori  7  7  0x5A5A#64             -- `t2 := t2 ^ 0x5A5A`
  , .add   10 7  0                     -- `a0 (x10) := t2 + x0` (`x0 == 0`!)
  , .sub   11 7  6                     -- `a1 (x11) := t2 - t1`
  ]

/-! ### Complete 9-Region `SemBook` (`rv64ImGptBook`) & `SVB6` Artifact Emitter -/

def rv64BootEntrySrc    : SemSrc := SemM.region  0 "rv64_boot_entry"     3 rv64BootEntryProg
def rv64StepSrc         : SemSrc := SemM.regionC 1 "rv64_step"           2 33 rv64StepProg
def rv64AluBitImmSrc    : SemSrc := SemM.region  2 "rv64_alu_bit_imm"    1 rv64AluBitImmProg
def rv64AddSubBranchSrc : SemSrc := SemM.region  3 "rv64_add_sub_branch" 1 rv64AddSubBranchProg
def rv64MulDivSrc       : SemSrc := SemM.region  4 "rv64_mul_div"        1 rv64MulDivProg
def rv64GptLoadStoreSrc : SemSrc := SemM.region  5 "rv64_gpt_load_store" 1 rv64GptLoadStoreProg
def rv64PortalCallSrc   : SemSrc := SemM.region  6 "rv64_portal_call"    2 rv64PortalCallProg
def rv64PortalAccelSrc  : SemSrc := SemM.region  7 "rv64_portal_accel"   1 rv64PortalAccelProg
def rv64StaticBbDemoSrc : SemSrc :=
  SemM.region 8 "rv64_static_lifted_bb" 1 (liftRv64BasicBlockToSemDsl 0x0000_7F01_0000_0000#64 demoStaticBb)
def rv64GptCodeHashSrc  : SemSrc := SemM.regionC 9 "rv64_gpt_code_hash"  1 6 rv64GptCodeHashProg

/-- Canonical 10-region `SemBook` emitted to `artifacts/rv64im/rv64im_gpt_mmap.sembook`. -/
def rv64ImGptBook : SemBook :=
  { name     := "rv64im_gpt_mmap"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs     := [ rv64BootEntrySrc
                , rv64StepSrc
                , rv64AluBitImmSrc
                , rv64AddSubBranchSrc
                , rv64MulDivSrc
                , rv64GptLoadStoreSrc
                , rv64PortalCallSrc
                , rv64PortalAccelSrc
                , rv64StaticBbDemoSrc
                , rv64GptCodeHashSrc ] }

/-- Canonical Lean-emitted `SVB6` binary bytes of `rv64ImGptBook`. -/
def rv64ImGptSemBookBytes : ByteArray :=
  encodeSemBook rv64ImGptBook

/-- Emit `rv64im_gpt_mmap.sembook` and print per-region ragged circuit statistics. -/
def emitRv64ImGptSemBook (outPath : String) : IO Unit := do
  let bytes := rv64ImGptSemBookBytes
  IO.FS.writeBinFile outPath bytes
  for r in rv64ImGptBook.regions do
    IO.println s!"rv64im_gpt_mmap R_{r.src.regionId} ({r.src.name}): words={r.circuit.numWords} andRows={r.circuit.andRows.length} muls={r.circuit.mulRows.length} effects={r.effects.length}"
  IO.println s!"rv64im_gpt_mmap total SVB6 bytes={bytes.size}"

/-! ## 5. Mechanized Soundness Theorems, Static Lifter Refinement, & Circuit `#tooth` Refuters -/

-- The DSL guarantees that no field slots are emitted. Erase the probe
-- compilation from projections before evaluating the book or a concrete run.
private def directSrc {α : SemTy} (id : Nat) (name : String) (cost carry : Nat)
    (prog : SemM (W α)) : SemSrc :=
  let out := (SemM.toSP prog).run { nvals := 2 + carry, nexts := 0, ops := [] }
  { regionId := id, name, cost, ncarry := carry, ops := out.2.ops.reverse,
    ret := out.1, slotBase := 0 }

private theorem region_eq_direct {α : SemTy} (id : Nat) (name : String) (cost carry : Nat)
    (prog : SemM (W α)) :
    SemM.regionC id name cost carry prog = directSrc id name cost carry prog :=
  (semRegionC_no_slots id name cost carry prog).1

/-- Structural & row-0 anchor gate check for `rv64ImGptBook` from `R_0` (`rv64_boot_entry`) and
`R_8` (`rv64_static_lifted_bb`). -/
theorem rv64ImGptBook_anchors_ok :
    checkBookAnchors rv64ImGptBook 0 = true ∧
    checkBookAnchors rv64ImGptBook 8 = true := by
  simp only [rv64ImGptBook, rv64BootEntrySrc, rv64StepSrc, rv64AluBitImmSrc,
    rv64AddSubBranchSrc, rv64MulDivSrc, rv64GptLoadStoreSrc, rv64PortalCallSrc,
    rv64PortalAccelSrc, rv64StaticBbDemoSrc, rv64GptCodeHashSrc, SemM.region, region_eq_direct]
  constructor <;> apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

/-! ### Compositional `SemWP` Lemmas & Static Basic-Block Lifter Refinement (`liftRv64BasicBlock_refines_steps`) -/

private theorem agree_lookup_rv {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) :
    es.v i = V i := by
  have hlen : es.vals.length ≤ es'.vals.length := by
    obtain ⟨suf, hsuf⟩ := hext; rw [hsuf, List.length_append]; omega
  rw [hAg i (Nat.lt_of_lt_of_le hi hlen)]
  obtain ⟨suf, hsuf⟩ := hext
  simp only [ESt.v, hsuf, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wp_sarW_rv {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {s : UInt8} (ha : a.id < n) :
    SemWP V g gVal n es (sarW a s) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = (ShiftOp.sar s).eval (V a.id)) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push ((ShiftOp.sar s).eval (es.v a.id))) at hAg
  have hext : es.Extends (es.push ((ShiftOp.sar s).eval (es.v a.id))) := ⟨[_], rfl⟩
  have hva := agree_lookup_rv hext hAg (hlen ▸ ha)
  have hv : V n = (ShiftOp.sar s).eval (es.v a.id) := by
    rw [hAg n (by simp [ESt.push, ESt.pushAll, hlen])]
    simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  rw [hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_sext32W_rv {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} (ha : a.id < n) :
    SemWP V g gVal n es (sext32W a) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = sext32 (V a.id)) := by
  unfold sext32W
  apply (wp_shlW ha).step; intro hi n₁ _ _ ⟨hn₁, hhi, hl₁, hvhi⟩
  refine (wp_sarW_rv hhi).weaken fun w n₂ _ _ ⟨hn₂, hw, hl₂, hvw⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hw, hl₂.trans hl₁, ?_⟩
  rw [hvw, hvhi]
  rfl

theorem wp_mulLoHiW_rv {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (mulLoHiW a b) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧ es'.log = es.log ∧
      V out.1.id = V a.id * V b.id ∧
      V out.2.id = BitVec.ofNat 64 (((V a.id).toNat * (V b.id).toNat) / 2 ^ 64)) := ⟨by
  intro hlen _ _ hAg _
  let es' := estep es (.mul a.id b.id)
  change Agree V es' at hAg
  have hext : es.Extends es' := ⟨[BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat),
    BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat / 2 ^ 64)], rfl⟩
  have hva := agree_lookup_rv hext hAg (hlen ▸ ha)
  have hvb := agree_lookup_rv hext hAg (hlen ▸ hb)
  have hlen' : es'.vals.length = n + 2 := by simp [es', estep, ESt.pushAll, hlen]
  have hvLo : V n = BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat) := by
    rw [hAg n (by omega)]
    simp only [es', estep, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  have hvHi : V (n + 1) = BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat / 2 ^ 64) := by
    rw [hAg (n + 1) (by omega)]
    simp only [es', estep, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + 1 - es.vals.length = 1 by omega]; rfl
  have hmul : BitVec.ofNat 64 ((V a.id).toNat * (V b.id).toNat) = V a.id * V b.id := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
  rw [hva, hvb, hmul] at hvLo
  rw [hva, hvb] at hvHi
  exact ⟨by show n < n + 2; omega, by show n < n + 2; omega, by show n + 1 < n + 2; omega, rfl, hvLo, hvHi⟩⟩

theorem wp_mulLoOnlyW_rv {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (mulLoOnlyW a b) (fun out n' es' =>
      n < n' ∧ out.id < n' ∧ es'.log = es.log ∧ V out.id = V a.id * V b.id) := ⟨by
  intro hlen hg hgVal hAg hSt
  obtain ⟨hn, hlo, _, hl, hvlo, _⟩ := (wp_mulLoHiW_rv ha hb).hold hlen hg hgVal hAg hSt
  exact ⟨hn, hlo, hl, hvlo⟩⟩

/-- Symbolic register valuation agreement: every architectural register `0..31` agrees with `regs`
(with `x0` hardwired `0#64`) and every symbolic wire ID is `< n`. -/
def SymRegsAgree (V : Nat → BitVec 64) (n : Nat) (zW : W .u64)
    (sym : Nat → W .u64) (regs : Rv64Regs) : Prop :=
  zW.id < n ∧ V zW.id = 0#64 ∧
  (∀ r : Nat, (readSymReg zW sym r).id < n) ∧
  (∀ r : Nat, V (readSymReg zW sym r).id = readReg regs r)

theorem SymRegsAgree.mono {V : Nat → BitVec 64} {n m : Nat} {zW : W .u64}
    {sym : Nat → W .u64} {regs : Rv64Regs} (hle : n ≤ m)
    (h : SymRegsAgree V n zW sym regs) : SymRegsAgree V m zW sym regs :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, h.2.1, fun r => Nat.lt_of_lt_of_le (h.2.2.1 r) hle, h.2.2.2⟩

theorem symRegsAgree_write {V : Nat → BitVec 64} {n : Nat} {zW valW : W .u64}
    {sym : Nat → W .u64} {regs : Rv64Regs} (rd : Nat) (val : BitVec 64)
    (h : SymRegsAgree V n zW sym regs) (hvalLt : valW.id < n) (hval : V valW.id = val) :
    SymRegsAgree V n zW (writeSymReg zW sym rd valW) (writeReg regs rd val) := by
  refine ⟨h.1, h.2.1, fun r => ?_, fun r => ?_⟩
  · unfold readSymReg writeSymReg
    by_cases h0 : (r % 32 == 0) = true
    · simp [h0, h.1]
    · have hm : (r % 32) % 32 = r % 32 := Nat.mod_mod _ _
      simp only [h0, Bool.false_eq_true, ↓reduceIte, hm]
      split
      · exact hvalLt
      · have hr := h.2.2.1 r
        simpa [readSymReg, h0] using hr
  · unfold readSymReg writeSymReg readReg writeReg
    by_cases h0 : (r % 32 == 0) = true
    · simp [h0, h.2.1]
    · have hm : (r % 32) % 32 = r % 32 := Nat.mod_mod _ _
      simp only [h0, Bool.false_eq_true, ↓reduceIte, hm]
      by_cases heq : (r % 32 == rd % 32) = true
      · simp [heq, hval]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hr := h.2.2.2 r
        simpa [readSymReg, readReg, h0] using hr

/-- Single-instruction static lifter refinement: `liftBbInstW` matches `evalBbInst` bit-for-bit. -/
theorem wp_liftBbInstW {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {zW pcW : W .u64} {sym : Nat → W .u64} {regs : Rv64Regs} {pc : BitVec 64}
    (ins : Rv64BbInst)
    (hSym : SymRegsAgree V n zW sym regs) (hpcLt : pcW.id < n) (hpc : V pcW.id = pc) :
    SemWP V g true n es (liftBbInstW zW ins sym pcW) (fun (sym', pcW') n' es' =>
      n ≤ n' ∧ es'.log = es.log ∧
      let (regs', pc') := evalBbInst ins regs pc
      SymRegsAgree V n' zW sym' regs' ∧ pcW'.id < n' ∧ V pcW'.id = pc') := by
  unfold liftBbInstW
  cases ins with
  | addi rd s1 imm =>
    dsimp only
    apply (wp_addKW (hSym.2.2.1 s1)).step; intro vW n₁ _ hle₁ ⟨hn₁, hvLt, hl₁, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le hpcLt hle₁)).step; intro pcW' n₂ _ hle₂ ⟨hn₂, hpLt, hl₂, hpv⟩
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hl₂.trans hl₁, ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ hle₂))
      (Nat.lt_of_lt_of_le hvLt hle₂) (by rw [hv, hSym.2.2.2 s1])
  | addiw rd s1 imm =>
    dsimp only
    apply (wp_addKW (hSym.2.2.1 s1)).step; intro sW n₁ _ hle₁ ⟨hn₁, hsLt, hl₁, hvs⟩
    apply (wp_sext32W_rv hsLt).step; intro vW n₂ _ hle₂ ⟨hn₂, hvLt, hl₂, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpcLt hle₁) hle₂)).step
    intro pcW' n₃ _ hle₃ ⟨hn₃, hpLt, hl₃, hpv⟩
    refine SemWP.pure fun _ _ _ =>
      ⟨Nat.le_of_lt (Nat.lt_trans hn₁ (Nat.lt_trans hn₂ hn₃)), hl₃.trans (hl₂.trans hl₁), ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃)))
      (Nat.lt_of_lt_of_le hvLt hle₃) (by rw [hv, hvs, hSym.2.2.2 s1])
  | xori rd s1 imm =>
    dsimp only
    apply (wp_constW imm).step; intro kW n₁ _ hle₁ ⟨hn₁, hkLt, hl₁, hvk⟩
    apply (wp_xorW (Nat.lt_of_lt_of_le (hSym.2.2.1 s1) hle₁) hkLt).step; intro vW n₂ _ hle₂ ⟨hn₂, hvLt, hl₂, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpcLt hle₁) hle₂)).step
    intro pcW' n₃ _ hle₃ ⟨hn₃, hpLt, hl₃, hpv⟩
    refine SemWP.pure fun _ _ _ =>
      ⟨Nat.le_of_lt (Nat.lt_trans hn₁ (Nat.lt_trans hn₂ hn₃)), hl₃.trans (hl₂.trans hl₁), ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃)))
      (Nat.lt_of_lt_of_le hvLt hle₃) (by rw [hv, hvk, hSym.2.2.2 s1])
  | andi rd s1 imm =>
    dsimp only
    apply (wp_constW imm).step; intro kW n₁ _ hle₁ ⟨hn₁, hkLt, hl₁, hvk⟩
    apply (wp_andW (Nat.lt_of_lt_of_le (hSym.2.2.1 s1) hle₁) hkLt).step; intro vW n₂ _ hle₂ ⟨hn₂, hvLt, hl₂, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpcLt hle₁) hle₂)).step
    intro pcW' n₃ _ hle₃ ⟨hn₃, hpLt, hl₃, hpv⟩
    refine SemWP.pure fun _ _ _ =>
      ⟨Nat.le_of_lt (Nat.lt_trans hn₁ (Nat.lt_trans hn₂ hn₃)), hl₃.trans (hl₂.trans hl₁), ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃)))
      (Nat.lt_of_lt_of_le hvLt hle₃) (by rw [hv, hvk, hSym.2.2.2 s1])
  | slli rd s1 sh =>
    dsimp only
    apply (wp_shlW (hSym.2.2.1 s1)).step; intro vW n₁ _ hle₁ ⟨hn₁, hvLt, hl₁, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le hpcLt hle₁)).step; intro pcW' n₂ _ hle₂ ⟨hn₂, hpLt, hl₂, hpv⟩
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hl₂.trans hl₁, ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ hle₂))
      (Nat.lt_of_lt_of_le hvLt hle₂) (by rw [hv, hSym.2.2.2 s1])
  | srli rd s1 sh =>
    dsimp only
    apply (wp_shrW (hSym.2.2.1 s1)).step; intro vW n₁ _ hle₁ ⟨hn₁, hvLt, hl₁, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le hpcLt hle₁)).step; intro pcW' n₂ _ hle₂ ⟨hn₂, hpLt, hl₂, hpv⟩
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hl₂.trans hl₁, ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ hle₂))
      (Nat.lt_of_lt_of_le hvLt hle₂) (by rw [hv, hSym.2.2.2 s1])
  | add rd s1 s2 =>
    dsimp only
    apply (wp_addW (hSym.2.2.1 s1) (hSym.2.2.1 s2)).step; intro vW n₁ _ hle₁ ⟨hn₁, hvLt, hl₁, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le hpcLt hle₁)).step; intro pcW' n₂ _ hle₂ ⟨hn₂, hpLt, hl₂, hpv⟩
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hl₂.trans hl₁, ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ hle₂))
      (Nat.lt_of_lt_of_le hvLt hle₂) (by rw [hv, hSym.2.2.2 s1, hSym.2.2.2 s2])
  | sub rd s1 s2 =>
    dsimp only
    apply (wp_subW (hSym.2.2.1 s1) (hSym.2.2.1 s2)).step; intro vW n₁ _ hle₁ ⟨hn₁, hvLt, hl₁, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le hpcLt hle₁)).step; intro pcW' n₂ _ hle₂ ⟨hn₂, hpLt, hl₂, hpv⟩
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hl₂.trans hl₁, ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ hle₂))
      (Nat.lt_of_lt_of_le hvLt hle₂) (by rw [hv, hSym.2.2.2 s1, hSym.2.2.2 s2])
  | addw rd s1 s2 =>
    dsimp only
    apply (wp_addW (hSym.2.2.1 s1) (hSym.2.2.1 s2)).step; intro sW n₁ _ hle₁ ⟨hn₁, hsLt, hl₁, hvs⟩
    apply (wp_sext32W_rv hsLt).step; intro vW n₂ _ hle₂ ⟨hn₂, hvLt, hl₂, hv⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpcLt hle₁) hle₂)).step
    intro pcW' n₃ _ hle₃ ⟨hn₃, hpLt, hl₃, hpv⟩
    refine SemWP.pure fun _ _ _ =>
      ⟨Nat.le_of_lt (Nat.lt_trans hn₁ (Nat.lt_trans hn₂ hn₃)), hl₃.trans (hl₂.trans hl₁), ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃)))
      (Nat.lt_of_lt_of_le hvLt hle₃) (by rw [hv, hvs, hSym.2.2.2 s1, hSym.2.2.2 s2])
  | mul rd s1 s2 =>
    dsimp only
    apply (wp_mulLoOnlyW_rv (hSym.2.2.1 s1) (hSym.2.2.1 s2)).step; intro loW n₁ _ hle₁ ⟨hn₁, hloLt, hl₁, hvlo⟩
    apply (wp_addKW (Nat.lt_of_lt_of_le hpcLt hle₁)).step; intro pcW' n₂ _ hle₂ ⟨hn₂, hpLt, hl₂, hpv⟩
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans hn₁ hn₂), hl₂.trans hl₁, ?_, hpLt, by rw [hpv, hpc]; rfl⟩
    exact symRegsAgree_write rd _ (hSym.mono (Nat.le_trans hle₁ hle₂))
      (Nat.lt_of_lt_of_le hloLt hle₂) (by rw [hvlo, hSym.2.2.2 s1, hSym.2.2.2 s2])

/-- Inductive multi-instruction basic-block lifter refinement (`wp_liftRv64BasicBlockW`). -/
theorem wp_liftRv64BasicBlockW {V : Nat → BitVec 64} {g : W .mask}
    (bb : List Rv64BbInst) :
    ∀ {n : Nat} {es : ESt} {zW pcW : W .u64} {sym : Nat → W .u64} {regs : Rv64Regs} {pc : BitVec 64},
      SymRegsAgree V n zW sym regs → pcW.id < n → V pcW.id = pc →
      SemWP V g true n es (liftRv64BasicBlockW zW bb sym pcW) (fun (sym', pcW') n' es' =>
        n ≤ n' ∧ es'.log = es.log ∧
        let (regs', pc') := evalBbSteps bb regs pc
        SymRegsAgree V n' zW sym' regs' ∧ pcW'.id < n' ∧ V pcW'.id = pc') := by
  induction bb with
  | nil =>
    intro n es zW pcW sym regs pc hSym hpcLt hpc
    exact SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, rfl, hSym, hpcLt, hpc⟩
  | cons ins rest ih =>
    intro n es zW pcW sym regs pc hSym hpcLt hpc
    unfold liftRv64BasicBlockW
    apply (wp_liftBbInstW ins hSym hpcLt hpc).step
    intro (sym₁, pcW₁) n₁ es₁ hle₁ ⟨_, hl₁, hSym₁, hpcLt₁, hpc₁⟩
    refine (ih hSym₁ hpcLt₁ hpc₁).weaken fun (sym₂, pcW₂) n₂ es₂ hle₂ ⟨_, hl₂, hSym₂, hpcLt₂, hpc₂⟩ => ?_
    exact ⟨Nat.le_trans hle₁ hle₂, hl₂.trans hl₁, hSym₂, hpcLt₂, hpc₂⟩

/-- Initial register state corresponding to `(arg0 = a0 = x10, arg1 = a1 = x11, others = 0)`. -/
def initBbRegs (a0 a1 : BitVec 64) : Rv64Regs :=
  fun r => if r == 10 then a0 else if r == 11 then a1 else 0#64

/-- **Theorem 4 (`liftRv64BasicBlock_refines_steps`):**
For **every** straight-line `RV64IM` basic block `bb : List Rv64BbInst`, compiling `bb` via
`liftRv64BasicBlockToSemDsl initPc bb` into a single fused `SemDsl` region (`0` per-instruction
fetch/decode overhead) refines step-by-step `evalBbSteps bb (initBbRegs a0 a1) initPc` on BOTH
`evalSrc` AND the compiled `WordCircuit.Sat`! -/
theorem liftRv64BasicBlock_refines_steps (regionId : Nat) (name : String)
    (initPc : BitVec 64) (bb : List Rv64BbInst)
    (heap : Heap) (H : Sponge64)
    (w : Nat → BitVec 64)
    (hsat : (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl initPc bb))).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl initPc bb))).statusWord = 0#64)
    (hArena : ∀ qr ∈ (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl initPc bb))).effects.filterMap (portQR w),
      ReplyOk heap (fun xs => ∃ u0 u1 u2 u3 u4 u5 u6 u7,
        let o := H (u0, u1, u2, u3, u4, u5, u6, u7)
        xs = [u0, u1, u2, u3, u4, u5, u6, u7, o.1, o.2.1, o.2.2.1, o.2.2.2]) qr) :
    let (finRegs, finPc) := evalBbSteps bb (initBbRegs (w wArg0) (w wArg1)) initPc
    let retPtr := w (SemReg.compile (SemM.region regionId name 1 (liftRv64BasicBlockToSemDsl initPc bb))).ret0Word
    readReg finRegs 0 = 0#64 ∧
    heap retPtr = (readReg finRegs 10, readReg finRegs 11) ∧
    heap (retPtr ^^^ 1#64) = (readReg finRegs 12, finPc) := by
  refine ⟨rfl, ?_⟩
  have hSpec := (SemM.compiled_region_wp regionId name 1 (by decide) (by decide)
    (liftRv64BasicBlockToSemDsl initPc bb) w hsat hen hok
    (fun retPtr log =>
      (∀ qr ∈ log, ReplyOk heap (fun xs => ∃ u0 u1 u2 u3 u4 u5 u6 u7,
        let o := H (u0, u1, u2, u3, u4, u5, u6, u7)
        xs = [u0, u1, u2, u3, u4, u5, u6, u7, o.1, o.2.1, o.2.2.1, o.2.2.2]) qr) →
      let (finRegs, finPc) := evalBbSteps bb (initBbRegs (w wArg0) (w wArg1)) initPc
      heap retPtr = (readReg finRegs 10, readReg finRegs 11) ∧
      heap (retPtr ^^^ 1#64) = (readReg finRegs 12, finPc))
    (fun V es₁ h0 h1 hlog₀ => ?_)).2 hArena
  · exact hSpec
  · unfold liftRv64BasicBlockToSemDsl
    apply (wp_arg0W .u64 (by decide)).step; intro a0W n₁ _ hle₁ ⟨_, _, _, ha0Lt, hv0⟩
    apply (wp_arg1W .u64 (by omega)).step; intro a1W n₂ _ hle₂ ⟨_, _, _, ha1Lt, hv1⟩
    apply (wp_constW 0#64).step; intro zW n₃ _ hle₃ ⟨_, hzLt, _, hvz⟩
    apply (wp_constW initPc).step; intro pc0W n₄ _ hle₄ ⟨_, hpc0Lt, _, hvpc0⟩
    have hInitSym : SymRegsAgree V n₄ zW
        (fun r => if r == 10 then a0W else if r == 11 then a1W else zW)
        (initBbRegs (w wArg0) (w wArg1)) := by
      refine ⟨Nat.lt_of_lt_of_le hzLt hle₄, hvz, fun r => ?_, fun r => ?_⟩
      · unfold readSymReg
        dsimp only
        split
        · exact Nat.lt_of_lt_of_le hzLt hle₄
        · split
          · exact Nat.lt_of_lt_of_le ha0Lt (Nat.le_trans hle₂ (Nat.le_trans hle₃ hle₄))
          · split
            · exact Nat.lt_of_lt_of_le ha1Lt (Nat.le_trans hle₃ hle₄)
            · exact Nat.lt_of_lt_of_le hzLt hle₄
      · unfold readSymReg readReg initBbRegs
        dsimp only
        by_cases hr0 : (r % 32 == 0) = true
        · simp [hr0, hvz]
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
          by_cases h10 : (r % 32 == 10) = true
          · simp [h10, hv0, h0]
          · by_cases h11 : (r % 32 == 11) = true
            · simp [h10, h11, hv1, h1]
            · simp [h10, h11, hvz]
    apply (wp_liftRv64BasicBlockW bb hInitSym hpc0Lt hvpc0).step
    intro (finSym, finPcW) n₅ es₅ _ ⟨_, _, hFinSym, hFinPcLt, hFinPc⟩
    refine (wp_hashAllocW (hFinSym.2.2.1 10) (hFinSym.2.2.1 11) (hFinSym.2.2.1 12) hFinPcLt).weaken
      fun retW _ es₆ _ ⟨_, _, hT, _⟩ hLogOk => ?_
    obtain ⟨hlog₆, hvret⟩ := hT rfl
    have hrep := hLogOk _ (by rw [hlog₆]; exact List.mem_append_right _ List.mem_cons_self)
    simp only [ReplyOk] at hrep
    obtain ⟨p, hrp, hcells⟩ := hrep
    have hc0 := hcells 0 (V (readSymReg zW finSym 10).id, V (readSymReg zW finSym 11).id) rfl
    have hc1 := hcells 1 (V (readSymReg zW finSym 12).id, V finPcW.id) rfl
    simp only [BitVec.xor_zero] at hc0
    rw [hrp, List.getD_cons_zero] at hvret
    rw [← hvret, hFinSym.2.2.2 10, hFinSym.2.2.2 11] at hc0
    rw [← hvret, hFinSym.2.2.2 12, hFinPc] at hc1
    exact ⟨hc0, hc1⟩

/-! ### `mmap_verified_proof_object_bus_sound` — Zero-Copy Proof Object ↔ 48-Byte `DRGLINK/BUS/v1` Soundness -/

/-- Extract the `k`-th 64-bit word (`0 ≤ k < 8`) from an 8-word `(loQuad, hiQuad)` proof object. -/
def proofObjWord8 (loQuad hiQuad : Hash256) : Nat → BitVec 64
  | 0 => loQuad.1
  | 1 => loQuad.2.1
  | 2 => loQuad.2.2.1
  | 3 => loQuad.2.2.2
  | 4 => hiQuad.1
  | 5 => hiQuad.2.1
  | 6 => hiQuad.2.2.1
  | 7 => hiQuad.2.2.2
  | _ => 0#64

/-- `arena` hosts `(loQuad, hiQuad)` zero-copy at even-aligned cons-cell base `objPtr`. -/
def ArenaHostsObj8 (arena : Heap) (objPtr : BitVec 64) (loQuad hiQuad : Hash256) : Prop :=
  arena objPtr = (loQuad.1, loQuad.2.1) ∧
  arena (objPtr + 1#64) = (loQuad.2.2.1, loQuad.2.2.2) ∧
  arena (objPtr + 2#64) = (hiQuad.1, hiQuad.2.1) ∧
  arena (objPtr + 3#64) = (hiQuad.2.2.1, hiQuad.2.2.2)

/-- The two cells read by `hashReadW`. -/
def mmapQuad (arena : Heap) (p : BitVec 64) : Hash256 :=
  ((arena p).1, (arena p).2, (arena (p ^^^ 1#64)).1, (arena (p ^^^ 1#64)).2)

private theorem mmap_next (p : BitVec 64) (even : p.toNat % 2 = 0) : p ^^^ 1#64 = p + 1#64 := by
  have hd : (p.toNat ^^^ 1) / 2 ^ 1 = p.toNat / 2 ^ 1 ^^^ 1 / 2 ^ 1 := Nat.xor_div_two_pow
  have hm : (p.toNat ^^^ 1) % 2 ^ 1 = p.toNat % 2 ^ 1 ^^^ 1 % 2 ^ 1 := Nat.xor_mod_two_pow
  rw [show 1 / 2 ^ 1 = 0 from rfl, Nat.xor_zero] at hd
  rw [show p.toNat % 2 ^ 1 = 0 from even, Nat.zero_xor] at hm
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
  have := p.isLt
  omega

/-- The hash reader uses XOR for the second cell of each quad. Even
alignment therefore matters for the sequential load interface. -/
theorem arenaHosts_of_quads (arena : Heap) (p : BitVec 64) (even : p.toNat % 2 = 0) :
    ArenaHostsObj8 arena p (mmapQuad arena p) (mmapQuad arena (p + 2#64)) := by
  have e2 : (p + 2#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, show (2#64).toNat = 2 from rfl]
    omega
  unfold ArenaHostsObj8 mmapQuad
  rw [mmap_next p even, mmap_next _ e2, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem readArenaWord64_of_hostsObj8 {arena : Heap} {objPtr : BitVec 64} {loQuad hiQuad : Hash256}
    (hHost : ArenaHostsObj8 arena objPtr loQuad hiQuad)
    (wIdx : BitVec 64) (hlt : wIdx.toNat < 8) :
    readArenaWord64 arena objPtr wIdx = proofObjWord8 loQuad hiQuad wIdx.toNat := by
  obtain ⟨h0, h1, h2, h3⟩ := hHost
  have hwEq : ∀ k : Nat, wIdx.toNat = k → wIdx = BitVec.ofNat 64 k := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcases : wIdx.toNat = 0 ∨ wIdx.toNat = 1 ∨ wIdx.toNat = 2 ∨ wIdx.toNat = 3 ∨
      wIdx.toNat = 4 ∨ wIdx.toNat = 5 ∨ wIdx.toNat = 6 ∨ wIdx.toNat = 7 := by omega
  rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk
  · rw [hwEq 0 hk]; simp [readArenaWord64, proofObjWord8, h0]
  · rw [hwEq 1 hk]; simp [readArenaWord64, proofObjWord8, h0]
  · rw [hwEq 2 hk]; simp [readArenaWord64, proofObjWord8, h1]
  · rw [hwEq 3 hk]; simp [readArenaWord64, proofObjWord8, h1]
  · rw [hwEq 4 hk]; simp [readArenaWord64, proofObjWord8, h2]
  · rw [hwEq 5 hk]; simp [readArenaWord64, proofObjWord8, h2]
  · rw [hwEq 6 hk]; simp [readArenaWord64, proofObjWord8, h3]
  · rw [hwEq 7 hk]; simp [readArenaWord64, proofObjWord8, h3]

/-- The two active reads used to form the entry's object hash. For
every in-range word the load and the hash see the same value. Alignment
is a layout obligation of the supplied page, independent of its length. -/
theorem mmap_object_reads {arena : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {p : W .u64}
    (hp : p.id < n) (even : (V p.id).toNat % 2 = 0) :
    SemBWP arena sponge CallOk V g true n es
      (do let lo ← hashReadW p.toHashPtr
          let hi ← hashReadW (← addKW p 2#64).toHashPtr
          pure (lo, hi))
      (fun q _ _ => ∀ i : BitVec 64, i.toNat < 8 →
        readArenaWord64 arena (V p.id) i =
          proofObjWord8 (V q.1.1.id, V q.1.2.1.id, V q.1.2.2.1.id, V q.1.2.2.2.id)
            (V q.2.1.id, V q.2.2.1.id, V q.2.2.2.1.id, V q.2.2.2.2.id) i.toNat) := by
  refine (bwp_hashReadW (p := p.toHashPtr) hp).step ?_
  intro lo n1 es1 _ ⟨a, _, _, _, _, hLo, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := p) (k := 2#64) (by omega))).step ?_
  intro base n2 es2 _ ⟨_, b, _, value⟩
  refine (bwp_hashReadW (p := base.toHashPtr) b).step ?_
  intro hi n3 es3 _ ⟨_, _, _, _, _, hHi, _⟩
  refine SemBWP.pure fun _ _ _ i bound => ?_
  obtain ⟨l0, l1, l2, l3⟩ := hLo rfl
  obtain ⟨h0, h1, h2, h3⟩ := hHi rfl
  dsimp only [W.toHashPtr] at l0 l1 l2 l3 h0 h1 h2 h3 ⊢
  rw [l0, l1, l2, l3, h0, h1, h2, h3, value]
  exact readArenaWord64_of_hostsObj8 (arenaHosts_of_quads arena (V p.id) even) i bound

private theorem expr_lit_natVal_eq {a b : Nat}
    (h : PanZk.ZkLean.Expr.lit (.natVal a) = PanZk.ZkLean.Expr.lit (.natVal b)) : a = b := by
  injection h with h1
  injection h1

/-- Finite list of sponge blocks queried when committing an 8-word proof object `(loQuad, hiQuad)`
under `rv64PredExpr constId` and `rv64BusCommit48`. -/
def mmapObjBusBlocks (H : Sponge64) (zEnv : PanZk.ZkLean.Env) (constId : Nat)
    (loQuad hiQuad salt : Hash256) : List Block64 :=
  let d := hashPair H loQuad hiQuad
  let e := rv64PredExpr constId d
  hashPairBlock loQuad hiQuad ::
    (drglinkBusCommit48Blocks H schemaZoleanPropV1 (exprHash H zEnv e) salt ++
     exprHashBlocks H zEnv e)

/-- Finite list of sponge blocks queried when committing an arbitrary `.zolean` proposition `P`
under `rv64BusCommit48`. -/
def mmapZoleanBusBlocks (H : Sponge64) (zEnv : PanZk.ZkLean.Env)
    (P : PanZk.ZkLean.Expr) (salt : Hash256) : List Block64 :=
  drglinkBusCommit48Blocks H schemaZoleanPropV1 (exprHash H zEnv P) salt ++
    exprHashBlocks H zEnv P

/-- **Theorem 3 (`mmap_verified_proof_object_bus_sound`):**
When an `MmapVerifiedProofData` `GptCNode` leaf at `vaddr` is bound to the 48-byte
`DRGLINK/BUS/v1` commitment `busPortCommit48`:
1. *Exact zero-copy word binding:* any `RV64IM` load (`LD`, `LW`, `LWU`, `LBU`) at `vaddr` reads
   `extractLoadSubword f3 res.byteInWord (proofObjWord8 loQuad hiQuad res.wordIdx.toNat)` directly
   from the unique 8-word proof object `(loQuad, hiQuad)` committed in `busPortCommit48` with
   **zero** `TwistRam` events (`ramEv? = none`);
2. *Located collision-free object uniqueness:* any `(lo₂, hi₂, salt₂)` matching `busPortCommit48`
   either equals `(loQuad, hiQuad, salt)` or exhibits a located collision among the finite sponge
   blocks in `mmapObjBusBlocks` for the two objects;
3. *`.zolean` kernel theorem transport:* any `.zolean` certificate `HasType ⟨zEnv, []⟩ [] pfImp (.forallE P₁ Q)`
   linked across the exact 48-byte `DRGLINK/BUS/v1` `busPortCommit48` port either exhibits a located
   collision among `mmapZoleanBusBlocks ++ mmapObjBusBlocks`, or satisfies
   `P₁ = rv64PredExpr constId (hashPair env.sponge loQuad hiQuad)` and derives closed kernel
   inhabitation `HasType ⟨zEnv, []⟩ [] (.app pfImp pfHyp) Q`! -/
theorem mmap_verified_proof_object_bus_sound
    (env : Rv64Env)
    (zEnv : PanZk.ZkLean.Env) (constId : Nat)
    (hIdLt : constId < 2 ^ 64) (hNoCtor : isCtorConst zEnv constId = false)
    (gpt : GptRootCNode) (vaddr : BitVec 64) (res : GptResolved)
    (objPtr : BitVec 64) (objDig48 busPortCommit48 : Hash384)
    (loQuad hiQuad salt : Hash256)
    (hTrans : gptTranslate gpt vaddr protRead = .ok res)
    (hBacking : res.leaf.backing = .mmapVerifiedProofData objPtr 8#64 objDig48 busPortCommit48 schemaZoleanPropV1)
    (hHost : ArenaHostsObj8 env.arena objPtr loQuad hiQuad)
    (hBusAuth : rv64BusCommit48 env.sponge schemaZoleanPropV1
      (rv64PredExprHashDirect env.sponge (BitVec.ofNat 64 constId) (hashPair env.sponge loQuad hiQuad)) salt =
      busPortCommit48) :
    -- (1) Zero-copy load returns exact word of `(loQuad, hiQuad)`:
    readArenaWord64 env.arena objPtr res.wordIdx = proofObjWord8 loQuad hiQuad res.wordIdx.toNat ∧
    -- (2) Located collision-or-uniqueness across `DRGLINK/BUS/v1`:
    (∀ lo₂ hi₂ salt₂ : Hash256,
      rv64BusCommit48 env.sponge schemaZoleanPropV1
        (rv64PredExprHashDirect env.sponge (BitVec.ofNat 64 constId) (hashPair env.sponge lo₂ hi₂)) salt₂ =
        busPortCommit48 →
      (lo₂ = loQuad ∧ hi₂ = hiQuad ∧ salt₂ = salt) ∨
      CollisionAmong env.sponge
        (· ∈ mmapObjBusBlocks env.sponge zEnv constId lo₂ hi₂ salt₂ ++
             mmapObjBusBlocks env.sponge zEnv constId loQuad hiQuad salt)) ∧
    -- (3) Linked `.zolean` kernel theorem transport over `busPortCommit48`:
    (∀ (P₁ Q pfImp : PanZk.ZkLean.Expr) (salt₁ : Hash256),
      exprBounded64 P₁ → Q.bvarRange = 0 →
      HasType ⟨zEnv, []⟩ [] pfImp (.forallE P₁ Q) →
      rv64BusCommit48 env.sponge schemaZoleanPropV1 (exprHash env.sponge zEnv P₁) salt₁ = busPortCommit48 →
      CollisionAmong env.sponge
        (· ∈ mmapZoleanBusBlocks env.sponge zEnv P₁ salt₁ ++
             mmapObjBusBlocks env.sponge zEnv constId loQuad hiQuad salt) ∨
      (P₁ = rv64PredExpr constId (hashPair env.sponge loQuad hiQuad) ∧
      (∀ pfHyp, HasType ⟨zEnv, []⟩ [] pfHyp (rv64PredExpr constId (hashPair env.sponge loQuad hiQuad)) →
        HasType ⟨zEnv, []⟩ [] (.app pfImp pfHyp) Q))) := by
  have hCap := gptTranslate_capability_no_ambient_authority gpt vaddr protRead res hTrans
  have hwLt8 : res.wordIdx.toNat < 8 := by
    have hnw := hCap.2.2.2.2.2.1
    rw [hBacking] at hnw
    simpa [FrameBacking.numWords] using hnw
  refine ⟨readArenaWord64_of_hostsObj8 hHost res.wordIdx hwLt8, ?_, ?_⟩
  · intro lo₂ hi₂ salt₂ hBus₂
    let qs := mmapObjBusBlocks env.sponge zEnv constId lo₂ hi₂ salt₂ ++
              mmapObjBusBlocks env.sponge zEnv constId loQuad hiQuad salt
    rcases collisionAmong_or_injOn env.sponge (· ∈ qs) with hCol | hInj
    · exact Or.inr hCol
    · refine Or.inl ?_
      have heq := hBus₂.trans hBusAuth.symm
      rw [rv64PredExprHashDirect_eq_exprHash env.sponge zEnv constId hNoCtor,
          rv64PredExprHashDirect_eq_exprHash env.sponge zEnv constId hNoCtor] at heq
      obtain ⟨_, hEhEq, hSaltEq⟩ := rv64BusCommit48_inj_on hInj
        (fun b hb => List.mem_append_left _ (by simp [mmapObjBusBlocks, hb]))
        (fun b hb => List.mem_append_right _ (by simp [mmapObjBusBlocks, hb])) heq
      have hExprEq := exprHash_inj_on hInj zEnv
        (fun b hb => List.mem_append_left _ (by simp [mmapObjBusBlocks, hb]))
        (fun b hb => List.mem_append_right _ (by simp [mmapObjBusBlocks, hb]))
        (rv64PredExpr_bounded64 constId hIdLt _)
        (rv64PredExpr_bounded64 constId hIdLt _) hEhEq
      unfold rv64PredExpr at hExprEq
      have h3 := PanZk.ZkLean.Expr.app.inj hExprEq
      have h2 := PanZk.ZkLean.Expr.app.inj h3.1
      have h1 := PanZk.ZkLean.Expr.app.inj h2.1
      have h0 := PanZk.ZkLean.Expr.app.inj h1.1
      have w0 : (hashPair env.sponge lo₂ hi₂).1 = (hashPair env.sponge loQuad hiQuad).1 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h0.2)
      have w1 : (hashPair env.sponge lo₂ hi₂).2.1 = (hashPair env.sponge loQuad hiQuad).2.1 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h1.2)
      have w2 : (hashPair env.sponge lo₂ hi₂).2.2.1 = (hashPair env.sponge loQuad hiQuad).2.2.1 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h2.2)
      have w3 : (hashPair env.sponge lo₂ hi₂).2.2.2 = (hashPair env.sponge loQuad hiQuad).2.2.2 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h3.2)
      obtain ⟨hlo, hhi⟩ := hInj.hashPair_inj
        (List.mem_append_left _ (by simp [mmapObjBusBlocks]))
        (List.mem_append_right _ (by simp [mmapObjBusBlocks]))
        (hash256_ext_rv w0 w1 w2 w3)
      exact ⟨hlo, hhi, hSaltEq⟩
  · intro P₁ Q pfImp salt₁ hbP₁ hQr hImp hLink
    let qs := mmapZoleanBusBlocks env.sponge zEnv P₁ salt₁ ++
              mmapObjBusBlocks env.sponge zEnv constId loQuad hiQuad salt
    rcases collisionAmong_or_injOn env.sponge (· ∈ qs) with hCol | hInj
    · exact Or.inl hCol
    · refine Or.inr ?_
      have hEh := rv64PredExprHashDirect_eq_exprHash env.sponge zEnv constId hNoCtor (hashPair env.sponge loQuad hiQuad)
      have hBusEq : rv64BusCommit48 env.sponge schemaZoleanPropV1 (exprHash env.sponge zEnv P₁) salt₁ =
          rv64BusCommit48 env.sponge schemaZoleanPropV1
            (exprHash env.sponge zEnv (rv64PredExpr constId (hashPair env.sponge loQuad hiQuad))) salt := by
        rw [← hEh, hBusAuth]; exact hLink
      obtain ⟨_, hExprHashEq, _⟩ := rv64BusCommit48_inj_on hInj
        (fun b hb => List.mem_append_left _ (by simp [mmapZoleanBusBlocks, hb]))
        (fun b hb => List.mem_append_right _ (by simp [mmapObjBusBlocks, hb])) hBusEq
      have hP₁Eq : P₁ = rv64PredExpr constId (hashPair env.sponge loQuad hiQuad) :=
        exprHash_inj_on hInj zEnv
          (fun b hb => List.mem_append_left _ (by simp [mmapZoleanBusBlocks, hb]))
          (fun b hb => List.mem_append_right _ (by simp [mmapObjBusBlocks, hb]))
          hbP₁ (rv64PredExpr_bounded64 constId hIdLt _) hExprHashEq
      refine ⟨hP₁Eq, fun pfHyp hHyp => ?_⟩
      rw [hP₁Eq] at hImp
      have happ := PanZk.ZkLean.HasType.app hImp hHyp
      have hinst : PanZk.ZkLean.Expr.inst1 Q pfHyp = Q :=
        PanZk.ZkLean.Expr.instAt_of_range_le Q 0 pfHyp (by omega)
      rw [hinst] at happ
      exact happ

/-- **Negative Tooth (`tooth_mmap_forged_bus_digest_rejected`):**
Mutating any word of an `MmapVerifiedProofData` object `(lo₂, hi₂) ≠ (lo₁, hi₁)` strictly alters
`rv64BusCommit48` and `rv64SettledRoot`, or exhibits a located collision among the finite sponge
blocks queried by the two bus commitments and settled roots! -/
theorem tooth_mmap_forged_bus_digest_rejected {H : Sponge64}
    (zEnv : PanZk.ZkLean.Env) (constId : Nat)
    (hIdLt : constId < 2 ^ 64) (hNoCtor : isCtorConst zEnv constId = false)
    (pre post progDig ev : Hash256) (a0 : BitVec 64) (pC48 : Hash384)
    (lo₁ hi₁ lo₂ hi₂ s₁ s₂ : Hash256)
    (hTamper : lo₁ ≠ lo₂ ∨ hi₁ ≠ hi₂) :
    let c₁ := rv64BusCommit48 H schemaZoleanPropV1
      (rv64PredExprHashDirect H (BitVec.ofNat 64 constId) (hashPair H lo₁ hi₁)) s₁
    let c₂ := rv64BusCommit48 H schemaZoleanPropV1
      (rv64PredExprHashDirect H (BitVec.ofNat 64 constId) (hashPair H lo₂ hi₂)) s₂
    (c₁ ≠ c₂ ∧
     rv64SettledRoot H pre post progDig ev a0 c₁ pC48 ≠
     rv64SettledRoot H pre post progDig ev a0 c₂ pC48) ∨
    CollisionAmong H
      (· ∈ mmapObjBusBlocks H zEnv constId lo₁ hi₁ s₁ ++
           mmapObjBusBlocks H zEnv constId lo₂ hi₂ s₂ ++
           rv64SettledRootBlocks H pre post progDig ev a0 c₁ pC48 ++
           rv64SettledRootBlocks H pre post progDig ev a0 c₂ pC48) := by
  dsimp only
  let c₁ := rv64BusCommit48 H schemaZoleanPropV1
    (rv64PredExprHashDirect H (BitVec.ofNat 64 constId) (hashPair H lo₁ hi₁)) s₁
  let c₂ := rv64BusCommit48 H schemaZoleanPropV1
    (rv64PredExprHashDirect H (BitVec.ofNat 64 constId) (hashPair H lo₂ hi₂)) s₂
  let qs := mmapObjBusBlocks H zEnv constId lo₁ hi₁ s₁ ++
            mmapObjBusBlocks H zEnv constId lo₂ hi₂ s₂ ++
            rv64SettledRootBlocks H pre post progDig ev a0 c₁ pC48 ++
            rv64SettledRootBlocks H pre post progDig ev a0 c₂ pC48
  rcases collisionAmong_or_injOn H (· ∈ qs) with hCol | hInj
  · exact Or.inr hCol
  · refine Or.inl ?_
    have hcNe : c₁ ≠ c₂ := by
      intro heq
      dsimp only [c₁, c₂] at heq
      rw [rv64PredExprHashDirect_eq_exprHash H zEnv constId hNoCtor,
          rv64PredExprHashDirect_eq_exprHash H zEnv constId hNoCtor] at heq
      obtain ⟨_, hEh, _⟩ := rv64BusCommit48_inj_on hInj
        (fun b hb => by simp [qs, mmapObjBusBlocks, hb])
        (fun b hb => by simp [qs, mmapObjBusBlocks, hb]) heq
      have hE := exprHash_inj_on hInj zEnv
        (fun b hb => by simp [qs, mmapObjBusBlocks, hb])
        (fun b hb => by simp [qs, mmapObjBusBlocks, hb])
        (rv64PredExpr_bounded64 constId hIdLt _)
        (rv64PredExpr_bounded64 constId hIdLt _) hEh
      unfold rv64PredExpr at hE
      have h3 := PanZk.ZkLean.Expr.app.inj hE
      have h2 := PanZk.ZkLean.Expr.app.inj h3.1
      have h1 := PanZk.ZkLean.Expr.app.inj h2.1
      have h0 := PanZk.ZkLean.Expr.app.inj h1.1
      have w0 : (hashPair H lo₁ hi₁).1 = (hashPair H lo₂ hi₂).1 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h0.2)
      have w1 : (hashPair H lo₁ hi₁).2.1 = (hashPair H lo₂ hi₂).2.1 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h1.2)
      have w2 : (hashPair H lo₁ hi₁).2.2.1 = (hashPair H lo₂ hi₂).2.2.1 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h2.2)
      have w3 : (hashPair H lo₁ hi₁).2.2.2 = (hashPair H lo₂ hi₂).2.2.2 :=
        BitVec.eq_of_toNat_eq (expr_lit_natVal_eq h3.2)
      obtain ⟨hlo, hhi⟩ := hInj.hashPair_inj
        (by simp [qs, mmapObjBusBlocks])
        (by simp [qs, mmapObjBusBlocks])
        (hash256_ext_rv w0 w1 w2 w3)
      rcases hTamper with hne | hne <;> exact hne (by assumption)
    refine ⟨hcNe, fun hst => hcNe (rv64SettledRoot_inj_on hInj
      (fun b hb => by simp [qs, c₁, hb])
      (fun b hb => by simp [qs, c₂, hb]) hst).2.2.2.2.2.1⟩

/-! ### Circuit-Level Negative `#tooth` Refuters on `rv64ImGptBook` Regions (`evalSrc`) -/

/-- Canonical `DIVU` 32-bit RISC-V instruction word `divu x1, x2, x3` (`0x023150B3`). -/
def instDivu : BitVec 64 := 0x0231_50B3#64
/-- Canonical `LD` 32-bit RISC-V instruction word `ld x5, 0(x12)` (`0x00063283`). -/
def instLd0  : BitVec 64 := 0x0006_3283#64
/-- Canonical `SD` 32-bit RISC-V instruction word `sd x6, 0(x12)` (`0x00663023`). -/
def instSd0  : BitVec 64 := 0x0066_3023#64

/-- **Circuit Negative Tooth 1 (`tooth_sem_divu_remainder_overflow_traps`):**
On `rv64MulDivSrc` (`R_4` of `rv64ImGptBook`), `DIVU(17, 5)` accepts honest `(q = 3, r = 2)` with
`status = 0 ∧ ret = 3`, whereas forged remainder-overflow witness `(q = 2, r = 7)` (`5*2 + 7 = 17`
holds, `r = 7 ≥ 5` overflows!) **unconditionally traps** (`status = 2#64`)! -/
theorem tooth_sem_divu_remainder_overflow_traps :
    let honestOut := evalSrc rv64MulDivSrc instDivu 0#64 10#64 [] [[17#64, 5#64], [3#64, 2#64]]
    let forgedOut := evalSrc rv64MulDivSrc instDivu 0#64 10#64 [] [[17#64, 5#64], [2#64, 7#64]]
    honestOut.status = 0#64 ∧ honestOut.ret = 3#64 ∧
    forgedOut.status = 2#64 := by
  simp only [rv64MulDivSrc, SemM.region, region_eq_direct]
  decide +kernel

/-- Concrete arena oracle replies representing `sampleGptSpace` at `gptRootPtr = 10`, leaf table
at `20` (slot 1 `.text` at `24`, slot 2 `TwistRam` at `28`, slot 3 `MmapVerifiedProofData` at `32`
with leaf guard `0x42` and zero-copy proof word `0xCAFE_BABE_1234_5678` at cell `128`). -/
def sampleGptArena : Heap
  | 0#64  => (0x0000_7F03_0004_2000#64, 0xDEAD#64) -- `(rs1Val = mmap vaddr, rs2Val)`
  | 1#64  => (10#64, 6#64)                         -- `(gptRootPtr = 10, ctxPair = 6)`
  | 2#64  => (0x0000_7F03_0004_3000#64, 0xDEAD#64) -- leaf-guard-corrupted `vaddr` (`0x43 ≠ 0x42`)
  | 3#64  => (10#64, 6#64)
  | 4#64  => (0x0000_7F01_0000_0000#64, 0#64)      -- `.text` `vaddr` (lacks `CAP_INVOKE`!)
  | 5#64  => (10#64, 0#64)
  | 6#64  => (8#64, 0#64)                          -- `(evAccPtr = 8, twistOldWord = 0)`
  | 8#64  => (1#64, 2#64)
  | 9#64  => (3#64, 4#64)
  | 10#64 => (0xFE0#64, 29#64)                     -- `rootGuard = 0xFE0`, `rgBits = 29`
  | 11#64 => (3#64, 0x1F#64)                       -- `rrBits = 3`, `rRights = allRights`
  | 12#64 => (20#64, 8#64)                         -- `leafTblPtr = 20`, `numSlots = 8`
  | 13#64 => (0#64, 0#64)
  | 24#64 => (0#64, 20#64)                         -- slot 1 (`.text`): `lg=0, lgBits=20`
  | 25#64 => (12#64, protExec ||| mapVerifiedData) -- `lrBits=12, rights=EXEC|VERIFIED`
  | 26#64 => (1#64, 64#64)                         -- `kind=1 (Mmap)`, `base=64`
  | 27#64 => (32#64, 0#64)
  | 32#64 => (0x42#64, 20#64)                      -- slot 3 (`MmapProofData`): `lg=0x42, lgBits=20`
  | 33#64 => (12#64, protRead ||| mapVerifiedData) -- `lrBits=12, rights=READ|VERIFIED` (NO WRITE!)
  | 34#64 => (1#64, 128#64)                        -- `kind=1 (Mmap)`, `base=128`
  | 35#64 => (8#64, 40#64)
  | 128#64 => (0xCAFE_BABE_1234_5678#64, 0x9999#64) -- zero-copy proof word 0 & word 1!
  | _     => (0#64, 0#64)

def mmapLoadOkReplies : List Reply :=
  [ [0x0000_7F03_0004_2000#64, 0xDEAD#64], [10#64, 6#64]
  , [8#64, 0#64]
  , [1#64, 2#64], [3#64, 4#64]
  , [0xFE0#64, 29#64], [3#64, 0x1F#64]
  , [20#64, 8#64], [0#64, 0#64]
  , [0x42#64, 20#64], [12#64, protRead ||| mapVerifiedData]
  , [1#64, 128#64], [8#64, 40#64]
  , [0xCAFE_BABE_1234_5678#64, 0x9999#64]
  , [200#64] ]

def mmapLoadBadGuardReplies : List Reply :=
  [ [0x0000_7F03_0004_3000#64, 0xDEAD#64], [10#64, 6#64]
  , [8#64, 0#64]
  , [1#64, 2#64], [3#64, 4#64]
  , [0xFE0#64, 29#64], [3#64, 0x1F#64]
  , [20#64, 8#64], [0#64, 0#64]
  , [0x42#64, 20#64], [12#64, protRead ||| mapVerifiedData]
  , [1#64, 128#64], [8#64, 40#64] ]

-- The source evaluator appends to a list and then looks up old wires by
-- absolute index. Replaying the 919 instructions of the load/store region
-- literally keeps all those list prefixes in the kernel's reduction cache.
-- Keep the same ESt and a base-2^64 index of its wires alongside it.
namespace WireCache

private def pack : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2^64 * pack xs

private theorem pack_append (xs ys : List (BitVec 64)) :
    pack (xs ++ ys) = pack xs + (2^64)^xs.length * pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.cons_append, pack, ih, Nat.mul_add, List.length_cons,
      Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc]

private theorem get_pack (xs : List (BitVec 64)) (i : Nat) :
    BitVec.ofNat 64 (pack xs / (2^64)^i) = xs.getD i 0#64 := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    cases i with
    | zero =>
      apply BitVec.eq_of_toNat_eq
      simp [pack, Nat.mod_eq_of_lt x.isLt]
    | succ i =>
      rw [List.getD_cons_succ, ← ih, Nat.pow_succ', ← Nat.div_div_eq_div_mul, pack,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

private structure Cache where
  es : ESt
  n : Nat
  words : Nat

private def cache (es : ESt) : Cache := ⟨es, es.vals.length, pack es.vals⟩

private def read (s : Cache) (i : Nat) := BitVec.ofNat 64 (s.words / (2^64)^i)

private def extend (s : Cache) (d : ESt) : Cache :=
  ⟨{d with vals := s.es.vals ++ d.vals}, s.n + d.vals.length, s.words + (2^64)^s.n * pack d.vals⟩

private theorem extend_cache (es d : ESt) :
    extend (cache es) d = cache {d with vals := es.vals ++ d.vals} := by
  simp only [extend, cache, pack_append, List.length_append]

private theorem read_cache (es : ESt) (i : Nat) : read (cache es) i = es.v i :=
  get_pack es.vals i

-- Run effect primitives on an empty output buffer and append just the
-- new words. Operations outside the fragment fall back to the evaluator.
private def step (s : Cache) (op : SOp) : Cache :=
  let v := read s
  let e := {s.es with vals := []}
  match op with
  | .const c => extend s (e.push c)
  | .xor a b => extend s (e.push (v a ^^^ v b))
  | .not a => extend s (e.push (~~~v a))
  | .and a b => extend s (e.push (v a &&& v b))
  | .or a b => extend s (e.push (v a ||| v b))
  | .shift a sh => extend s (e.push (sh.eval (v a)))
  | .add a b => extend s (e.push (v a + v b))
  | .sub a b => extend s (e.push (v a - v b))
  | .ltu a b => extend s (e.push (maskOf (decide ((v a).toNat < (v b).toNat))))
  | .isZero a => extend s (e.push (maskOf (decide (v a = 0#64))))
  | .neZero a => extend s (e.push (maskOf (decide (v a ≠ 0#64))))
  | .bit0 a => extend s (e.push (maskOf ((v a).getLsbD 0)))
  | .mux m t f => extend s (e.push (if (v m).getLsbD 0 then v t else v f))
  | .trap c => extend s (trapOp (e.runs (v c)) e)
  | .consRead c p => extend s (readOp (e.runs (v c)) (v p) e)
  | .consAlloc c f g => extend s (allocOp (e.runs (v c)) [(v f, v g)] e)
  | .hashRead c p => extend s (hashReadOp (e.runs (v c)) (v p) e)
  | .hashAlloc c a b d f => extend s (allocOp (e.runs (v c)) [(v a, v b), (v d, v f)] e)
  | .hash c ins => extend s (hashOp (e.runs (v c)) (ins.map v) e)
  | op => cache (estep s.es op)

private theorem step_cache (es : ESt) (op : SOp) :
    step (cache es) op = cache (estep es op) := by
  have h : read (cache es) = es.v := funext (read_cache es)
  cases op <;> simp only [step, h, extend_cache] <;> try rfl
  case trap c | consRead c _ | consAlloc c _ _ | hashRead c _ |
       hashAlloc c _ _ _ _ | hash c _ =>
    have hr : ESt.runs {es with vals := []} (es.v c) = es.runs (es.v c) := rfl
    simp only [estep, show (cache es).es = es from rfl, hr]
    cases es.runs (es.v c) <;>
      simp only [trapOp, readOp, allocOp, hashReadOp, hashOp, ESt.push, ESt.pushAll,
        ESt.ask, ESt.reply, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]

private theorem replay (ops : List SOp) (es : ESt) :
    ops.foldl step (cache es) = cache (evalSOps ops es) := by
  induction ops generalizing es with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, step_cache, ih, evalSOps_cons]

private theorem status_eq (src : SemSrc) (a b f : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply)
    (h : src.ops.all SOp.noField = true) :
    (evalSrc src a b f cs rs).status =
    (src.ops.foldl step (cache (einit src a b f cs rs))).es.status := by
  unfold evalSrc
  rw [foldl_estepX_eq_evalSOps src.ops (List.all_eq_true.mp h), replay]
  rfl

end WireCache

set_option maxRecDepth 32768

/-- **Circuit Negative Tooth 2 (`tooth_sem_guard_mismatch_traps`):**
On `rv64GptLoadStoreSrc` (`R_5` of `rv64ImGptBook`), `LD` from `0x0000_7F03_0004_2000` (valid root
& leaf guards) succeeds (`status = 0`) with zero-copy arena read, while `0x0000_7F03_0004_3000`
(1-bit leaf guard mismatch `0x43 ≠ 0x42`) **traps** (`status = 2#64`)! -/
theorem tooth_sem_guard_mismatch_traps :
    (evalSrc rv64GptLoadStoreSrc instLd0 0#64 10#64 [] mmapLoadOkReplies).status = 0#64 ∧
    (evalSrc rv64GptLoadStoreSrc instLd0 2#64 10#64 [] mmapLoadBadGuardReplies).status = 2#64 := by
  simp only [rv64GptLoadStoreSrc, SemM.region, region_eq_direct]
  constructor <;> rw [WireCache.status_eq] <;> decide +kernel

/-- **Circuit Tooth 3 (`tooth_sem_x0_overwrite_immune`):**
Running `rv64StaticBbDemoSrc` (`R_8`, whose first instruction is `ADDI x0, a0, 999` followed by
`ADD a0, t2, x0`) matches `evalBbSteps demoStaticBb` with `x0 = 0#64` preserved identically! -/
theorem tooth_sem_x0_overwrite_immune :
    let (regsOut, pcOut) := evalBbSteps demoStaticBb (initBbRegs 5#64 3#64) 0x0000_7F01_0000_0000#64
    let out := evalSrc rv64StaticBbDemoSrc 5#64 3#64 10#64 [] [[200#64]]
    readReg regsOut 0 = 0#64 ∧
    out.status = 0#64 ∧
    out.log = [(.alloc [(readReg regsOut 10, readReg regsOut 11), (readReg regsOut 12, pcOut)], [200#64])] := by
  simp only [rv64StaticBbDemoSrc, SemM.region, region_eq_direct]
  decide +kernel

#assert_std_axioms mmap_object_reads

end PanZk.Zkvm.Rv64ImGptMmap

#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.gptTranslate_guard_skip_sound
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.gptTranslate_capability_no_ambient_authority
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.rv64BusCommit48_inj
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.mmapObjDigest48_words_inj
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.rv64PredExprHashDirect_eq_exprHash
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.rv64SettledRoot_inj
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.rv64ImGptBook_anchors_ok
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.liftRv64BasicBlock_refines_steps
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.mmap_verified_proof_object_bus_sound
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_mmap_forged_bus_digest_rejected
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_sem_divu_remainder_overflow_traps
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_sem_guard_mismatch_traps
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_sem_x0_overwrite_immune

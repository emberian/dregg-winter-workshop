-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.PqSmartWalletDecoded
import PanZk.Bushel.SolanaSquaredInterop
import PanZk.Bushel.TabStepEmit
import PanZk.Bushel.CallTree
import PanZk.Zkvm.WordSlab
import Dsig.Emit.MlDsa65ResidueSound
import Dsig.Piop.PiopZkSoundMain
import Dsig.Piop.SlabExtractorBridge
import Dsig.CallTree.PublicDecisionSound
import Dsig.Tactics.StdAxioms

/-!
# Extraction producers for Bushel `KnownAt`, `Hosted`, and `CallTree.VerifierSound`

Connects the DSIG ZK PIOP extractor (`Dsig.Piop.ZkSound.piop_zk_extract`,
`Dsig.Piop.SlabExtractorBridge.slab_circuit_knowledge_soundness_bridge`), the ML-DSA-65 residue
descriptor (`Dsig.Emit.MlDsa.mlDsa65Residue_sound_witness`), the compiled tab-escrow step
(`PanZk.Bushel.Examples.tab_step_circuit_refines`), and the call-tree JSON/policy descriptors
(`Dsig.CallTree.Authorization`, `Dsig.CallTree.PublicDecisionSound`) to the four Bushel
proof-extraction premises:

1. **`PqSmartWallet.DecodedBatchProof.KnownAt` and `PqSmartWallet.BatchProof.KnownAt`**:
   `mldsa65Decoded_of_zk_residue` extracts a FIPS 204 Algorithm 8 decoded signature from an
   accepting `RunGoodZk` proof over `mlDsa65ResidueDescriptor`; `zkResidueDecodedBatchProof`
   packages per-call per-signer residue proofs and proves `DecodedBatchProof.KnownAt` and
   `BatchProof.KnownAt` (via `toBatchProof_knownAt` / FIPS 204 `sigEncode`), discharging
   `stripped_run_sound_decoded` and `stripped_run_sound`.
2. **`SolanaSquaredInterop.Hosted`**:
   `hosted_of_zk_slab` and `hosted_of_word_circuit_zk_slab` prove `Hosted` for a leg backend backed
   by `ZkSlab` PIOP extraction (`SlabExtractorBridge` + `WordSlab.toSlab?_sat`), discharging
   `home_kept` (`home_kept_of_zk_slab`), with `tab_step_of_zk_slab` instantiating the compiled
   `TabStepEmit` circuit.
3. **`AgentContinuation.CallTree.VerifierSound`**:
   `authorized_of_zk_json_piop` extracts `Sat callTreeJsonDescriptor d.pub Chat` from `RunGoodZk`
   on `callTreeJsonDescriptor` via `piop_zk_extract` and combines it with `PublicDecisionSound`
   (`capOk64_iff`, `validId_iff`) to establish `Authorized`, proving `VerifierSound`
   (`verifierSound_of_zk_piop`) and discharging `authorized_write`, `paid_amount`,
   `Notice.exact_report`, and `Notice.unique_header`.
-/

namespace PanZk.Bushel.ProofExtraction

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.BinField Dsig.Ir Dsig.Piop Dsig.Piop.ZkSound CommRingOps
open Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.Twist
open Dsig.Piop.SlabExtractorBridge

set_option autoImplicit false

/-! ## 1. `PqSmartWallet`: `DecodedBatchProof.KnownAt` and `BatchProof.KnownAt` from `mlDsa65ResidueDescriptor` -/

section WalletResidue

open PanZk.Bushel.PqSmartWallet
open Dsig.Emit.MlDsa

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- **Single-signer ZK residue extraction.**
An accepting `RunGoodZk` proof over `mlDsa65ResidueDescriptor` above `zkErr / |S|` whose public
columns match `pk` and the wallet-domain `muOf` extracts a decoded signature `(ctildeOf, zResOf,
hintOf)` accepted by `mldsa65Decoded` (FIPS 204 Algorithm 8). -/
theorem mldsa65Decoded_of_zk_residue
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor mlDsa65ResidueDescriptor = .ok ())
    (hvalEv : validateEvalChecks mlDsa65ResidueDescriptor = .ok ())
    (K : Nat) (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (pk msg : Bytes) (hpk : pk.length = 1952)
    (aHat A : Nat → Nat → Nat → Nat) (hExpand : expandA (pk.take 32) = some aHat)
    (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
    (prover : List F → Nat → List F)
    (hA : PublicAResidue pub aHat A)
    (hT : PublicT1Residue pub (pkT1 pk))
    (hmu : PublicMu pub (muOf pk ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ msg)))
    (hmany : zkErr mlDsa65ResidueDescriptor K * S.length ^ numChallengesZk mlDsa65ResidueDescriptor
      < ((tuples S (numChallengesZk mlDsa65ResidueDescriptor)).filter
        (RunGoodZk ι limb mlDsa65ResidueDescriptor pub Chat Gc Psi prover K)).length * S.length) :
    mldsa65Decoded pk msg ⟨ctildeOf pub Chat, zResOf pub Chat, hintOf pub Chat⟩ := by
  have hsat : SatEval mlDsa65ResidueDescriptor pub Chat :=
    piop_zk_extract ι limb mlDsa65ResidueDescriptor pub Chat Gc Psi prover K hι hval hvalEv rfl
      hK S hS hmany
  exact ⟨hpk, aHat, hExpand,
    mlDsa65Residue_sound_witness hsat aHat A (pkT1 pk)
      (muOf pk ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ msg)) hA hT hmu⟩

/-- Pure data for one signer's committed `mlDsa65ResidueDescriptor` PIOP instance inside a stripped
wallet batch proof. No clear decoded signature bytes are stored: `extractSig` reads the signature
off the committed table `Chat`. -/
structure ZkResidueEntry (F : Type) where
  pos : Nat
  pub : TableAssignment
  Chat : TableAssignment
  Gc : Nat → Nat → Nat → Fp61
  Psi : Nat → Nat → Nat → Fp61
  prover : List F → Nat → List F

/-- Read the decoded signature out of one committed `mlDsa65ResidueDescriptor` table. -/
def ZkResidueEntry.extractSig (e : ZkResidueEntry F) : Nat × DecSig :=
  (e.pos, ⟨ctildeOf e.pub e.Chat, zResOf e.pub e.Chat, hintOf e.pub e.Chat⟩)

/-- Structural checks the batch verifier runs on the public statements and signer positions. -/
def checkResidueQuorum (t : AuthTx) (es : List (ZkResidueEntry F)) : Bool :=
  decide t.msg.Fits && decide (t.need ≤ es.length) && distinct (es.map ZkResidueEntry.pos) &&
    es.all fun e => (t.keyset.devices[e.pos]?).isSome

def checkResidueBatch : List (Option AuthTx) → List (List (ZkResidueEntry F)) → Bool
  | [], [] => true
  | none :: sts, _ :: ess => checkResidueBatch sts ess
  | some t :: sts, es :: ess => checkResidueQuorum t es && checkResidueBatch sts ess
  | _, _ => false

/-- The `DecodedBatchProof` backed by committed `mlDsa65ResidueDescriptor` PIOP proofs. -/
def zkResidueDecodedBatchProof (F : Type) : DecodedBatchProof (List (List (ZkResidueEntry F))) where
  verify := checkResidueBatch
  extract _ π := π.map fun es => es.map ZkResidueEntry.extractSig

/-- **Producer for `DecodedBatchProof.KnownAt` from `mlDsa65ResidueDescriptor` ZK PIOP proofs.**
Given a batch of committed residue proofs where every accepted entry's public columns match the
device key and wallet message and its `RunGoodZk` acceptance rate exceeds `zkErr / |S|`,
`zkResidueDecodedBatchProof` satisfies `DecodedBatchProof.KnownAt`. -/
theorem decodedBatchProof_knownAt_of_zk_residue
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor mlDsa65ResidueDescriptor = .ok ())
    (hvalEv : validateEvalChecks mlDsa65ResidueDescriptor = .ok ())
    (K : Nat) (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (sts : List (Option AuthTx)) (π : List (List (ZkResidueEntry F)))
    (hEntries : ∀ (i : Nat) (t : AuthTx) (es : List (ZkResidueEntry F)),
      sts[i]? = some (some t) → π[i]? = some es →
      ∀ e ∈ es, ∀ pk, t.keyset.devices[e.pos]? = some pk →
        pk.length = 1952 ∧
        ∃ aHat A, expandA (pk.take 32) = some aHat ∧
          PublicAResidue e.pub aHat A ∧ PublicT1Residue e.pub (pkT1 pk) ∧
          PublicMu e.pub (muOf pk ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ encodeAuth t.msg)) ∧
          zkErr mlDsa65ResidueDescriptor K * S.length ^ numChallengesZk mlDsa65ResidueDescriptor
            < ((tuples S (numChallengesZk mlDsa65ResidueDescriptor)).filter
              (RunGoodZk ι limb mlDsa65ResidueDescriptor e.pub e.Chat e.Gc e.Psi e.prover K)).length * S.length) :
    (zkResidueDecodedBatchProof F).KnownAt sts π := by
  intro hv
  change checkResidueBatch sts π = true at hv
  induction sts generalizing π with
  | nil =>
    cases π with
    | nil => trivial
    | cons _ _ => cases hv
  | cons st sts ih =>
    cases π with
    | nil => cases st <;> cases hv
    | cons es ess =>
      cases st with
      | none =>
        refine ⟨trivial, ih ess (fun i t es' hs hp => hEntries (i + 1) t es' hs hp) hv⟩
      | some t =>
        simp only [checkResidueBatch, checkResidueQuorum, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hv
        obtain ⟨⟨⟨⟨hfit, hneed⟩, hdist⟩, hdev⟩, hrest⟩ := hv
        refine ⟨⟨hfit, ?_, ?_, ?_⟩, ih ess (fun i t' es' hs hp => hEntries (i + 1) t' es' hs hp) hrest⟩
        · simpa [List.length_map] using hneed
        · simpa [List.map_map, Function.comp_def, ZkResidueEntry.extractSig] using hdist
        · intro p hp
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          have hsome := hdev e he
          cases hpk_eq : t.keyset.devices[e.pos]? with
          | none => simp [hpk_eq] at hsome
          | some pk =>
            obtain ⟨hpk, aHat, A, hExp, hA, hT, hmu, hmany⟩ :=
              hEntries 0 t es rfl rfl e he pk hpk_eq
            exact ⟨pk, hpk_eq, mldsa65Decoded_of_zk_residue ι limb hι hval hvalEv K hK S hS
              pk (encodeAuth t.msg) hpk aHat A hExp e.pub e.Chat e.Gc e.Psi e.prover hA hT hmu hmany⟩

/-- **Producer for `BatchProof.KnownAt` from `mlDsa65ResidueDescriptor` ZK PIOP proofs** (encoding
every extracted decoded signature with FIPS 204 `sigEncode`). -/
theorem batchProof_knownAt_of_zk_residue
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor mlDsa65ResidueDescriptor = .ok ())
    (hvalEv : validateEvalChecks mlDsa65ResidueDescriptor = .ok ())
    (K : Nat) (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (sts : List (Option AuthTx)) (π : List (List (ZkResidueEntry F)))
    (hEntries : ∀ (i : Nat) (t : AuthTx) (es : List (ZkResidueEntry F)),
      sts[i]? = some (some t) → π[i]? = some es →
      ∀ e ∈ es, ∀ pk, t.keyset.devices[e.pos]? = some pk →
        pk.length = 1952 ∧
        ∃ aHat A, expandA (pk.take 32) = some aHat ∧
          PublicAResidue e.pub aHat A ∧ PublicT1Residue e.pub (pkT1 pk) ∧
          PublicMu e.pub (muOf pk ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ encodeAuth t.msg)) ∧
          zkErr mlDsa65ResidueDescriptor K * S.length ^ numChallengesZk mlDsa65ResidueDescriptor
            < ((tuples S (numChallengesZk mlDsa65ResidueDescriptor)).filter
              (RunGoodZk ι limb mlDsa65ResidueDescriptor e.pub e.Chat e.Gc e.Psi e.prover K)).length * S.length) :
    (zkResidueDecodedBatchProof F).toBatchProof.KnownAt sts π :=
  DecodedBatchProof.toBatchProof_knownAt
    (decodedBatchProof_knownAt_of_zk_residue ι limb hι hval hvalEv K hK S hS sts π hEntries)

/-- **End-to-end stripped wallet batch soundness from `mlDsa65ResidueDescriptor` ZK PIOP proofs**,
discharging `stripped_run_sound_decoded` with zero `KnownAt` premise. -/
theorem stripped_run_sound_of_zk_residue
    {C : Ctx} (hsv : C.sv = mldsa65)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor mlDsa65ResidueDescriptor = .ok ())
    (hvalEv : validateEvalChecks mlDsa65ResidueDescriptor = .ok ())
    (K : Nat) (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    {s t : Sys} {cs : List Call} {sts : List (Option AuthTx)} {π : List (List (ZkResidueEntry F))}
    (hrun : runStripped C s cs = some (t, sts))
    (hv : (zkResidueDecodedBatchProof F).verify sts π = true)
    (hEntries : ∀ (i : Nat) (tx : AuthTx) (es : List (ZkResidueEntry F)),
      sts[i]? = some (some tx) → π[i]? = some es →
      ∀ e ∈ es, ∀ pk, tx.keyset.devices[e.pos]? = some pk →
        pk.length = 1952 ∧
        ∃ aHat A, expandA (pk.take 32) = some aHat ∧
          PublicAResidue e.pub aHat A ∧ PublicT1Residue e.pub (pkT1 pk) ∧
          PublicMu e.pub (muOf pk ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ encodeAuth tx.msg)) ∧
          zkErr mlDsa65ResidueDescriptor K * S.length ^ numChallengesZk mlDsa65ResidueDescriptor
            < ((tuples S (numChallengesZk mlDsa65ResidueDescriptor)).filter
              (RunGoodZk ι limb mlDsa65ResidueDescriptor e.pub e.Chat e.Gc e.Psi e.prover K)).length * S.length) :
    let aps := ((zkResidueDecodedBatchProof F).extract sts π).map DecApproval.encode
    BatchRel mldsa65 sts aps ∧ aps.length = cs.length ∧
      runSigned C s (List.zipWith Call.withAp cs aps) = some t :=
  stripped_run_sound_decoded hsv (zkResidueDecodedBatchProof F) hrun
    (decodedBatchProof_knownAt_of_zk_residue ι limb hι hval hvalEv K hK S hS sts π hEntries) hv

end WalletResidue

/-! ## 2. `SolanaSquaredInterop.Hosted` from `ZkSlab` PIOP extraction & compiled Bushel circuits -/

section InteropHosted

open PanZk.Bushel.SolanaSquaredInterop
open PanZk.Bushel.Examples
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Action LegStatement VkAccount)
open PanZk.Zkvm.WordCompile (WordCircuit)
open PanZk.Zkvm.WordSlab (toSlab? toSlab?_sat)

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- **Producer for `SolanaSquaredInterop.Hosted` from `ZkSlab` PIOP extraction.**
Any leg backend whose accepted proofs at `vk` carry an un-cheated `ZkSlab` PIOP proof of a
sound `SlabCircuit` `c` (`c.Sat (pubOf st) w → K.Says st (openWit st w)`) satisfies `Hosted`. -/
theorem hosted_of_zk_slab {B : BushelSpec} {P : Type}
    (be : Backend P) (K : Host B) (vk : Digest50)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (c : SlabCircuit) (hwf : c.WF) (plan : SlabPlan) (hplan : plan.Lowers c)
    (pubOf : LegStatement → List (BitVec 64))
    (hlen : ∀ st, (pubOf st).length = c.pubIoWords.length)
    (wTableOf : LegStatement → P → Nat → GF2_64)
    (openWit : LegStatement → (Nat → BitVec 64) → Session B)
    (hSound : ∀ st w, c.Sat (pubOf st) w → K.Says st (openWit st w))
    (hProof : ∀ st prf, be.leg vk st prf = true →
      ∃ (desc : CanonicalDescriptor) (pub Chat : TableAssignment)
        (Gc Psi : Nat → Nat → Nat → Fp61) (prover : List F → Nat → List F) (K_grp : Nat),
        SlabPiopCompilation c plan desc pub Chat (pubOf st) (wTableOf st prf) ∧
        validateDescriptor desc = .ok () ∧ validateEvalChecks desc = .ok () ∧
        desc.secondPhase = none ∧ dzkOf (3 + max K_grp 1) + 1 ≤ p61 ∧
        zkErr desc K_grp * S.length ^ numChallengesZk desc
          < ((tuples S (numChallengesZk desc)).filter
            (RunGoodZk ι limb desc pub Chat Gc Psi prover K_grp)).length * S.length) :
    Hosted be K (fun _ st prf => openWit st (extractedSlabWitness plan (wTableOf st prf))) vk := by
  intro st prf hleg
  obtain ⟨desc, pub, Chat, Gc, Psi, prover, K_grp, comp, hval, hvalEv, hp2, hK, hmany⟩ :=
    hProof st prf hleg
  have hsat := slab_circuit_knowledge_soundness_bridge ι limb desc pub Chat Gc Psi prover K_grp
    c hwf plan hplan (pubOf st) (hlen st) (wTableOf st prf) comp hι hval hvalEv hp2 hK S hS hmany
  exact hSound st _ hsat

/-- **Producer for `SolanaSquaredInterop.Hosted` for a compiled `WordCircuit`** lowered into a
`SlabCircuit` via `WordSlab.toSlab?`. -/
theorem hosted_of_word_circuit_zk_slab {B : BushelSpec} {P : Type}
    (be : Backend P) (K : Host B) (vk : Digest50)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (wc : WordCircuit) (ports : List Nat) (more : List SlabAndRow) (sc : SlabCircuit)
    (hToSlab : toSlab? wc ports more = some sc)
    (hwf : sc.WF) (plan : SlabPlan) (hplan : plan.Lowers sc)
    (pubOf : LegStatement → List (BitVec 64))
    (hlen : ∀ st, (pubOf st).length = sc.pubIoWords.length)
    (wTableOf : LegStatement → P → Nat → GF2_64)
    (openWit : LegStatement → (Nat → BitVec 64) → Session B)
    (hSound : ∀ st w, wc.Sat w → (∀ r ∈ more, r.Sat w) → pubOf st = ports.map w →
      K.Says st (openWit st w))
    (hProof : ∀ st prf, be.leg vk st prf = true →
      ∃ (desc : CanonicalDescriptor) (pub Chat : TableAssignment)
        (Gc Psi : Nat → Nat → Nat → Fp61) (prover : List F → Nat → List F) (K_grp : Nat),
        SlabPiopCompilation sc plan desc pub Chat (pubOf st) (wTableOf st prf) ∧
        validateDescriptor desc = .ok () ∧ validateEvalChecks desc = .ok () ∧
        desc.secondPhase = none ∧ dzkOf (3 + max K_grp 1) + 1 ≤ p61 ∧
        zkErr desc K_grp * S.length ^ numChallengesZk desc
          < ((tuples S (numChallengesZk desc)).filter
            (RunGoodZk ι limb desc pub Chat Gc Psi prover K_grp)).length * S.length) :
    Hosted be K (fun _ st prf => openWit st (extractedSlabWitness plan (wTableOf st prf))) vk :=
  hosted_of_zk_slab be K vk ι limb hι S hS sc hwf plan hplan pubOf hlen wTableOf openWit
    (fun st w hsat =>
      let ⟨hwc, hmore, hpub⟩ := (toSlab?_sat hToSlab (pubOf st) w).mp hsat
      hSound st w hwc hmore hpub)
    hProof

/-- **Concrete `TabStepEmit` circuit extraction via `ZkSlab` PIOP.**
Connects `SlabExtractorBridge.slab_circuit_knowledge_soundness_bridge`, `WordSlab.toSlab?_sat`,
and `PanZk.Bushel.Examples.tab_step_circuit_refines`: an accepting `ZkSlab` proof of the lowered
total-step circuit extracts a word trace whose 12 output memory cells decode to `tabStep c s o`. -/
theorem tab_step_of_zk_slab
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (ports : List Nat) (more : List SlabAndRow) (sc : SlabCircuit)
    (hToSlab : toSlab? (opCircuit tabStepSrc tabStepBody) ports more = some sc)
    (hwf : sc.WF) (plan : SlabPlan) (hplan : plan.Lowers sc)
    (desc : CanonicalDescriptor) (pub Chat : TableAssignment)
    (Gc Psi : Nat → Nat → Nat → Fp61) (prover : List F → Nat → List F) (K_grp : Nat)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = sc.pubIoWords.length)
    (wTable : Nat → GF2_64)
    (compilation : SlabPiopCompilation sc plan desc pub Chat pubIo wTable)
    (hval : validateDescriptor desc = .ok ()) (hvalEv : validateEvalChecks desc = .ok ())
    (hp2 : desc.secondPhase = none) (hK : dzkOf (3 + max K_grp 1) + 1 ≤ p61)
    (hmany : zkErr desc K_grp * S.length ^ numChallengesZk desc
      < ((tuples S (numChallengesZk desc)).filter
        (RunGoodZk ι limb desc pub Chat Gc Psi prover K_grp)).length * S.length)
    (ctx : AuthCtx) (q : TabParams) (s : TabState) (why : BitVec 64)
    (o : TabOp) (tmp : List (BitVec 64)) (clock : BitVec 64)
    (htmp : tmp.length = tabStepSrc.ntmp) (hfuel : tabStepSrc.bucket.fuel ≤ clock.toNat)
    (hin : ∀ i : Fin (PanZk.Compile.Proc.nPortsP tabStepSrc.L),
      (extractedSlabWitness plan wTable i.val).toNat =
        PanZk.Compile.Proc.encodeP tabStepSrc.L (tabStepSrc.inSt ctx q (s, why) o tmp clock) i) :
    let w := extractedSlabWitness plan wTable
    w ((opCircuit tabStepSrc tabStepBody).outputOffset + (PanZk.Compile.nPorts tabStepSrc.L + 1)) = 1#64 ∧
    ∃ cells : List (BitVec 64), cells.length = 12 ∧
      (∀ k, k < tabStepSrc.L.ncells →
        w ((opCircuit tabStepSrc tabStepBody).outputOffset + (tabStepSrc.L.nvars + k)) = cells.getD k 0) ∧
      tabDecode s cells = some (tabStep ctx s o) := by
  have hsat := slab_circuit_knowledge_soundness_bridge ι limb desc pub Chat Gc Psi prover K_grp
    sc hwf plan hplan pubIo hlen wTable compilation hι hval hvalEv hp2 hK S hS hmany
  have hwc := ((toSlab?_sat hToSlab pubIo (extractedSlabWitness plan wTable)).mp hsat).1
  exact tab_step_circuit_refines ctx q s why o tmp clock htmp hfuel _ hwc hin

/-- **Discharges `SolanaSquaredInterop.home_kept` for a sealed key backed by `ZkSlab` extraction**
with zero `Hosted` premise. -/
theorem home_kept_of_zk_slab {B : BushelSpec} {P : Type} {cfg : Config}
    (be : Backend P) (K : Host B) (vk : Digest50)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι) (S : List F) (hS : S.Nodup)
    (c : SlabCircuit) (hwf : c.WF) (plan : SlabPlan) (hplan : plan.Lowers c)
    (pubOf : LegStatement → List (BitVec 64))
    (hlen : ∀ st, (pubOf st).length = c.pubIoWords.length)
    (wTableOf : LegStatement → P → Nat → GF2_64)
    (openWit : LegStatement → (Nat → BitVec 64) → Session B)
    (hSound : ∀ st w, c.Sat (pubOf st) w → K.Says st (openWit st w))
    (hProof : ∀ st prf, be.leg vk st prf = true →
      ∃ (desc : CanonicalDescriptor) (pub Chat : TableAssignment)
        (Gc Psi : Nat → Nat → Nat → Fp61) (prover : List F → Nat → List F) (K_grp : Nat),
        SlabPiopCompilation c plan desc pub Chat (pubOf st) (wTableOf st prf) ∧
        validateDescriptor desc = .ok () ∧ validateEvalChecks desc = .ok () ∧
        desc.secondPhase = none ∧ dzkOf (3 + max K_grp 1) + 1 ≤ p61 ∧
        zkErr desc K_grp * S.length ^ numChallengesZk desc
          < ((tuples S (numChallengesZk desc)).filter
            (RunGoodZk ι limb desc pub Chat Gc Psi prover K_grp)).length * S.length)
    (shut : ∀ tx k n next auth, be.handover vk tx k n next auth = false)
    {fl : Option Digest50} {over : AssetId → Int} {k : Digest50}
    {acts : List (Action P)} {s s' : L2State}
    (run : PanZk.Zkvm.SolanaSquared.applyAll cfg be s acts = some s')
    {v : VkAccount} (at_ : PanZk.Zkvm.SolanaSquared.get k s.accounts = some (.vk v))
    {n : Nat} {x : B.State} (h : Stands K fl (· = vk) over v n x) :
    let open_ : Reading P B := fun _ st prf => openWit st (extractedSlabWitness plan (wTableOf st prf))
    ∃ w, PanZk.Zkvm.SolanaSquared.get k s'.accounts = some (.vk w) ∧
      (∃ Q, Chain be cfg K open_ k Q v w) ∧
      ∀ Q, Chain be cfg K open_ k Q v w → (∃ n' x', Stands K fl (· = vk) over w n' x') ∨ Broken K.H ((n, x) :: Q) :=
  home_kept (Keys.of_sealed
    (hosted_of_zk_slab be K vk ι limb hι S hS c hwf plan hplan pubOf hlen wTableOf openWit hSound hProof)
    shut) run at_ h

end InteropHosted

/-! ## 3. `AgentContinuation.CallTree.VerifierSound` from `callTreeJsonDescriptor` ZK PIOP extraction -/

section CallTreeExtraction

open PanZk.Bushel.AgentContinuation (Form FillStmt Outcome)
open PanZk.Bushel.AgentContinuation.CallTree
open Dsig.CallTree
open Dsig.CallTree.Authorization (Authorized Consequence Decoded Fields Kinds
  accepts_iff synth template validId)
open Dsig.CallTree.PublicDecision
open Dsig.CallTree.PublicDecisionSound

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem callTreeJson_validateEval : validateEvalChecks callTreeJsonDescriptor = .ok () := rfl
theorem callTreeJson_secondPhase : callTreeJsonDescriptor.secondPhase = none := rfl

/-- **Construct `Dsig.CallTree.Authorization.Authorized` from an accepting `callTreeJsonDescriptor`
ZK PIOP proof and the compiled public-decision checks.**
Extracts `Sat callTreeJsonDescriptor d.pub Chat` via `piop_zk_extract`, converts `capOk64` via
`capOk64_iff` + `accepts_iff`, and converts `idLen64` / `idByte8` via `validId_iff`. -/
theorem authorized_of_zk_json_piop
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor callTreeJsonDescriptor = .ok ())
    (K : Nat) (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (action : Dsig.CallTree.Authorization.PublicAction) (id : Dsig.CallTree.Authorization.CallId)
    (d : Decoded)
    (Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
    (prover : List F → Nat → List F)
    (hmany : zkErr callTreeJsonDescriptor K * S.length ^ numChallengesZk callTreeJsonDescriptor
      < ((tuples S (numChallengesZk callTreeJsonDescriptor)).filter
        (RunGoodZk ι limb callTreeJsonDescriptor d.pub Chat Gc Psi prover K)).length * S.length)
    (hcall : d.callId = id)
    (hlayout : ∀ s ∈ d.spans, ValidSegLayout "tok" "red" 256 d.pub s.1 s.2)
    (hcapSmall : d.cap < 2 ^ 64)
    (hcap : capOk64 (UInt64.ofNat d.cap) = true)
    (hopen : d.fields.status = "needs_response".toUTF8.data.toList)
    (hkind : action.kind ∈ d.kinds.values)
    (hcustLen : d.fields.customer.length < 2 ^ 64)
    (hcustOk : idLen64 (UInt64.ofNat d.fields.customer.length) = true ∧
      ∀ b ∈ d.fields.customer, idByte8 b = true)
    (hchgLen : d.fields.charge.length < 2 ^ 64)
    (hchgOk : idLen64 (UInt64.ofNat d.fields.charge.length) = true ∧
      ∀ b ∈ d.fields.charge, idByte8 b = true)
    (haction : action = synth action.kind d.fields d.cap)
    (hreq : d.template = template (synth action.kind d.fields d.cap) d.callId) :
    Authorized action id d := by
  have hsat : SatEval callTreeJsonDescriptor d.pub Chat :=
    piop_zk_extract ι limb callTreeJsonDescriptor d.pub Chat Gc Psi prover K hι hval
      callTreeJson_validateEval callTreeJson_secondPhase hK S hS hmany
  have hcapLt : d.cap < zkPolicyCapBound := by
    have h1 := (capOk64_iff (UInt64.ofNat d.cap)).mp hcap
    simpa [Nat.mod_eq_of_lt hcapSmall] using h1
  exact {
    call := hcall
    proof := ⟨Chat, hsat.1⟩
    layout := hlayout
    policy := (accepts_iff d.kinds d.cap).mpr hcapLt
    openDispute := hopen
    kind := hkind
    customerId := (validId_iff d.fields.customer hcustLen).mpr hcustOk
    chargeId := (validId_iff d.fields.charge hchgLen).mpr hchgOk
    action := haction
    request := hreq
  }

/-- **Producer for `PanZk.Bushel.AgentContinuation.CallTree.VerifierSound`.**
When native receipt verification at `r` authenticates `d` and backs its private JSON redaction
statement with an accepting `RunGoodZk` proof over `callTreeJsonDescriptor` beating `zkErr / |S|`
together with the compiled public-decision checks, `VerifierSound c Authenticated r` holds. -/
theorem verifierSound_of_zk_piop {K P : Type} (c : Checks K P)
    (Authenticated : TrustedPins → XmssPublicKey → Digest50 → Bytes → Decoded → Prop) (r : Bytes)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor callTreeJsonDescriptor = .ok ())
    (K_grp : Nat) (hK : dzkOf (3 + max K_grp 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hVerify : ∀ pins signer action context id,
      c.signedPolicyForm r = some context → c.receiptId r = some id →
      c.verifyReceipt pins signer action r = true →
      ∃ (d : Decoded) (Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
        (prover : List F → Nat → List F),
        Authenticated pins signer context r d ∧
        d.callId = id ∧
        (∀ s ∈ d.spans, ValidSegLayout "tok" "red" 256 d.pub s.1 s.2) ∧
        d.cap < 2 ^ 64 ∧ capOk64 (UInt64.ofNat d.cap) = true ∧
        d.fields.status = "needs_response".toUTF8.data.toList ∧
        action.kind ∈ d.kinds.values ∧
        d.fields.customer.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.customer.length) = true ∧
        (∀ b ∈ d.fields.customer, idByte8 b = true) ∧
        d.fields.charge.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.charge.length) = true ∧
        (∀ b ∈ d.fields.charge, idByte8 b = true) ∧
        action = synth action.kind d.fields d.cap ∧
        d.template = template (synth action.kind d.fields d.cap) d.callId ∧
        zkErr callTreeJsonDescriptor K_grp * S.length ^ numChallengesZk callTreeJsonDescriptor
          < ((tuples S (numChallengesZk callTreeJsonDescriptor)).filter
            (RunGoodZk ι limb callTreeJsonDescriptor d.pub Chat Gc Psi prover K_grp)).length * S.length) :
    VerifierSound c Authenticated r := by
  intro pins signer action context id hctx hid hok
  obtain ⟨d, Chat, Gc, Psi, prover, hAuth, hcall, hlayout, hcapSmall, hcap, hopen, hkind,
    hcustLen, hcustL, hcustB, hchgLen, hchgL, hchgB, hact, hreq, hmany⟩ :=
    hVerify pins signer action context id hctx hid hok
  exact ⟨d, hAuth, authorized_of_zk_json_piop ι limb hι hval K_grp hK S hS action id d Chat Gc Psi
    prover hmany hcall hlayout hcapSmall hcap hopen hkind hcustLen ⟨hcustL, hcustB⟩ hchgLen
    ⟨hchgL, hchgB⟩ hact hreq⟩

/-- Discharges `CallTree.authorized_write` directly via `verifierSound_of_zk_piop`. -/
theorem authorized_write_of_zk_piop {K P : Type} [DecidableEq K] (c : Checks K P)
    (caps : CapSys) (spent : Nat) (f : Form Digest50 Spec K) (r : Bytes)
    (act : Option (FillStmt Digest50 K × P)) (now : Nat) {o : Outcome Digest50}
    (Authenticated : TrustedPins → XmssPublicKey → Digest50 → Bytes → Decoded → Prop)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor callTreeJsonDescriptor = .ok ())
    (K_grp : Nat) (hK : dzkOf (3 + max K_grp 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hVerify : ∀ pins signer action context id,
      c.signedPolicyForm r = some context → c.receiptId r = some id →
      c.verifyReceipt pins signer action r = true →
      ∃ (d : Decoded) (Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
        (prover : List F → Nat → List F),
        Authenticated pins signer context r d ∧
        d.callId = id ∧
        (∀ s ∈ d.spans, ValidSegLayout "tok" "red" 256 d.pub s.1 s.2) ∧
        d.cap < 2 ^ 64 ∧ capOk64 (UInt64.ofNat d.cap) = true ∧
        d.fields.status = "needs_response".toUTF8.data.toList ∧
        action.kind ∈ d.kinds.values ∧
        d.fields.customer.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.customer.length) = true ∧
        (∀ b ∈ d.fields.customer, idByte8 b = true) ∧
        d.fields.charge.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.charge.length) = true ∧
        (∀ b ∈ d.fields.charge, idByte8 b = true) ∧
        action = synth action.kind d.fields d.cap ∧
        d.template = template (synth action.kind d.fields d.cap) d.callId ∧
        zkErr callTreeJsonDescriptor K_grp * S.length ^ numChallengesZk callTreeJsonDescriptor
          < ((tuples S (numChallengesZk callTreeJsonDescriptor)).filter
            (RunGoodZk ι limb callTreeJsonDescriptor d.pub Chat Gc Psi prover K_grp)).length * S.length)
    (ok : accept c caps spent f r act now = some o) :
    (∃ d, Authenticated f.spec.pins f.spec.signer (c.formDigest f) r d ∧
      Consequence f.spec.action (callId (c.formDigest f)) d) ∧
    o.cMembrane = f.cMembrane ∧ o.heap = c.write f.heap f.cell (output r) :=
  authorized_write c caps spent f r act now Authenticated
    (verifierSound_of_zk_piop c Authenticated r ι limb hι hval K_grp hK S hS hVerify) ok

/-- Discharges `CallTree.paid_amount` directly via `verifierSound_of_zk_piop`. -/
theorem paid_amount_of_zk_piop {K P : Type} [DecidableEq K] (c : Checks K P)
    (caps : CapSys) (spent : Nat) (f : Form Digest50 Spec K) (r : Bytes)
    (now : Nat) (a : FillStmt Digest50 K × P) {o : Outcome Digest50}
    (Authenticated : TrustedPins → XmssPublicKey → Digest50 → Bytes → Decoded → Prop)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor callTreeJsonDescriptor = .ok ())
    (K_grp : Nat) (hK : dzkOf (3 + max K_grp 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hVerify : ∀ pins signer action context id,
      c.signedPolicyForm r = some context → c.receiptId r = some id →
      c.verifyReceipt pins signer action r = true →
      ∃ (d : Decoded) (Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
        (prover : List F → Nat → List F),
        Authenticated pins signer context r d ∧
        d.callId = id ∧
        (∀ s ∈ d.spans, ValidSegLayout "tok" "red" 256 d.pub s.1 s.2) ∧
        d.cap < 2 ^ 64 ∧ capOk64 (UInt64.ofNat d.cap) = true ∧
        d.fields.status = "needs_response".toUTF8.data.toList ∧
        action.kind ∈ d.kinds.values ∧
        d.fields.customer.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.customer.length) = true ∧
        (∀ b ∈ d.fields.customer, idByte8 b = true) ∧
        d.fields.charge.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.charge.length) = true ∧
        (∀ b ∈ d.fields.charge, idByte8 b = true) ∧
        action = synth action.kind d.fields d.cap ∧
        d.template = template (synth action.kind d.fields d.cap) d.callId ∧
        zkErr callTreeJsonDescriptor K_grp * S.length ^ numChallengesZk callTreeJsonDescriptor
          < ((tuples S (numChallengesZk callTreeJsonDescriptor)).filter
            (RunGoodZk ι limb callTreeJsonDescriptor d.pub Chat Gc Psi prover K_grp)).length * S.length)
    (ok : accept c caps spent f r (some a) now = some o) :
    ∃ d, Authenticated f.spec.pins f.spec.signer (c.formDigest f) r d ∧
      Consequence f.spec.action (callId (c.formDigest f)) d ∧
      f.spec.action.kind = Dsig.CallTree.Authorization.ActionKind.refund ∧ f.spec.action.recipient = d.fields.customer ∧
      f.spec.action.charge = d.fields.charge ∧
      o.debit = min d.fields.amount.toNat d.cap ∧ 0 < o.debit ∧ o.debit < 2 ^ 24 :=
  paid_amount c caps spent f r now Authenticated a
    (verifierSound_of_zk_piop c Authenticated r ι limb hι hval K_grp hK S hS hVerify) ok

/-- Discharges `CallTree.Notice.exact_report` directly via `verifierSound_of_zk_piop`. -/
theorem exact_report_of_zk_piop {K P : Type} (c : Checks K P) (r : Bytes)
    (Authenticated : TrustedPins → XmssPublicKey → Digest50 → Bytes → Decoded → Prop)
    (reader : Notice.Reader) (h : Notice.Header) (pk : XmssPublicKey)
    (ι : Fp61 → F) (limb : Nat → F) (hι : FpHom ι)
    (hval : validateDescriptor callTreeJsonDescriptor = .ok ())
    (K_grp : Nat) (hK : dzkOf (3 + max K_grp 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hVerify : ∀ pins signer action context id,
      c.signedPolicyForm r = some context → c.receiptId r = some id →
      c.verifyReceipt pins signer action r = true →
      ∃ (d : Decoded) (Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
        (prover : List F → Nat → List F),
        Authenticated pins signer context r d ∧
        d.callId = id ∧
        (∀ s ∈ d.spans, ValidSegLayout "tok" "red" 256 d.pub s.1 s.2) ∧
        d.cap < 2 ^ 64 ∧ capOk64 (UInt64.ofNat d.cap) = true ∧
        d.fields.status = "needs_response".toUTF8.data.toList ∧
        action.kind ∈ d.kinds.values ∧
        d.fields.customer.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.customer.length) = true ∧
        (∀ b ∈ d.fields.customer, idByte8 b = true) ∧
        d.fields.charge.length < 2 ^ 64 ∧
        idLen64 (UInt64.ofNat d.fields.charge.length) = true ∧
        (∀ b ∈ d.fields.charge, idByte8 b = true) ∧
        action = synth action.kind d.fields d.cap ∧
        d.template = template (synth action.kind d.fields d.cap) d.callId ∧
        zkErr callTreeJsonDescriptor K_grp * S.length ^ numChallengesZk callTreeJsonDescriptor
          < ((tuples S (numChallengesZk callTreeJsonDescriptor)).filter
            (RunGoodZk ι limb callTreeJsonDescriptor d.pub Chat Gc Psi prover K_grp)).length * S.length)
    (decode : Notice.Decodes Authenticated reader) (ok : Notice.Checked c r reader h pk) :
    ∃ d, Authenticated (reader.pins h.amount.toNat) pk h.context r d ∧
      Consequence h.action (callId h.context) d ∧
      reader.clear r = some d.fields ∧ d.kinds = Dsig.CallTree.Authorization.Kinds.webhookOnly ∧
      0 < h.amount.toNat ∧ h.amount.toNat < 2 ^ 24 ∧
      d.fields.amount = h.amount ∧ d.fields.amount.toNat = d.cap ∧
      Notice.hex h.charge.toList = d.fields.charge ∧
      Notice.hex h.recipient.toList = d.fields.customer :=
  Notice.exact_report c r Authenticated reader h pk
    (verifierSound_of_zk_piop c Authenticated r ι limb hι hval K_grp hK S hS hVerify) decode ok

end CallTreeExtraction

#assert_std_axioms
  mldsa65Decoded_of_zk_residue
  decodedBatchProof_knownAt_of_zk_residue
  batchProof_knownAt_of_zk_residue
  stripped_run_sound_of_zk_residue
  hosted_of_zk_slab
  hosted_of_word_circuit_zk_slab
  tab_step_of_zk_slab
  home_kept_of_zk_slab
  callTreeJson_validateEval
  callTreeJson_secondPhase
  authorized_of_zk_json_piop
  verifierSound_of_zk_piop
  authorized_write_of_zk_piop
  paid_amount_of_zk_piop
  exact_report_of_zk_piop

end PanZk.Bushel.ProofExtraction

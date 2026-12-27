-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dreggference.Finality.EthBls
import Jaune.Basic
import PanZk.Zkvm.CycleBlocks

/-!
# A decided light-client cycle receipt, with each update's aggregate claim, is a `Receipt`

The light client's updates are folded by the recursive cycle: one Step key registers the update
program `EthStep.stepBlocked dom e0` as `Program::from_lean_slbc(bytes, 34)` reads it (its flat
rows, one program block per uniform block, ports `CycleWork.slbcPorts` from its 92 public words:
the store in, the 24 claim words, the store out), and the registration's start is the store the
bootstrap proof (`EthStep.bootCircuit`) opens from a trusted block root.

* `registered_step`: every application of the registered relation whose published words carry
  an aggregate claim that holds is an `EthereumChain.Step` between the stores its state words
  hold, signed by the committee of the claim.
* `chain_of_executed`, `receipt_of_executed`: applications from the bootstrap's store, each with
  its claim, are an `EthereumChain.Receipt` from the trusted root and the bootstrap the bootstrap
  proof holds, its updates each with the committee of its claim.
* `decided`: a receipt the receiver decides, with the entries it retains (each update's claim
  words and the store after it; their rolling digest is the receipt's), is that `Receipt`, or the
  rolling digest has a located clash, or the failure event of `CycleSound.adaptive`.

The receipt states one aggregate claim per update (`Claimed agg x`: the signing committee's root,
the participation bits and the signing root, the three groups of the published words `x`). For
`agg = EthereumChain.bls` each is discharged by the update's two sidecar proofs,
`EthBls.claim_of_receive`, against the claim words the receiver retains; so the receiver checks
the folded receipt once, the retained words against its digest, and two BLS proofs per update.
-/

namespace Dreggference.Finality.EthCycle

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open PanZk.Zkvm.CycleSound (Executed Entry Residual Decision Failure Clash rolling checked_request
  Leaf Compress Combine Play Kind Experiment)
open PanZk.Zkvm.CycleWork (PBlock pblockOf withBlocks flatOf slbcPorts slab_program_rows)
open PanZk.Passkey.Sha256ArxChain (ShaSat)
open Ssz EthSlab EthereumChain EthStep

set_option autoImplicit false

/-! ## The words of a cycle state and of a step's claim -/

/-- The store a cycle state of 34 words holds (the Step layout at word 0). -/
def store (s : List (BitVec 64)) : State := stateOf (fun i => s.getD i 0) sIn

/-- The signing committee's root a step publishes: claim words 0..7. -/
def signerOf (x : List (BitVec 64)) : Word := wordOf (fun i => x.getD i 0) (at_ 0)

/-- The participation bits a step publishes: bit `i` is bit `i % 64` of claim word `8 + i / 64`. -/
def bitsOfPub (x : List (BitVec 64)) : Quorum.Bitmap := fun i => bitOf (fun j => x.getD j 0) 8 i.val

/-- The signing root a step publishes: claim words 16..23. -/
def msgOf (x : List (BitVec 64)) : Word := wordOf (fun i => x.getD i 0) (at_ 16)

/-- The aggregate claim of a step's published words. -/
def Claimed (agg : Aggregate) (x : List (BitVec 64)) : Prop :=
  Claim agg (signerOf x) (bitsOfPub x) (msgOf x)

/-- Read the certificate inputs from the retained words. The epoch and
certificate must open the same table. The signature width comes from
the receipt field, independently of either proof. -/
theorem claimed_of_receive (hE : Dsig.Bls12381.EndoG1) {x : List (BitVec 64)}
    {cm : Committee} {sig : Vector UInt8 96} {table : Nat → Nat → Dsig.Bls12381.Fp}
    (root : cm.root sha = signerOf x)
    (epoch : Dsig.Sidecar.Bls.EpochReceived (EthBls.keysOf cm) table)
    (cert : Dsig.Sidecar.Bls.CertReceived table (EthBls.bitList (bitsOfPub x))
      (msgOf x).toList sig.toList) : Claimed bls x :=
  EthBls.claim_of_receive hE root (by simp : sig.toList.length = 96) epoch cert

/-- All three published fields of this entry describe this particular signed update. -/
def Publishes (n : Network) (p : Update × Committee) (q : Entry) : Prop :=
  p.2.root sha = signerOf q.pub ∧ p.1.bits = bitsOfPub q.pub ∧ p.1.signingRoot n = msgOf q.pub

/-- The signed message is checked in bytes by the step circuit. Transport
that equality back to the public word alongside the signer and bitmap. -/
theorem publishes_of_signature_bytes {n : Network} {p : Update × Committee} {q : Entry}
    (root : p.2.root sha = signerOf q.pub)
    (bits : bitsOfPub q.pub = p.1.bits)
    (signed : (p.1.signingRoot n).toList = (msgOf q.pub).toList) :
    Publishes n p q :=
  ⟨root, bits.symm, Vector.toList_inj.1 signed⟩

#assert_std_axioms publishes_of_signature_bytes

/-- Reconstruct the ordered list of public claims from the updates in the receipt. -/
theorem claimed_fields {n : Network} {ps : List (Update × Committee)} {es : List Entry}
    (h : Jaune.List.Forall₂ (Publishes n) ps es) :
    ps.map (fun p => (p.2.root sha, p.1.bits, p.1.signingRoot n)) =
      es.map (fun e => (signerOf e.pub, bitsOfPub e.pub, msgOf e.pub)) := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons, ih, head.1, head.2.1, head.2.2]

/-- Changing even one claim is incompatible with the same ordered receipt. -/
#tooth receipt_rejects_claim_substitution :
    ∀ {n : Network} {ps : List (Update × Committee)} {es es' : List Entry},
    Jaune.List.Forall₂ (Publishes n) ps es.reverse →
    es.map (fun e => (signerOf e.pub, bitsOfPub e.pub, msgOf e.pub)) ≠
      es'.map (fun e => (signerOf e.pub, bitsOfPub e.pub, msgOf e.pub)) →
    ¬ Jaune.List.Forall₂ (Publishes n) ps es'.reverse := by
  intro n ps es es' h changed other
  have eq := (claimed_fields h).symm.trans (claimed_fields other)
  apply changed
  simpa only [List.map_reverse, List.reverse_reverse] using congrArg List.reverse eq

#assert_std_axioms claimed_fields receipt_rejects_claim_substitution

private theorem publishes_snoc {n : Network} {ps : List (Update × Committee)} {es : List Entry}
    {p : Update × Committee} {q : Entry}
    (h : Jaune.List.Forall₂ (Publishes n) ps es) (last : Publishes n p q) :
    Jaune.List.Forall₂ (Publishes n) (ps ++ [p]) (es ++ [q]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

/-- `EthSlab.wordOf_congr` for two traces. -/
theorem wordOf_congr2 {w v : Nat → BitVec 64} {g h : Grp} (e : ∀ i, i < 8 → w (g i) = v (h i)) :
    wordOf w g = wordOf v h := by
  apply Vector.ext
  intro p hp
  simp only [wordOf, Vector.getElem_ofFn]
  rw [e _ (by omega)]

theorem getD_window (w : Nat → BitVec 64) (b n i : Nat) (hi : i < n) :
    ((List.range n).map fun j => w (b + j)).getD i 0 = w (b + i) := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Two traces whose 34 words from `b` and from `b'` agree hold one store there. -/
theorem stateOf_congr {w v : Nat → BitVec 64} {b b' : Nat} (e : ∀ i, i < 34 → w (b + i) = v (b' + i)) :
    stateOf w b = stateOf v b' := by
  have grp : ∀ k, k + 8 ≤ 34 → ∀ i, i < 8 → w (b + k + i) = v (b' + k + i) := fun k hk i hi => by
    rw [Nat.add_assoc, Nat.add_assoc]; exact e (k + i) (by omega)
  have hf : wordOf w (finG b) = wordOf v (finG b') :=
    wordOf_congr2 fun i hi => e i (by omega)
  have hr : wordOf w (srootG b) = wordOf v (srootG b') := wordOf_congr2 (grp 9 (by omega))
  have hc : wordOf w (curG b) = wordOf v (curG b') := wordOf_congr2 (grp 17 (by omega))
  have hn : wordOf w (nxtG b) = wordOf v (nxtG b') := wordOf_congr2 (grp 25 (by omega))
  have hs : w (slotW b) = v (slotW b') := e 8 (by omega)
  have hk : w (knownW b) = v (knownW b') := e 33 (by omega)
  unfold stateOf
  simp only [hf, hr, hc, hn, hs, hk]

/-- The store at word `b` of a trace is the store of the 34 words from `b`. -/
theorem stateOf_window (w : Nat → BitVec 64) (b : Nat) :
    stateOf w b = store ((List.range 34).map fun j => w (b + j)) :=
  stateOf_congr fun i hi => by
    rw [show sIn + i = i from Nat.zero_add i, getD_window w b 34 i hi]

/-! ## The registered program applies `Step` -/

theorem shaBase_gt : 92 < shaBase := by
  simp only [shaBase, stepWords, obS, obN, obFin, obFX, obAX, obFP, obAP, obFH, obAH]; omega

/-- The blocked circuit's facts its registration needs: no multiply rows, lookups or calls, and
its public words are the update's 92 ports in order. -/
theorem stepBlocked_shape {dom : Word} {e0 : Nat} {c : Circuit} (h : stepBlocked dom e0 = some c) :
    c.base.mulRows = [] ∧ c.base.shoutReads = [] ∧ c.calls = [] ∧
      (∀ b ∈ c.base.blocks, b.templateShoutReads = []) ∧ c.base.pubIoWords = List.range 92 := by
  unfold stepBlocked formBlock at h
  split at h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro b hb
      simp only [Circuit.rename, stepSlab, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rfl
    · simp only [Circuit.rename, stepSlab, pubWords]
      exact (List.map_congr_left fun i hi =>
        place_low i (Nat.lt_trans (List.mem_range.1 hi) shaBase_gt)).trans (List.map_id _)
  · cases h

/-- **The registered update program applies a light-client step.** If a Step key registers the
blocked update circuit as `Program::from_lean_slbc(bytes, 34)` reads it (its flat rows, one
program block per uniform block, ports `slbcPorts c.base 34 34`), every application of the
registered relation from state words `s` to `t` publishing `x`, whose aggregate claim holds, is a
`Step agg n` from the store `s` holds to the store `t` holds, signed by the claim's committee.

Who discharges the hypotheses: `h` the emitter (`eth-step-emit` writes the circuit
`stepBlocked dom e0` returns) and `hPs` the loader (one block per uniform block of the circuit it
read); `hdom`, `he0` the network's fork schedule (mainnet: `dom` the Fulu sync-committee domain,
`e0 = 411392`); `hrel` the cycle (`CycleWork.step_sound_blocks`, through `CycleSound.reaches_chain`
or `checked_request`); `claim` the update's BLS proofs (`EthBls.claim_of_receive` for
`agg = bls`). -/
theorem registered_step (agg : Aggregate) (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {c : Circuit} (h : stepBlocked dom e0 = some c) (Ps : List PBlock)
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, pblockOf k s0 b = some P)
    (hf : List (BitVec 64) → List (BitVec 64)) {s x t : List (BitVec 64)}
    (hrel : PanZk.Zkvm.CycleLanes.Hashed.Relation hf (withBlocks (flatOf c.base) Ps)
      (slbcPorts c.base 34 34) [] s x t)
    (claim : Claimed agg x) :
    ∃ u cm, Step agg n (store s) u cm (store t) ∧
      Publishes n (u, cm) ⟨x, t⟩ := by
  obtain ⟨hmul, hrd, hcalls, hblk, hpub⟩ := stepBlocked_shape h
  have hports : slbcPorts c.base 34 34 =
      ⟨List.range 34, (List.range 34).map (58 + ·), (List.range 24).map (34 + ·), []⟩ := by
    simp only [slbcPorts, hpub, List.length_range, List.take_range]
    congr 1 <;> apply List.ext_getElem (by simp) <;> intro i h1 h2 <;> simp
  rw [hports] at hrel
  obtain ⟨w, ⟨hsat, _, _⟩, hin, hx, hout⟩ := hrel
  simp only [List.map_map, Function.comp_def] at hin hx hout
  have hrows := slab_program_rows c.base Ps hPs w hsat
  have hc : c.Sat (c.base.pubIoWords.map w) w := by
    refine ⟨⟨by simp, fun k hk hkw => by simp, hrows, by simp [hmul], fun rd hrd' => ?_⟩, by simp [hcalls]⟩
    simp only [SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap, hrd] at hrd'
    rcases hrd' with ⟨b, hb, hr⟩ | hr
    · rw [Dsig.Compiler.SlabCall.unrollReads_nil b (hblk b hb)] at hr; cases hr
    · cases hr
  have fix : ∀ i, i < 92 → w (place i) = w i := fun i hi =>
    congrArg w (place_low i (Nat.lt_trans hi shaBase_gt))
  have hxw : ∀ i, i < 24 → x.getD i 0 = w (34 + i) := fun i hi => by
    rw [← hx]; exact getD_window w 34 24 i hi
  obtain ⟨cm, σ, hroot, hagg⟩ := claim
  have hsig : signerOf x = wordOf (fun i => w (place i)) signerG := by
    apply wordOf_congr2
    intro i hi
    show x.getD (0 + i) 0 = w (place (34 + i))
    rw [hxw (0 + i) (by omega), fix (34 + i) (by omega), Nat.zero_add]
  have hmsg : msgOf x = wordOf (fun i => w (place i)) msgG := by
    apply wordOf_congr2
    intro i hi
    show x.getD (16 + i) 0 = w (place (50 + i))
    rw [hxw (16 + i) (by omega), fix (50 + i) (by omega), ← Nat.add_assoc]
  have hbits : bitsOfPub x = bitsOf fun i => w (place i) := by
    funext i
    have hi := i.isLt
    show (x.getD (8 + i.val / 64) 0).getLsbD (i.val % 64) = (w (place (42 + i.val / 64))).getLsbD (i.val % 64)
    rw [hxw (8 + i.val / 64) (by omega), fix (42 + i.val / 64) (by omega), ← Nat.add_assoc]
  have st := stepBlocked_sound agg n dom e0 hdom he0 h _ w hc (c := cm) (σ := σ)
    (hroot.trans hsig) (by rw [← hmsg, ← hbits]; exact hagg)
  have hs : stateOf (fun i => w (place i)) sIn = store s := by
    rw [stateOf_window, ← hin]
    exact congrArg store <| List.map_congr_left fun j hj => by
      rw [show sIn + j = j from Nat.zero_add j]; exact fix j (by simp at hj; omega)
  have ht : stateOf (fun i => w (place i)) sOut = store t := by
    rw [stateOf_window, ← hout]
    exact congrArg store <| List.map_congr_left fun j hj => fix (sOut + j) (by simp [sOut] at hj ⊢; omega)
  rw [hs, ht] at st
  -- The circuit transports any aggregate predicate. Checking equality to the published
  -- bytes on the same trace identifies the message even when agg accepts many messages.
  have msg := stepBlocked_sound (fun bytes _ _ => bytes = (msgOf x).toList)
    n dom e0 hdom he0 h _ w hc (c := cm) (σ := σ) (hroot.trans hsig)
    (congrArg Vector.toList hmsg.symm)
  exact ⟨_, _, st, publishes_of_signature_bytes hroot hbits msg.signed.2⟩

/-! ## Applications from the bootstrap's store are a `Receipt` -/

section
variable {agg : Aggregate} {n : Network} {dom : Word} {e0 : Nat}
  {c : Circuit} {Ps : List PBlock} {hf : List (BitVec 64) → List (BitVec 64)}

/-- The relation the Step key registers. -/
abbrev Registered (c : Circuit) (Ps : List PBlock) (hf : List (BitVec 64) → List (BitVec 64)) :
    List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop :=
  PanZk.Zkvm.CycleLanes.Hashed.Relation hf (withBlocks (flatOf c.base) Ps) (slbcPorts c.base 34 34) []

/-- **Applications with their claims are a chain of steps.** Hypotheses as in `registered_step`;
`claims` one aggregate claim per entry. -/
theorem chain_of_executed (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    (h : stepBlocked dom e0 = some c) (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, pblockOf k s0 b = some P)
    {s t : List (BitVec 64)} {es : List Entry} (exec : Executed (Registered c Ps hf) s es t)
    (claims : ∀ q ∈ es, Claimed agg q.pub) :
    ∃ ps, ps.length = es.length ∧ Jaune.List.Forall₂ (Publishes n) ps es.reverse ∧
      Chain agg n (store s) ps (store t) := by
  induction exec with
  | nil => exact ⟨[], rfl, .nil, Chain.nil _⟩
  | @push es' m t' x _ rel ih =>
    obtain ⟨ps, len, pub, ch⟩ := ih fun q hq => claims q (List.mem_cons_of_mem _ hq)
    have cx : Claimed agg x := claims ⟨x, t'⟩ List.mem_cons_self
    obtain ⟨u, cm, st, fields⟩ := registered_step agg n dom e0 hdom he0 h Ps hPs hf rel cx
    refine ⟨ps ++ [(u, cm)], ?_, ?_, Chain.snoc ch st⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, len]
    · rw [List.reverse_cons]
      exact publishes_snoc pub fields

/-- **A bootstrap trace and applications from its store, each with its claim, are a receipt**
from the bootstrap's public root. Who discharges `br`, `bi`: the bootstrap proof
(`EthStep.boot_sound`'s circuit `bootCircuit`); `hs0`: the registration, whose initial state is
the bootstrap proof's public store words (`Cycle::register(program, initial)`). -/
theorem receipt_of_executed (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    (h : stepBlocked dom e0 = some c) (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, pblockOf k s0 b = some P)
    {wb : Nat → BitVec 64} (br : ∀ r ∈ bootRows, r.Sat wb) (bi : ∀ x ∈ bootInsts, ShaSat wb x)
    {s t : List (BitVec 64)} (hs0 : s = (List.range 34).map fun j => wb (sOut + j))
    {es : List Entry} (exec : Executed (Registered c Ps hf) s es t)
    (claims : ∀ q ∈ es, Claimed agg q.pub) :
    ∃ ps, ps.length = es.length ∧ Jaune.List.Forall₂ (Publishes n) ps es.reverse ∧
      Receipt agg n (wordOf wb rootG) (bootstrapOf wb) ps (store t) := by
  obtain ⟨ps, len, pub, ch⟩ := chain_of_executed hdom he0 h hPs exec claims
  refine ⟨ps, len, pub, store s, ?_, ch⟩
  rw [hs0, ← stateOf_window]
  exact boot_sound wb br bi

end

/-! ## A decided receipt -/

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {play : Play ι} {e : Experiment A ι} {a : A} {f : PanZk.Zkvm.CycleSound.Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **What a decided light-client receipt is.** A receiver that registered the update program
from the bootstrap proof's store `s0`, decided the receipt, and retains the entries `want` (each
update's 24 claim words and the 34 words of the store after it, latest first) whose rolling digest
from the leaf digest of `s0` is the receipt's (`Program::leaf_digest`, `Program::digest`), holds,
outside the failure event: a history with the receipt's digest was executed, and every history with
its length and digest is the retained one, or has a located clash of the rolling digest with it, or
starts at another root with one leaf digest (`CycleSound.checked_request`); and when the retained
history is the one executed, a light-client `Receipt` from the trusted root through `value count`
updates to the store the receipt states.

Who discharges the hypotheses: `res` is `CycleSound.Residual`, the cycle's one undischarged
premise (as in `TxCycle.receipt`); `ok` the receiver's decision; `len`, `pinned` the receiver's
recomputation of the digest from the words it retains; `claims` each update's two BLS sidecar
proofs against the claim words it retains (`EthBls.claim_of_receive`, `agg = bls`); `br`, `bi`
the bootstrap proof; `hs0` the registration; the rest as in `registered_step`. -/
theorem decided {agg : Aggregate} {n : Network} {dom : Word} {e0 : Nat}
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {c : Circuit} (h : stepBlocked dom e0 = some c) {Ps : List PBlock}
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, pblockOf k s0 b = some P)
    {hf : List (BitVec 64) → List (BitVec 64)}
    (res : Residual (Registered c Ps hf) (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    {wb : Nat → BitVec 64} (br : ∀ r ∈ bootRows, r.Sat wb) (bi : ∀ x ∈ bootInsts, ShaSat wb x)
    {s0 : List (BitVec 64)} (hs0 : s0 = (List.range 34).map fun j => wb (sOut + j))
    (want : List Entry) (len : want.length = PanZk.Zkvm.CycleCounter.value count)
    (pinned : rolling H (L s0) want = f.digest)
    (claims : ∀ q ∈ want, Claimed agg q.pub) :
    (((∃ s es, e.start a s ∧ es.length = want.length ∧ Executed (Registered c Ps hf) s es f.state ∧
        rolling H (L s) es = f.digest) ∧
      ∀ s es, es.length = want.length → rolling H (L s) es = f.digest →
        (s = s0 ∧ es = want) ∨ Clash H (L s) (L s0) es want ∨ (s ≠ s0 ∧ L s = L s0)) ∨
      Failure e (Registered c Ps hf) (fun _ _ _ _ => False) L H G k play κ count coins) ∧
    (Executed (Registered c Ps hf) s0 want f.state → ∃ ps, ps.length = want.length ∧
      Jaune.List.Forall₂ (Publishes n) ps want.reverse ∧
      Receipt agg n (wordOf wb rootG) (bootstrapOf wb) ps (store f.state)) :=
  ⟨checked_request res ok s0 want len pinned,
    fun exec => receipt_of_executed hdom he0 h hPs br bi hs0 exec claims⟩

/-- The same decided receipt for BLS, from the sidecars received on
each retained entry. The cycle failure and digest alternatives are
unchanged. The subgroup theorem and sidecar proof soundness remain at
their respective boundaries. -/
theorem decided_bls (hE : Dsig.Bls12381.EndoG1) {n : Network} {dom : Word} {e0 : Nat}
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {c : Circuit} (h : stepBlocked dom e0 = some c) {Ps : List PBlock}
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, pblockOf k s0 b = some P)
    {hf : List (BitVec 64) → List (BitVec 64)}
    (res : Residual (Registered c Ps hf) (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    {wb : Nat → BitVec 64} (br : ∀ r ∈ bootRows, r.Sat wb) (bi : ∀ x ∈ bootInsts, ShaSat wb x)
    {s0 : List (BitVec 64)} (hs0 : s0 = (List.range 34).map fun j => wb (sOut + j))
    (want : List Entry) (len : want.length = PanZk.Zkvm.CycleCounter.value count)
    (pinned : rolling H (L s0) want = f.digest)
    (sidecars : ∀ q ∈ want, ∃ (cm : Committee) (sig : Vector UInt8 96)
      (table : Nat → Nat → Dsig.Bls12381.Fp), cm.root sha = signerOf q.pub ∧
        Dsig.Sidecar.Bls.EpochReceived (EthBls.keysOf cm) table ∧
        Dsig.Sidecar.Bls.CertReceived table (EthBls.bitList (bitsOfPub q.pub))
          (msgOf q.pub).toList sig.toList) :
    (((∃ s es, e.start a s ∧ es.length = want.length ∧ Executed (Registered c Ps hf) s es f.state ∧
        rolling H (L s) es = f.digest) ∧
      ∀ s es, es.length = want.length → rolling H (L s) es = f.digest →
        (s = s0 ∧ es = want) ∨ Clash H (L s) (L s0) es want ∨ (s ≠ s0 ∧ L s = L s0)) ∨
      Failure e (Registered c Ps hf) (fun _ _ _ _ => False) L H G k play κ count coins) ∧
    (Executed (Registered c Ps hf) s0 want f.state → ∃ ps, ps.length = want.length ∧
      Jaune.List.Forall₂ (Publishes n) ps want.reverse ∧
      Receipt bls n (wordOf wb rootG) (bootstrapOf wb) ps (store f.state)) := by
  apply decided (agg := bls) hdom he0 h hPs res ok br bi hs0 want len pinned
  intro q hq
  obtain ⟨cm, sig, table, root, epoch, cert⟩ := sidecars q hq
  exact claimed_of_receive hE (sig := sig) root epoch cert

#assert_std_axioms claimed_of_receive decided_bls

#assert_std_axioms publishes_snoc wordOf_congr2 getD_window stateOf_congr shaBase_gt
#assert_std_axioms stateOf_window stepBlocked_shape registered_step chain_of_executed
  receipt_of_executed decided

end Dreggference.Finality.EthCycle

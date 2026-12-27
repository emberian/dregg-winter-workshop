-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SolanaSquaredEvmAccount
import Dreggference.Evm.SlabSolve
import Dsig.Tooth

/-!
# Replaying the evidence of a pool leg and a frozen exit

These are checks on supplied witnesses. They use the circuit rows themselves.
A pool may have no door or a door taking a uniform blind presentation. The
two standard document formats have different proof objects and are refused
by this replay. A frozen exit needs only the two opened paths and signature.
-/
namespace Dreggference.Evm.SolanaSquaredEvmAccount
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds Dreggference.Evm.Weth9BlockCircuit
open Dreggference.Evm.TrieCircuit Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Digest LegStatement VkAccount)
open PanZk.Zkvm.CredentialGate (Presentation)
open PanZk.Pool.Pool5Spend (pool5Root pool5SpendCircuit ValidInput5)
open PanZk.Zkvm.ShieldedPublicLiquidity (noteAsset)
open PanZk.Pool.Pool5JoinSplitAndPoi (pool5JoinSplitCircuit mkJoinSplitPubIo)
open PanZk.Authmesh.UniformBlindVc (uniformBlindVcCircuit)
set_option autoImplicit false

/-- The credential circuit keeps its Keccak rows in a uniform block. -/
def checkExpanded (c : Dsig.Compiler.SlabCircuit.SlabCircuit) (io : List (BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  SlabSolve.checkB { c with blocks := [], andRows := c.allAndRows, shoutReads := c.allShoutReads } io w

theorem expanded_sat {c : Dsig.Compiler.SlabCircuit.SlabCircuit} {io : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : checkExpanded c io w = true) : c.Sat io w := by
  unfold checkExpanded at h
  have sat := SlabSolve.checkB_sat _ _ _ h
  exact sat

/-- Replay the door's uniform policy, including all six disclosure positions,
then verify the credential on exactly these public words. -/
def checkDoor (G : Gate) (slot : Nat) (w : Nat → BitVec 64) : Presentation → Bool
  | .uniformBlind s =>
    let pol := G.door.uniform
    decide (G.door.takes .uniformBlind = true ∧ pol.port = true ∧
      s.issuerPkDigest.length = 4 ∧ s.disclosedAttrs.length = 6 ∧ s.scope.length = 4 ∧
      s.scopeTag.length = 4 ∧ s.capRootDigest.length = 4 ∧ s.leafHolder.length = 4 ∧
      s.busPortCommit.length = 4) &&
    decide (s.credRoot = G.era.credRoot ∧ s.regRoot = G.era.regRoot ∧
      s.issuerEpoch = G.era.issuerEpoch ∧ s.issuerPkDigest = pol.issuerPkDigest ∧
      s.schemaId = pol.schemaId ∧ s.capRootDigest = pol.capRootDigest ∧
      pol.rangeLo.toNat ≤ s.rangeLo.toNat ∧ s.rangeHi.toNat ≤ pol.rangeHi.toNat ∧
      s.scope = G.scope ∧ s.scopeTag ≠ List.replicate 4 0#64 ∧ s.scopeTag ∉ G.era.revoked ∧
      (BitVec.ofNat 64 slot).toNat ≤ s.effExpiry.toNat ∧ s.busPortCommit ≠ List.replicate 4 0#64) &&
    (List.range 6).all (fun i => decide (pol.mustShow.getLsbD i = true →
      s.discloseMask.getLsbD i = true ∧ s.disclosedAttrs.getD i 0#64 = pol.shown.getD i 0#64)) &&
    checkExpanded (uniformBlindVcCircuit pol.dCred pol.dReg pol.hops) s.words w
  | _ => false

theorem door_checked (G : Gate) (st : LegStatement) {p : Presentation} {w : Nat → BitVec 64}
    (h : checkDoor G st.slot w p = true) :
    G.door.Admits G.era G.scope (BitVec.ofNat 64 st.slot) (G.challenge st.tx) p ∧
    G.door.Proved G.pack p ∧ G.door.uniform.port = true ∧ p.admitted.busPortCommit.length = 4 := by
  cases p with
  | standardSdJwt _ | standardMdl _ => simp [checkDoor] at h
  | uniformBlind s =>
    simp only [checkDoor, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨kind, port, pk, attrs, scope, tag, cap, holder, bus⟩,
      ⟨cred, reg, epoch, issuer, schema, root, lo, hi, venue, nz, live, expiry, link⟩⟩, showAt⟩, rows⟩ := h
    exact ⟨⟨kind, ⟨pk, attrs, scope, tag, cap, holder, bus⟩, cred, reg, epoch, issuer, schema, root,
      fun i hi hm => (showAt i hi hm).1, fun i hi hm => (showAt i hi hm).2,
      lo, hi, venue, nz, live, expiry, fun _ => link⟩, ⟨w, expanded_sat rows⟩, port, bus⟩

def checkGate (Z : PoolTerms) (G : Gate) (st : LegStatement) (x : PoolLeg)
    (credential ownership : Nat → BitVec 64) : Bool :=
  checkDoor G st.slot credential x.shown.p && checksOwnership Z x &&
  decide (x.shown.root.length = 4 ∧ x.shown.cm₀.length = 4 ∧ x.shown.cm₁.length = 4 ∧
    x.shown.asset.length = 4 ∧ x.shown.link₀.length = 4 ∧ x.shown.link₁.length = 4) &&
  SlabSolve.checkB (pool5JoinSplitCircuit Z.d) (mkJoinSplitPubIo x.shown.root Z.scope x.spend.nf₀
    x.shown.nf x.shown.cm₀ x.shown.cm₁ x.shown.asset x.shown.withdraw x.shown.fee x.shown.binding
    x.shown.link₀ x.shown.link₁) ownership

theorem gate_checked {Z : PoolTerms} {G : Gate} {st : LegStatement} {x : PoolLeg}
    {credential ownership : Nat → BitVec 64} (h : checkGate Z G st x credential ownership = true) :
    GateShown Z G st x := by
  simp only [checkGate, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨door, owned⟩, shape⟩, rows⟩ := h
  obtain ⟨adm, proved, port, size⟩ := door_checked G st door
  exact ⟨adm, owned, proved, fun _ _ => port, size, shape, ⟨ownership, SlabSolve.checkB_sat _ _ _ rows⟩⟩

/-- Recompute both commitments and the exact signed delta. Only the configured
door can authorize a gated spend. -/
def checkPool (Z : PoolTerms) (st : LegStatement) (x : PoolLeg)
    (spend credential ownership : Nat → BitVec 64) : Bool :=
  decide (x.spend.anchor.length = 4 ∧ x.spend.nf₀.length = 4 ∧ x.spend.nf₁.length = 4 ∧
    x.spend.intent.length = 4 ∧ x.spend.keep₀.length = 4 ∧ x.spend.keep₁.length = 4) &&
  decide (0 < x.out.toNat ∧ x.out.toNat < 2 ^ 63 ∧ st.deltas = [⟨Z.asset, -x.out⟩] ∧
    st.before = Z.commit x.anchors x.spent x.made ∧
    st.after = Z.commit (pool5Root Z.d (fun i => x.made'[i]?) :: x.anchors)
      (x.spend.nf₁ :: x.spend.nf₀ :: x.spent) x.made' ∧
    x.spend.anchor ∈ x.anchors ∧ x.spend.nf₀ ∉ x.spent ∧ x.spend.nf₁ ∉ x.spent) &&
  SlabSolve.checkB (pool5SpendCircuit Z.d) (Z.words st.tx x) spend &&
  match Z.gate with
  | none => true
  | some G => checkGate Z G st x credential ownership

theorem pool_checked {Z : PoolTerms} {st : LegStatement} {x : PoolLeg}
    {spend credential ownership : Nat → BitVec 64}
    (h : checkPool Z st x spend credential ownership = true) : PoolShown Z st x := by
  simp only [checkPool, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, b, c, d, e, f⟩, ⟨pos, small, delta, pre, post, known, fresh⟩⟩, rows⟩, gate⟩ := h
  refine ⟨⟨a, b, c, d, e, f⟩, ⟨pos, small⟩, delta, pre, post, known, fresh,
    ⟨spend, SlabSolve.checkB_sat _ _ _ rows⟩, fun G hg => ?_⟩
  rw [hg] at gate
  exact gate_checked (credential := credential) (ownership := ownership) gate

/-- At least one input contributes to any replayed payment. -/
theorem checked_pool_funded {Z : PoolTerms} {st : LegStatement} {x : PoolLeg}
    {spend credential ownership : Nat → BitVec 64}
    (h : checkPool Z st x spend credential ownership = true) :
    x.spend.nf₀ ≠ x.spend.nf₁ ∧
    ∃ a b : BitVec 64,
      Nonempty (ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₀ (noteAsset Z.asset) a) ∧
      Nonempty (ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) b) ∧
      x.out.toNat ≤ a.toNat + b.toNat ∧ (0 < a.toNat ∨ 0 < b.toNat) := by
  have shown := pool_checked h
  obtain ⟨_, a, b, _, _, _, va, vb, _, _, _, _, _, _, _, _, _, bal, ne⟩ := pool_leg_pays shown
  have pos := shown.small.1
  exact ⟨ne, a, b, ⟨va⟩, ⟨vb⟩, by omega, by omega⟩

#assert_std_axioms expanded_sat door_checked gate_checked pool_checked checked_pool_funded

/-! ## Exits -/

/-- Validate the opened nodes, including the RLP of a stub. Exhausting
the supplied depth budget refuses the path. -/
def checkPath : Nat → Node → Bool
  | 0, _ => false
  | _ + 1, .empty => true
  | _ + 1, .stub r => decide ((r.drop 1).length = 32 ∧ r = rlpBytes (r.drop 1))
  | _ + 1, .leaf p v => p.all (· < 16) && decide (p.length < 2 ^ 32 ∧ v.length < 2 ^ 32)
  | n + 1, .ext p c => p.all (· < 16) && decide (p.length < 2 ^ 32) && checkPath n c
  | n + 1, .branch cs => decide (cs.length = 16) && cs.all (checkPath n)

theorem path_checked (n : Nat) (t : Node) (ok : checkPath n t = true) : Wf true t := by
  induction n generalizing t with
  | zero => simp [checkPath] at ok
  | succ n ih =>
    cases t with
    | empty => exact .empty _
    | stub r =>
      rw [checkPath] at ok
      obtain ⟨len, eq⟩ := of_decide_eq_true ok
      rw [eq]
      exact .stub len
    | leaf p v =>
      simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      exact .leaf ok.1 ok.2.1 ok.2.2
    | ext p c =>
      simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      exact .ext ok.1.1 ok.1.2 (ih c ok.2)
    | branch cs =>
      simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      refine .branch ok.1 (fun i => ?_)
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : i < cs.length
      · rw [List.getElem?_eq_getElem hi]
        exact ih _ (ok.2 _ (List.getElem_mem hi))
      · rw [List.getElem?_eq_none (by omega)]
        exact .empty _

/-- Check the supplied signature against the address and the Keccak digest
of the message. Successful recovery is the precise SignedBy relation. -/
def checkSignature (m : Raw) (a : Address) (parity : Bool) (r s : U256) : Bool :=
  decide (0 < r.toNat ∧ r.toNat < secp256k1.curveOrder ∧ 0 < s.toNat ∧
    s.toNat < secp256k1.curveOrder ∧ secp256k1.recover (Bytes.keccak m) parity r s = some a)

theorem signed_of_check {m : Raw} {a : Address} {parity : Bool} {r s : U256}
    (h : checkSignature m a parity r s = true) : SignedBy m a := by
  unfold checkSignature at h
  obtain ⟨_, _, _, _, recovered⟩ := of_decide_eq_true h
  exact ⟨parity, r, s, recovered⟩

def checkLeaving (K : Terms) (frozen to : Digest) (x : Leaving) (depth : Nat)
    (parity : Bool) (r s : U256) : Bool :=
  checkPath depth x.state && checkPath depth x.storage &&
  decide (x.state.isStub = false ∧ x.storage.isStub = false ∧
    x.nonce < 2 ^ 256 ∧ x.balance < 2 ^ 256 ∧ x.codeHash.length = 32 ∧ x.value < 2 ^ 256 ∧
    x.slot ≠ K.slot ∧ x.destination = to ∧ frozen = K.commit (rootOf x.state) x.seq ∧
    x.state.get (addrKey K.token) = some (some (acctVal x.nonce x.balance (rootOf x.storage) x.codeHash)) ∧
    x.storage.get (slotKey x.slot.toNat) = some (cell x.value)) &&
  checkSignature (K.exitMessage frozen to x.value) x.holder parity r s

theorem leaving_checked {K : Terms} {frozen to : Digest} {x : Leaving} {depth : Nat}
    {parity : Bool} {r s : U256} (h : checkLeaving K frozen to x depth parity r s = true) :
    LeavingShown K frozen to x := by
  simp only [checkLeaving, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨state, storage⟩, ⟨a, b, nonce, balance, size, value, apart, who, opens, acct, read⟩⟩, hsig⟩ := h
  exact ⟨opens, ⟨path_checked _ _ state, a⟩, acct, ⟨nonce, balance, size⟩,
    ⟨path_checked _ _ storage, b⟩, ⟨read, value⟩, apart, who, signed_of_check hsig⟩

/-- On payment, the signed destination gets the whole units of the frozen
balance. Preserve the original collision alternative at the supplied paths. -/
theorem checked_exit_credit {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T : Nat}
    (a : EvmVkAccount K v S q T) {to : Digest} {x : Leaving} {depth : Nat}
    {parity : Bool} {r s : U256} (h : checkLeaving K v.commitment to x depth parity r s = true)
    {port : Nat} {F G : Left} (paid : takes K port F x = some G) :
    (G.credit to = F.credit to + (tokenStore S K.token x.slot).toNat / K.unit ∧
      ∀ other, other ≠ to → G.credit other = F.credit other) ∨ LeaveBroken K S q x := by
  have shown := leaving_checked h
  rcases leaving_is_the_balance a shown with amount | broken
  · obtain ⟨_, _, credit, _, _, _, other⟩ := takes_credit shown paid
    rw [amount] at credit
    exact .inl ⟨credit, other⟩
  · exact .inr broken

#assert_std_axioms path_checked signed_of_check leaving_checked checked_exit_credit

end Dreggference.Evm.SolanaSquaredEvmAccount

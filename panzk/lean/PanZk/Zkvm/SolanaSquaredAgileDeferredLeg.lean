-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagLinked
import PanZk.Zkvm.SolanaSquaredAgileEntryDefer
import PanZk.Zkvm.SolanaSquaredBook.ChildSettles

/-!
# The account and the three certificates of one deferred upgrade

Use the public fields of a checked ClosingBook leg. The receiver supplies
the typed implementations, previous history and kernel traces. It compares
both old verifier names and recomputes the public post-state with the
new verifier in force, retaining the old representation of the root.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B nm)
open PanZk.Zkvm.SolanaSquared.Fold (dgS instAt outsAt)
open PanZk.Zkvm.SolanaSquared.AgileWrap (Outer Inner Room hashBlock queried selected)
open PanZk.Zkvm.SolanaSquared.BoundStateTrace (state record)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (compression childStatement)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.ZkLean.SemVmBook (Sponge64)
open PanZk.ZkLean.KernelPrelude (bitsE)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.AgileVerifierEnv (portsE lblsE codeE tmsE tmE fmE)
open PanZk.ZkLean.SemVmBookSound (EnvEntry)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev AccountId := PanZk.ZkLean.AgileVerifier.Identity

/-- The book stores the exit and round count as words in commitments.
Only the corresponding goal expressions use an index constructor. -/
def identityName (H : Sponge64) (id : AccountId) : Dg :=
  chain (comp H) [nm H (portsE id.ports), ⟨w64 id.exit, 0#64, 0#64, 0#64⟩, nm H (lblsE id.permitted)]

def verifierName (H : Sponge64) (v : Impl) : Dg :=
  chain (comp H) [nm H (codeE v.code), nm H (tmsE v.vk), ⟨w64 v.rounds, 0#64, 0#64, 0#64⟩,
    nm H (bitsE v.bound), nm H (tmE v.com), nm H (tmsE v.view), nm H (fmE v.inv), nm H (lblsE v.labels)]

def heldWith (H : Sponge64) (m : Heap) (force : Dg) (w : Impl) (amount : Word) : Dg :=
  chain (comp H) (heldBlocks (comp H force (verifierName H w))
    (B m 0) (B m 2) amount (B m 1).b (B m 1).c)

def heldName (H : Sponge64) (m : Heap) (v w : Impl) (amount : Word) : Dg :=
  heldWith H m (verifierName H v) w amount

/-- The same private fields must explain the two public commitments.
The closing leg's signed lamport gain fixes the post-state bounty. -/
def checkAccount (m : Heap) (id : AccountId) (im w new : Impl) (post : Dg) (d0 left : Word) : Bool :=
  decide (id.exit < 2^64) && decide (im.rounds < 2^64) && (w.rounds == 0) && (new.rounds == 0) &&
  (B m 22 == verifierName block im) && (B m 23 == verifierName block w) &&
  ((left.toNat : Int) == (B m 1).a.toNat + d0.toInt) && (post == heldName block m new w left)

variable {mem : Heap} {base : Word} {pre post tx key inst : Dg} {d0 d1 nonce slot left : Word}
variable {t parent : Trace} {id : AccountId} {im w new : Impl} {args reg : Dg}

/-- The account debits exactly the prize. The finder in the certificate is
the counterparty in the transaction (in either ordering). The other
party's own leg must still be established by the transaction closer. -/
def Paid (t : Trace) (pre post tx key inst : Dg) (nonce slot d0 d1 left : Word) (im w new : Impl) : Prop :=
  let m := heapOf t.arena
  let T := state entryId t
  let q := queried T
  pre = heldName hashBlock m im w (B m 1).a ∧ post = heldName hashBlock m new w left ∧
  B m 8 = tx ∧ (B m 9).a = nonce ∧ (B m 9).b = slot ∧ B m 10 = key ∧ B m 11 = inst ∧
  Agreed hashBlock q m pre post d0 ∧ d1 = 0#64 ∧
  ∃ next ptr prize, Deferred hashBlock q m T.spongeRel (record t).carry (record t).ret next ptr prize ∧
    post = heldWith hashBlock m next w left ∧
    left.toNat + prize = (B m 1).a.toNat ∧ d0.toInt = -(prize : Int)

theorem paid_of_move (e : AgileWrap.Evidence (selected (Closing.outOf mem base)) args t)
    (gain : Closing.Gains (Closing.outOf mem base) pre post reg d0 d1)
    (place : Closing.Where (Closing.outOf mem base) tx key inst nonce slot)
    (tag : (B (heapOf t.arena) 1).d = 6#64)
    (account : checkAccount (heapOf t.arena) id im w new post d0 left = true) :
    Paid t pre post tx key inst nonce slot d0 d1 left im w new := by
  simp only [checkAccount, block_eq, Bool.and_eq_true, beq_iff_eq] at account
  obtain ⟨⟨⟨⟨_, force⟩, written⟩, balance⟩, after⟩ := account
  obtain ⟨before, returned, _, fields⟩ := e.leg gain place
  obtain ⟨next, ptr, prize, h⟩ := e.action.defers tag
  obtain ⟨bounty, g, done, remEq, debit⟩ := h.after
  have first := (e.outputs 1 (by decide)).trans gain.lamports
  have second := (e.outputs 2 (by decide)).trans gain.amount
  have paid := first.symm.trans (done.published.2 1 g rfl)
  have debit' : d0.toInt = -(prize : Int) := by rw [paid, debit]
  have sameBounty : bounty = left := BitVec.eq_of_toNat_eq (by omega)
  have installed := returned.symm.trans done.held.1
  rw [written, sameBounty] at installed
  have old := before.symm.trans h.before.1
  unfold implOf at old
  rw [force, written] at old
  have agreed := h.agreed
  rw [before, returned, first] at agreed
  exact ⟨old, after, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2, agreed,
    second.symm.trans (done.published.2 2 0#64 rfl), next, ptr, prize, h, installed, by omega, debit'⟩

/-- The closing program selects both the output and the registered proof.
All openings use the very same child trace. The history starts from a
receiver-supplied chain ending at the two pinned verifiers and the exact
256-bit root. No extraction of that history or of traces is assumed to
follow automatically from proof bytes. -/
theorem checked_deferred_leg {outer : Outer} (ds : Room → Inner) (d : Registration)
    {cfg er info : Dg}
    (call : Closing.Checked (BookSem Closing.closingBook mem (realSponge 12 0x1f)) mem base outer.name)
    (gain : Closing.Gains (Closing.outOf mem base) pre post
      (AgileWrap.terms compression (ds .step).name (ds .upgrade).name
        (chain (comp hashBlock) (expectedTerms d (identityName hashBlock id) cfg er info))) d0 d1)
    (place : Closing.Where (Closing.outOf mem base) tx key inst nonce slot)
    (check : AgileWrap.checkStatement AgileWrap.book RvCfgWrap.entryId
      (selected (Closing.outOf mem base)) parent = true)
    (child : AgileWrap.checkStatement agileBook entryId (AgileWrap.statement (heapOf parent.arena)) t = true)
    (tag : (B (heapOf t.arena) 1).d = 6#64)
    (account : checkAccount (heapOf t.arena) id im w new post d0 left = true)
    {b : Deferral} {entries : List EnvEntry} {I : Interp} {tr : Translation} {mg : Mig}
    (checked : b.checkAll (heapOf t.arena) er info entries id w new tr mg = true)
    {start : Cell'} {es : List Event}
    (run : Run' I id start es ⟨im,w,(B (heapOf t.arena) 0).nat⟩) :
    let m := heapOf t.arena
    let p := heapOf parent.arena
    let want := expectedTerms d (identityName hashBlock id) cfg er info
    let input := chain (comp hashBlock) want
    let h := B m 19
    (TransparentMachine.readBy mem base.toNat ≠ outer.D ∧
      TransparentMachine.nameOf 12 (TransparentMachine.readBy mem base.toNat) =
        TransparentMachine.nameOf 12 outer.D) ∨
    AgileWrap.TermsCollision p (ds .step).name (ds .upgrade).name input ∨
    AgileWrap.NameCollision p (ds (AgileWrap.roomOf p)).D ∨
    (termBlocks m ≠ want ∧ chain (comp hashBlock) (termBlocks m) = input ∧
      ChainIn (comp hashBlock) (asked (queried (state entryId t))) Dg.zero (termBlocks m)) ∨
    (termBlocks m = want ∧ Paid t pre post tx key inst nonce slot d0 d1 left im w new ∧
      targets m id w new tr mg ∧
      (b.admission.fault (admitsE id new) m h.a d entries ∨
       b.improvement.fault (paretoE id w new tr (Contract.bitsAt 256 (B m 12))) m h.b d entries ∨
       b.migration.fault (migratesE mg w new) m h.c d entries ∨
       Run' I id start es ⟨new,w,(B m 0).nat⟩)) := by
  rcases Closing.checked_proof call outer.D outer.child outer.desc rfl with bad | ⟨s, proof, read⟩
  · exact .inl bad
  have same (i : Nat) (hi : i < 36) :
      childStatement outer.child s i = selected (Closing.outOf mem base) i := by
    have lt : i < outer.child.stated.length := by rw [outer.size]; exact hi
    have at_i := List.getElem?_eq_getElem lt
    unfold childStatement
    rw [List.getD_eq_getElem?_getD, at_i]
    exact (read i _ at_i).symm
  have pin : dgS (childStatement outer.child s) instAt =
      dgS (selected (Closing.outOf mem base)) instAt :=
    Dg.ext (same instAt (by decide)) (same (instAt+1) (by decide))
      (same (instAt+2) (by decide)) (same (instAt+3) (by decide))
  have replayed := AgileWrap.replay_of_check (d := outer) proof same check
  rcases AgileWrap.checked_move ds _ proof replayed (pin.trans gain.terms) child with
    bad | ⟨_, bad | ⟨_, _, _, real, e⟩⟩
  · exact .inr (.inl bad)
  · exact .inr (.inr (.inl bad))
  rcases checked_certificates (id := identityName hashBlock id) (cfg := cfg) (er := er) (info := info)
      e real d rfl (.inr (.inr (.inr tag))) with clash | ⟨matchTerms, certs⟩
  · exact .inr (.inr (.inr (.inl clash)))
  have paid := paid_of_move (e.of_eq same) gain place tag account
  simp only [checkAccount, Bool.and_eq_true, beq_iff_eq] at account
  obtain ⟨⟨⟨⟨⟨⟨_, one⟩, one'⟩, _⟩, _⟩, _⟩, _⟩ := account
  exact .inr (.inr (.inr (.inr ⟨matchTerms, paid, deferred certs tag checked one one' run⟩)))

/-- Separate checks of both names matter when a prior upgrade is pending. -/
theorem other_written {m : Heap} (bad : B m 23 ≠ verifierName hashBlock w) :
    checkAccount m id im w new post d0 left = false := by
  simp [checkAccount, block_eq, bad]

theorem other_force {m : Heap} (bad : B m 22 ≠ verifierName hashBlock im) :
    checkAccount m id im w new post d0 left = false := by
  simp [checkAccount, block_eq, bad]

theorem other_post {m : Heap} (bad : post ≠ heldName hashBlock m new w left) :
    checkAccount m id im w new post d0 left = false := by
  simp [checkAccount, block_eq, bad]

theorem wrong_balance {m : Heap} (bad : (left.toNat : Int) ≠ (B m 1).a.toNat + d0.toInt) :
    checkAccount m id im w new post d0 left = false := by
  simp [checkAccount, bad]

/-- Either the entry opened the very digest the receiver calculated, or
two different choices for the verifier in force gave this same public
post-state with all other fields fixed. -/
theorem Paid.installed (paid : Paid t pre post tx key inst nonce slot d0 d1 left im w new) :
    let m := heapOf t.arena
    let T := state entryId t
    (∃ ptr prize, Deferred hashBlock (queried T) m T.spongeRel (record t).carry (record t).ret
      (verifierName hashBlock new) ptr prize ∧ d0.toInt = -(prize : Int)) ∨
    (∃ other, other ≠ verifierName hashBlock new ∧ post = heldWith hashBlock m other w left ∧
      post = heldName hashBlock m new w left) := by
  obtain ⟨_, want, _, _, _, _, _, _, _, next, ptr, prize, h, actual, _, debit⟩ := paid
  by_cases same : next = verifierName hashBlock new
  · subst next
    exact .inl ⟨ptr, prize, h, debit⟩
  · exact .inr ⟨next, same, actual, want⟩

#assert_std_axioms paid_of_move checked_deferred_leg other_written other_force other_post wrong_balance Paid.installed

variable {P : Type} {cfg : PanZk.Zkvm.SolanaSquared.Config} {be : Backend P} {e : Exec P} {s s' : L2State}
  {payer finder : Leg P} {v : VkAccount} {asset : Word}

private theorem pair_updates {l l' : Ledger} {x y : Leg P} {digest : Digest} {time : Nat}
    (moves : legAllCfg cfg be digest time l [x,y] = some l') (distinct : x.key ≠ y.key) :
    ∃ a b : VkAccount, get x.key l = some (.vk a) ∧ get y.key l = some (.vk b) ∧
      get x.key l' = some (.vk (a.after x)) ∧ get y.key l' = some (.vk (b.after y)) := by
  simp only [legAllCfg] at moves
  split at moves
  · cases moves
  rename_i middle first
  split at moves
  · cases moves
  rename_i final second
  obtain rfl := Option.some.inj moves
  obtain ⟨a, ha, _, _, rfl⟩ := legCfg_some first
  obtain ⟨b, hb, _, _, rfl⟩ := legCfg_some second
  rw [get_put, ite_eq_right distinct] at hb
  exact ⟨a, b, ha, hb, by rw [get_put, ite_eq_right distinct.symm, get_put, ite_eq_left rfl],
    by rw [get_put, ite_eq_left rfl]⟩

/-- The transaction digest names the finder in either order. The ledger
must touch each name, so a second leg at any other key will not do.
The name lookup only needs to agree on this move's queries. -/
theorem Paid.recipient (paid : Paid t pre post tx key inst nonce slot d0 d1 left im w new)
    (bc : BookCfg (comp hashBlock) (asked (queried (state entryId t))) cfg)
    (ran : exec cfg be s e = some s') (writes : e.writes = [])
    (pair : e.legs = [payer, finder] ∨ e.legs = [finder, payer])
    (matchLeg : v.states e.tx s.slot payer = legSt tx key post d0 asset d1 pre nonce slot)
    (other : B (heapOf t.arena) 12 ≠ key) :
    finder.key = wide (B (heapOf t.arena) 12) := by
  let m := heapOf t.arena
  let parties := if (B m 17).c ≠ 0#64 then [B m 12, B m 10] else [B m 10, B m 12]
  obtain ⟨_, _, atTx, _, _, _, _, agreed, _⟩ := paid
  obtain ⟨_, _, _, txEq, requests⟩ := agreed
  have names : cfg.names e.tx = some (parties.map wide) := by
    have tid : e.tx = wide tx := congrArg LegStatement.tx matchLeg
    rw [tid, ← atTx, txEq]
    exact bc.names _ parties requests
  have named : wide (B m 12) ∈ parties.map wide := by unfold parties; split <;> simp
  have pk : payer.key = wide key := congrArg LegStatement.key matchLeg
  exact other_leg_named ran writes pair names named (by rw [pk]; exact fun h => other (wide_inj h))

/-- In an accepted two-account execution without writes or exits, identify
the paying leg by its exact kernel statement and the receiving leg by the
finder key named in the checked goal. The finder gets the prize less the
fee. Both account updates are conclusions, in either leg order. -/
theorem Paid.settled (paid : Paid t pre post tx key inst nonce slot d0 d1 left im w new)
    (bc : BookCfg (comp hashBlock) (asked (queried (state entryId t))) cfg)
    (ran : exec cfg be s e = some s') (writes : e.writes = []) (exits : e.exits = [])
    (pair : e.legs = [payer, finder] ∨ e.legs = [finder, payer])
    (old : get payer.key s.accounts = some (.vk v))
    (matchLeg : v.states e.tx s.slot payer = legSt tx key post d0 asset d1 pre nonce slot)
    (other : B (heapOf t.arena) 12 ≠ key) :
    finder.key = wide (B (heapOf t.arena) 12) ∧
    be.leg v.vk (legSt tx key post d0 asset d1 pre nonce slot) payer.proof = true ∧
    ∃ u : VkAccount, get (wide (B (heapOf t.arena) 12)) s.accounts = some (.vk u) ∧
      get (wide (B (heapOf t.arena) 12)) s'.accounts = some (.vk (u.after finder)) ∧
      get (wide key) s'.accounts = some (.vk (v.after payer)) ∧
      (v.after payer).commitment = wide post ∧
      ∃ prize : Nat, left.toNat + prize = (B (heapOf t.arena) 1).a.toNat ∧
        net (v.after payer).port native = net v.port native - prize ∧
        net (u.after finder).port native + e.fee = net u.port native + prize := by
  have recipient := paid.recipient bc ran writes pair matchLeg other
  have k : payer.key = wide key := congrArg LegStatement.key matchLeg
  have distinct : payer.key ≠ finder.key := by
    rw [recipient, k]
    exact fun h => other (wide_inj h.symm)
  have accepts := two_leg_checked ran writes pair distinct old
  rw [matchLeg] at accepts
  refine ⟨recipient, accepts, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, noAsset, _, _, prize, _, _, remaining, debit⟩ := paid
  obtain ⟨_, _, l, written, l', emptyWrites, moves, balancedFlow, _, rfl⟩ := clear_some (exec_clears ran).2
  rw [writes, writeAll] at emptyWrites
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj emptyWrites)
  have update : ∃ u : VkAccount, get finder.key s.accounts = some (.vk u) ∧
      get finder.key l' = some (.vk (u.after finder)) ∧ get payer.key l' = some (.vk (v.after payer)) := by
    rcases pair with fwd | rev
    · rw [fwd] at moves
      obtain ⟨a,b,ha,hb,ha',hb'⟩ := pair_updates moves distinct
      obtain rfl := Account.vk.inj (Option.some.inj (ha.symm.trans old))
      exact ⟨b,hb,hb',ha'⟩
    · rw [rev] at moves
      obtain ⟨b,a,hb,ha,hb',ha'⟩ := pair_updates moves distinct.symm
      obtain rfl := Account.vk.inj (Option.some.inj (ha.symm.trans old))
      exact ⟨b,hb,hb',ha'⟩
  obtain ⟨u, h, h', hv⟩ := update
  have deltas : payer.deltas = deltasOf d0 asset d1 := congrArg LegStatement.deltas matchLeg
  have withdrawn : net (ofDeltas payer.deltas) native = -(prize : Int) := by
    rw [deltas, noAsset]
    by_cases zero : asset = 0#64 <;> simp [deltasOf, zero, ofDeltas, net, debit]
  rw [recipient] at h h'
  rw [k] at hv
  refine ⟨u, h, h', hv, congrArg LegStatement.after matchLeg, prize, remaining, ?_, ?_⟩
  · simp only [VkAccount.after, net_adjust, withdrawn]
    omega
  · have even := balanced_net balancedFlow native
    simp only [VkAccount.after, net_adjust]
    rcases pair with fwd | rev
    · simp [flow, exits, fwd, amounts, net_append, net, withdrawn] at even
      omega
    · simp [flow, exits, rev, amounts, net_append, net, withdrawn] at even
      omega

#assert_std_axioms Paid.recipient Paid.settled

end PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

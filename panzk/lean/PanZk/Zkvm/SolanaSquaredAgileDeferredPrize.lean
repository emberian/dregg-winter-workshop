-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDeferredLeg
import PanZk.Zkvm.SolanaSquaredAgileAstStep
import PanZk.Zkvm.SolanaSquaredAgileSteps

/-!
# The finder's credit in steps of the two named programs

A pending deferral has two old verifiers. Certificates about the root refer to
the one it was written for. Payment measures the saving over the verifier in
force. Use the implementation openings from the checked move to recover both
programs at their actual code pointers, then apply the step count theorem.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B Nm chainBlocks chain_asked)
open PanZk.Zkvm.SolanaSquared.AgileWrap (hashBlock queried)
open PanZk.Zkvm.SolanaSquared.BoundStateTrace (state)
open PanZk.ZkLean.SemVmBook (Block64)
open PanZk.ZkLean.SemVmBookSound (HashEvent exprHashBlocks)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.AgileVerifierEnv (codeE)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {t : Trace} {pre post tx key inst : Dg} {d0 d1 nonce slot left : Word} {im w new : Impl}

/-- Only the code expression and the eight implementation fields have to
be compared with a program opening to identify the code. -/
def programBlocks (v : Impl) : List Block64 :=
  exprHashBlocks hashBlock .empty (codeE v.code) ++ chainBlocks hashBlock Dg.zero (verifierFields hashBlock v)

def priceQueries (t : Trace) (im new : Impl) (b : Block64) : Prop :=
  queried (state entryId t) b ∨ b ∈ programBlocks im ∨ b ∈ programBlocks new

private theorem program_at {v : Impl} {ptr p rounds : Word} {dg : Dg}
    (src : CountSource t im new)
    (opened : ImplOpened hashBlock (queried (state entryId t)) (heapOf t.arena)
      (state entryId t).spongeRel ptr dg p rounds)
    (eq : dg = verifierName hashBlock v)
    (scope : ∀ b ∈ programBlocks v, priceQueries t im new b)
    (reg : Ast.RegCode v.code) (nb : ¬ HashEvent hashBlock (priceQueries t im new)) :
    CodeAt (heapOf t.arena) p v.code := by
  let q := priceQueries t im new
  have incl : ∀ b, queried (state entryId t) b → q b := fun _ h => .inl h
  have hs : IsComp (comp hashBlock) (asked q) (state entryId t).spongeRel := by
    intro a b r hr
    obtain ⟨same, used⟩ := src.compression a b r hr
    exact ⟨same, incl _ used⟩
  have dict : Ast.Dict hashBlock q (heapOf t.arena) := fun k =>
    ⟨(src.dictionary k).1, fun b h => incl _ ((src.dictionary k).2 b h)⟩
  obtain ⟨_, _, code, vk, bound, com, view, inv, labels, read, _, _, _, _, _, _, dig, queries⟩ := opened
  have field : ChainIn (comp hashBlock) (asked q) Dg.zero (verifierFields hashBlock v) :=
    chain_asked fun b h => scope b (List.mem_append_right _ h)
  have fields := chain_eq (Contract.unbroken nb) (weaken_chain incl queries) field (dig.symm.trans eq)
  have name : Nm hashBlock q code (codeE v.code) :=
    ⟨(List.cons.inj fields).1, fun b h => scope b (List.mem_append_left _ h)⟩
  exact (Ast.checked_read hs dict read).codeAt name reg nb

def PriceFault (t : Trace) (post : Dg) (left : Word) (im w new : Impl) : Prop :=
  HashEvent hashBlock (priceQueries t im new) ∨
    ∃ other, other ≠ verifierName hashBlock new ∧ post = heldWith hashBlock (heapOf t.arena) other w left ∧
      post = heldName hashBlock (heapOf t.arena) new w left

/-- Neither code pointer nor either successful count is required of the
caller. The old program is identified by block 22, even when block 23 differs. -/
theorem Paid.price (paid : Paid t pre post tx key inst nonce slot d0 d1 left im w new) :
    PriceFault t post left im w new ∨
      (codeSteps new.code < codeSteps im.code ∧
       left.toNat + prizeFor (heapOf t.arena) im new = (B (heapOf t.arena) 1).a.toNat ∧
       d0.toInt = -(prizeFor (heapOf t.arena) im new : Int)) := by
  by_cases bad : HashEvent hashBlock (priceQueries t im new)
  · exact .inl (.inl bad)
  rcases paid.installed with ⟨p, prize, h, debit⟩ | aliasing
  · obtain ⟨_, _, _, _, _, _, _, _, _, src, _, _, _, _, _, leftEq, sent⟩ := paid
    have atNew := program_at src h.opened rfl (fun _ hb => .inr (.inr hb)) src.newReg bad
    obtain ⟨_, _, _, opened, count⟩ := h.prize_of_steps atNew
    have atOld := program_at src opened src.force (fun _ hb => .inr (.inl hb)) src.oldReg bad
    obtain ⟨fewer, amount⟩ := count im.code atOld
    rw [amount] at debit
    have bill : d0.toInt = -(prizeFor (heapOf t.arena) im new : Int) := debit
    exact .inr ⟨fewer, by omega, bill⟩
  · exact .inl (.inr aliasing)

variable {P : Type} {cfg : PanZk.Zkvm.SolanaSquared.Config} {be : Backend P} {e : Exec P}
  {s s' : L2State} {payer finder : Leg P} {v : VkAccount} {asset : Word}

/-- The same prize accounts for all three changes: remaining bounty,
payer port and finder port after fees. The ledger determines the other
leg's key in either order. No code address or balance equation is an input. -/
theorem Paid.settled_by_steps (paid : Paid t pre post tx key inst nonce slot d0 d1 left im w new)
    (bc : BookCfg (comp hashBlock) (asked (queried (state entryId t))) cfg)
    (ran : exec cfg be s e = some s') (writes : e.writes = []) (exits : e.exits = [])
    (pair : e.legs = [payer, finder] ∨ e.legs = [finder, payer])
    (old : get payer.key s.accounts = some (.vk v))
    (matchLeg : v.states e.tx s.slot payer = legSt tx key post d0 asset d1 pre nonce slot)
    (other : B (heapOf t.arena) 12 ≠ key) :
    let m := heapOf t.arena
    let prize := prizeFor m im new
    PriceFault t post left im w new ∨
    (codeSteps new.code < codeSteps im.code ∧ left.toNat + prize = (B m 1).a.toNat ∧
      finder.key = wide (B m 12) ∧
      be.leg v.vk (legSt tx key post d0 asset d1 pre nonce slot) payer.proof = true ∧
      get (wide key) s'.accounts = some (.vk (v.after payer)) ∧
      (v.after payer).commitment = wide post ∧
      net (v.after payer).port native = net v.port native - prize ∧
      ∃ u : VkAccount, get (wide (B m 12)) s.accounts = some (.vk u) ∧
        get (wide (B m 12)) s'.accounts = some (.vk (u.after finder)) ∧
        net (u.after finder).port native + e.fee = net u.port native + prize) := by
  rcases paid.price with fault | ⟨fewer, bill, _⟩
  · exact .inl fault
  obtain ⟨dest, accepted, u, before, after, got, held, p, remaining, sent, received⟩ :=
    paid.settled bc ran writes exits pair old matchLeg other
  have eq : p = prizeFor (heapOf t.arena) im new := by omega
  subst p
  exact .inr ⟨fewer, remaining, dest, accepted, got, held, sent, u, before, after, received⟩

private theorem capped_sum {a b c rate start middle : Nat}
    (ab : b < a) (bc : c < b) (used : middle + min (rate * (a - b)) start = start) :
    min (rate * (a - b)) start + min (rate * (b - c)) middle = min (rate * (a - c)) start := by
  rw [show a - c = (a - b) + (b - c) by omega, Nat.mul_add]
  omega

/-- Splitting an upgrade saves no extra steps. The second deferral can
have a different finder. It spends only the residual bounty, even if the
first drained it. The same intermediate commitment must connect the two
receipts. If it opens at two different bounty values we retain both
openings, just as for the installed verifier in Paid.installed. -/
theorem Paid.two_prices {t' : Trace} {via tx' : Dg} {mid : Impl} {rest nonce' slot' g0 g1 : Word}
    (first : Paid t pre via tx key inst nonce slot d0 d1 left im w mid)
    (second : Paid t' via post tx' key inst nonce' slot' g0 g1 rest mid w new)
    (rate : (B (heapOf t'.arena) 4).c = (B (heapOf t.arena) 4).c) :
    let m := heapOf t.arena
    let n := heapOf t'.arena
    PriceFault t via left im w mid ∨ PriceFault t' post rest mid w new ∨
    (left ≠ (B n 1).a ∧ via = heldName hashBlock m mid w left ∧
      via = heldName hashBlock n mid w (B n 1).a) ∨
    (codeSteps new.code < codeSteps mid.code ∧ codeSteps mid.code < codeSteps im.code ∧
      d0.toInt + g0.toInt = -(prizeFor m im new : Int) ∧
      rest.toNat + prizeFor m im new = (B m 1).a.toNat) := by
  rcases first.price with bad | ⟨ab, used, sent⟩
  · exact .inl bad
  rcases second.price with bad | ⟨bc, remaining, paid⟩
  · exact .inr (.inl bad)
  by_cases same : left = (B (heapOf t'.arena) 1).a
  · unfold prizeFor at used sent remaining paid
    rw [rate, ← same] at remaining paid
    have total := capped_sum ab bc used
    refine .inr (.inr (.inr ⟨bc, ab, ?_, ?_⟩)) <;> unfold prizeFor <;> omega
  · exact .inr (.inr (.inl ⟨same, first.2.1, second.1⟩))


open PanZk.Zkvm.SolanaSquared.AgileWrap (Outer Inner Room selected)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (compression)
open PanZk.Zkvm.TransparentDuplex (realSponge)

/-- The three wrapper exceptions retained by checked_leg. -/
def WrapperFault (outer : Outer) (ds : Room → Inner) (args : Dg) (mem : Heap)
    (base : Word) (parent : Trace) : Prop :=
  let p := heapOf parent.arena
  (TransparentMachine.readBy mem base.toNat ≠ outer.D ∧
    TransparentMachine.nameOf 12 (TransparentMachine.readBy mem base.toNat) =
      TransparentMachine.nameOf 12 outer.D) ∨
  AgileWrap.TermsCollision p (ds .step).name (ds .upgrade).name args ∨
  AgileWrap.NameCollision p (ds (AgileWrap.roomOf p)).D

/-- Compare the two signed debits starting at the closing calls. They
name one account, instance and terms, and the first post-state is exactly
the second pre-state. Only the two calls are required here. No claim is
made that an intervening transaction could not have occurred. -/
theorem checked_pair_price {outer : Outer} (ds : Room → Inner) (args : Dg)
    {mem mem' : Heap} {base base' : Word} {parent parent' t' : Trace}
    {via tx' : Dg} {id : AccountId} {mid : Impl} {rest nonce' slot' g0 g1 : Word}
    (first : Closing.Checked (BookSem Closing.closingBook mem (realSponge 12 0x1f)) mem base outer.name)
    (gain : Closing.Gains (Closing.outOf mem base) pre via
      (AgileWrap.terms compression (ds .step).name (ds .upgrade).name args) d0 d1)
    (place : Closing.Where (Closing.outOf mem base) tx key inst nonce slot)
    (check : AgileWrap.checkStatement AgileWrap.book RvCfgWrap.entryId
      (selected (Closing.outOf mem base)) parent = true)
    (child : AgileWrap.checkStatement agileBook entryId (AgileWrap.statement (heapOf parent.arena)) t = true)
    (tag : (B (heapOf t.arena) 1).d = 6#64)
    (account : checkAccount (heapOf t.arena) id im w mid via d0 left = true)
    (second : Closing.Checked (BookSem Closing.closingBook mem' (realSponge 12 0x1f)) mem' base' outer.name)
    (gain' : Closing.Gains (Closing.outOf mem' base') via post
      (AgileWrap.terms compression (ds .step).name (ds .upgrade).name args) g0 g1)
    (place' : Closing.Where (Closing.outOf mem' base') tx' key inst nonce' slot')
    (check' : AgileWrap.checkStatement AgileWrap.book RvCfgWrap.entryId
      (selected (Closing.outOf mem' base')) parent' = true)
    (child' : AgileWrap.checkStatement agileBook entryId (AgileWrap.statement (heapOf parent'.arena)) t' = true)
    (tag' : (B (heapOf t'.arena) 1).d = 6#64)
    (account' : checkAccount (heapOf t'.arena) id mid w new post g0 rest = true) :
    let m := heapOf t.arena
    let n := heapOf t'.arena
    WrapperFault outer ds args mem base parent ∨ WrapperFault outer ds args mem' base' parent' ∨
    (termBlocks m ≠ termBlocks n ∧ args = chain (comp hashBlock) (termBlocks m) ∧
      args = chain (comp hashBlock) (termBlocks n)) ∨
    PriceFault t via left im w mid ∨ PriceFault t' post rest mid w new ∨
    (left ≠ (B n 1).a ∧ via = heldName hashBlock m mid w left ∧
      via = heldName hashBlock n mid w (B n 1).a) ∨
    (codeSteps new.code < codeSteps mid.code ∧ codeSteps mid.code < codeSteps im.code ∧
      d0.toInt + g0.toInt = -(prizeFor m im new : Int) ∧
      rest.toNat + prizeFor m im new = (B m 1).a.toNat) := by
  rcases AgileWrap.checked_leg outer ds args first gain place check child with
    bad | bad | ⟨_, bad | ⟨a, _⟩⟩
  · exact .inl (.inl bad)
  · exact .inl (.inr (.inl bad))
  · exact .inl (.inr (.inr bad))
  right
  rcases AgileWrap.checked_leg outer ds args second gain' place' check' child' with
    bad | bad | ⟨_, bad | ⟨b, _⟩⟩
  · exact .inl (.inl bad)
  · exact .inl (.inr (.inl bad))
  · exact .inl (.inr (.inr bad))
  right
  by_cases same : termBlocks (heapOf t.arena) = termBlocks (heapOf t'.arena)
  · have rate := congrArg Dg.c (List.cons.inj (List.cons.inj same).2).1.symm
    exact .inr (Paid.two_prices (paid_of_move a gain place tag account)
      (paid_of_move b gain' place' tag' account') rate)
  · exact .inl ⟨same, a.commitment, b.commitment⟩

#assert_std_axioms Paid.price Paid.settled_by_steps Paid.two_prices checked_pair_price

end PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver

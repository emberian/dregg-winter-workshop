-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5ShieldPayer
import PanZk.Zkvm.SolanaSquaredPool5ShieldSound
import PanZk.Zkvm.SolanaSquaredClosingTree
import PanZk.Zkvm.SemVmHiddenSettlement
import PanZk.WitnessedCall.ValueCommitGadgets

/-!
# Both private claims of the faucet transaction

The signed leg and the positive Shield use the same heap. Compare with the
expected account pair, current transaction, two claims in order and the
receiver's entry record. The salt comes from both note bodies and the
payer's nonce. The receiver advances at its own nonce.

These are raw Signer and v5 Shielded keys. The closing leaves both claims
to this receiver. No bound-key registration or zero-claims custody proof
is inferred from a local check.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5ShieldPayer

open PanZk.Zkvm.SemBookWP (Heap SpongeRel)
open PanZk.Zkvm.SemVmState (spineWord)
open PanZk.Zkvm.SemVmRefine (BookSem SRec)
open PanZk.Zkvm.SemVmRegionsEmit (sponge64InitState)
open PanZk.Zkvm.SemVmLinks (Trace heapOf spongeReal_of_length spongeReal_append)
open PanZk.Zkvm.HiddenPlacement (Geom)
open PanZk.Zkvm.HiddenBookSound (Shape readTrace zkHash)
open PanZk.Zkvm.HiddenSponge (turbo turbo_words blocks SpongeSat read_isComp)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.WitnessedCall.Text (ksOf lanesOf lanesOf_ksOf perm_lane)
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- Materialize the 25 lanes once per permutation, including at replay. -/
def p12 (a : List Word) : List Word :=
  (List.range 25).map (lanesOf (Dsig.Emit.keccakP12 (ksOf a)))

theorem p12_eq : p12 = keccakPerm 12 := by
  funext a
  unfold p12 keccakPerm
  apply List.map_congr_left
  intro i hi
  exact (perm_lane (fun j => if j < 25 then a.getD j 0#64 else 0#64) (ksOf a) (fun j hj => by
    rw [lanesOf_ksOf a j hj, ite_eq_left hj]; rfl) i (List.mem_range.mp hi)).symm

/-- The step's unframed hash64, including its domain and final padding. -/
def hashPair (a b : Dg) : Dg :=
  let init := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0#64
  let out := lanesOf (Dsig.Emit.keccakP12 (ksOf ((List.range 25).map init)))
  ⟨out 0, out 1, out 2, out 3⟩

theorem hashPair_eq : hashPair = turbo := by
  funext a b
  let init := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0#64
  let st := (List.range 25).map init
  have lanes := perm_lane init (ksOf st) (fun j hj => by
    rw [lanesOf_ksOf st j hj]
    simp [st, List.getD_eq_getElem?_getD, hj])
  let out := PanZk.Zkvm.SemVmRegionsEmit.keccakPRounds 12 12 init
  have same : (⟨out 0, out 1, out 2, out 3⟩ : Dg) = hashPair a b :=
    Dg.ext (lanes 0 (by decide)) (lanes 1 (by decide)) (lanes 2 (by decide)) (lanes 3 (by decide))
  apply dg_of_words
  rw [turbo_words]
  exact (congrArg Dg.words same).symm

theorem hashPair_real : IsComp hashPair All (realSponge 12 0x1f) := by
  rw [hashPair_eq]
  intro a b y s
  have real := spongeReal_of_length s (by simp [Dg.words])
  exact ⟨dg_of_words ((spongeReal_append rfl real).trans (turbo_words a b).symm), trivial⟩

/-- Rebuild tx_of(shield_salt(notes, payerNonce), [], [payer, notes]).
Both commitments and their order come from the receiving program. -/
def transaction (m : Heap) (f : Funding) : Dg :=
  chain hashPair [hashPair (Pool5Shield.salt p12 m) Dg.zero, f.payer, f.notes]

/-- This is the signature and claim comparison. Acceptance also requires
the successful private state run consumed by funded. -/
def checkPair (m : Heap) (f : Funding) (claims : List Dg) (e : Evidence) : Bool :=
  check hashPair m f claims e &&
    decide (Pool5Shield.v5Key p12 m = f.notesVk ∧ transaction m f = f.tx)

/-- The state input is exactly the before-root followed by the four raw
verifier words. Check the header of the supplied run. -/
def entry (r : SRec) (f : Funding) : Bool :=
  decide (r.region = 0#64 ∧ r.status = 0#64 ∧ r.carry = f.before.words ++ f.notesVk.words)

def Funding.outs (f : Funding) : List Word :=
  [3, f.cash, f.tokens] ++ f.tx.words ++ [f.notesNonce, f.slot] ++ f.notes.words ++ f.inst.words

structure Funded (m : Heap) (r : SRec) (f : Funding) (claims : List Dg) (e : Evidence) : Prop where
  debit : Authorized hashPair m f claims e
  tx : transaction m f = f.tx
  receive : Pool5Shield.Checked hashPair All p12 m f.notesVk f.before
  post : recAt m (m r.ret).1 = f.after
  outputs : Pool5Leg.outputs m (m r.ret).2 17 = f.outs

variable {m : Heap} {r : SRec} {f : Funding} {claims : List Dg} {e : Evidence}

theorem funded (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true) :
    Funded m r f claims e := by
  obtain ⟨id, status, carry⟩ := of_decide_eq_true header
  obtain ⟨paid, pins⟩ := Bool.and_eq_true_iff.mp ok
  have signed := authorized paid
  have perm : IsPerm p12 (realSponge 12 0x1f) := by
    rw [p12_eq]
    exact isPerm_real 12 0x1f
  obtain ⟨⟨post, outs⟩, credit⟩ := Pool5Shield.book_entry_sound hashPair_real perm run id status
  rw [carry] at credit
  refine ⟨signed, (of_decide_eq_true pins).2, credit, ?_, ?_⟩
  · exact post.trans (congrArg Funding.after signed.same)
  · exact outs.trans (congrArg Funding.outs signed.same)

/-- The old balance ports determine the new ones. Both successful
computations use the exact asset and amounts of the signed leg. -/
theorem Funded.conserved {p q a b : Dg} (h : Funded m r f claims e)
    (debit : debitPort p f.cash f.asset f.tokens = some q)
    (credit : Pool5Shield.creditPort a f.cash f.asset f.tokens = some b) :
    q.c = f.asset ∧ b.c = f.asset ∧
    q.b.toNat + b.b.toNat = p.b.toNat + a.b.toNat ∧
    q.d.toNat + b.d.toNat = p.d.toNat + a.d.toNat := by
  obtain ⟨pc, pt, step⟩ := debitPort_sound h.debit.valid debit
  obtain ⟨c, asset, t⟩ := debit_balances h.debit.valid pc pt step
  have ac : a.b.toNat < lim ∧ a.d.toNat < lim := by
    unfold Pool5Shield.creditPort at credit
    split at credit
    · rename_i ok
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok.2.2.2.2.1,
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok.2.2.2.2.2⟩
    · cases credit
  have frame := h.debit.same
  subst f
  obtain ⟨_, asset', c', _, t', _⟩ := h.receive.credits ac.1 ac.2 (Pool5Shield.creditPort_sound credit)
  refine ⟨asset, asset', ?_, ?_⟩
  · rw [c', ← c]
    simp only [read]
    omega
  · rw [t', ← t]
    simp only [read]
    omega

/-- Reject a substituted receiver even if the caller supplied a valid
signature for the amounts. -/
theorem reject_other_notes (wrong : recAt m 2 ≠ f.notes) :
    checkPair m f claims e = false := by
  rw [checkPair, wrong_recipient wrong, Bool.false_and]

theorem reject_other_opening (wrong : transaction m f ≠ f.tx) :
    checkPair m f claims e = false := by
  exact Bool.eq_false_iff.mpr fun h => wrong (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).2

/-- The finite additional hash queries of this receiver. The real sponge
rule above needs no collision assumption. Comparison below uses only the
queries of the closing and this opening. -/
def Funding.queries (f : Funding) : Queries :=
  chainInputs hashPair Dg.zero (f.claims hashPair) ++
    (chainInputs hashPair Dg.zero f.debit ++ chainInputs hashPair Dg.zero f.credit)

/-- An opening of the closing output must actually leave the debit and
credit in this order. In particular neither one can be dropped. The
debit discharges through Call.leg. The second claim opens the exact
positive transition established by the private receiver. -/
theorem closing_pair {Q : Asked} {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {pre post deposits exits : Dg} {n : Word}
    (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true)
    (cov : Covers Q f.queries)
    (closed : Closing.Runs hashPair Q ev Says f.inst pre post
      (n :: ((chain hashPair claims).words ++ (deposits.words ++ exits.words)))) :
    Book.Broken hashPair Q ∨
      (Funded m r f claims e ∧
       Held hashPair Q (l1Backend hashPair Q (signer (signature m) e) f.inst) f.inst
         (chain hashPair f.debit) ∧
       ChainIn hashPair Q Dg.zero f.credit ∧
       ∃ (ps : List Part) (l : List (Dg × Bool)), Linked hashPair Q f.inst pre ps ∧
         lastRoot pre ps = post ∧ l.map (·.1) = (total ps).claims ∧
         (∀ y, (y, true) ∈ l → Closing.ShownBy hashPair Q ev Says
           (Closing.Runs hashPair Q ev Says) f.inst y) ∧
         Closing.kept l = [chain hashPair f.debit, chain hashPair f.credit]) := by
  by_cases nb : Book.Broken hashPair Q
  · exact .inl nb
  have paid := funded run header ok
  obtain ⟨ps, x, l, ⟨_, linked, last, totalEq, _⟩, _, all, shown, kept, words⟩ := closed.unfold
  rw [paid.debit.pair] at words
  simp only [Ac.words, List.cons.injEq] at words
  obtain ⟨_, eq⟩ := words
  obtain ⟨first, _⟩ := List.append_inj eq rfl
  have digest := dg_of_words first
  unfold Funding.queries at cov
  exact .inr ⟨paid, paid.debit.held cov.split.2.split.1.chain, cov.split.2.split.2.chain,
    ps, l, linked, last, by rw [totalEq]; exact all, shown,
    chain_eq nb kept cov.split.1.chain digest.symm⟩

/-- Isolated Batch::prove / StepChain::verify case. Both crossing lists
are empty. The checked step supplies the batch and hence the singleton
closing, with the claims left for these two receivers. -/
def stepWords (n : Word) (claims : List Dg) : List Word :=
  n :: ((chain hashPair claims).words ++ (Dg.zero.words ++ Dg.zero.words))

theorem step_pair {Q : Asked} {sponge : SpongeRel} {mem : Heap} {s : SRec} {n : Word}
    (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true)
    (hs : IsComp hashPair Q sponge) (cov : Covers Q f.queries)
    (step : BookSem solanaSquaredStepBook mem sponge s)
    (id : s.region = 0#64) (status : s.status = 0#64) (inst : dgAt s.carry 4 = f.inst)
    (statement : (List.range 13).map (spineWord mem (mem s.ret).2) = stepWords n claims) :
    Book.Broken hashPair Q ∨
      (Funded m r f claims e ∧
       Held hashPair Q (l1Backend hashPair Q (signer (signature m) e) f.inst) f.inst
         (chain hashPair f.debit) ∧
       ChainIn hashPair Q Dg.zero f.credit ∧
       (∃ x : Left, BookStep hashPair Q (dgAt s.carry 0) f.inst (recAt mem (mem s.ret).1) x ∧
         x.claims = f.claims hashPair ∧ x.deposits = [] ∧ x.exits = [] ∧ x.acts = n.toNat) ∧
       ∀ {E : Type} (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop),
         Closing.Runs hashPair Q ev Says f.inst (dgAt s.carry 0) (recAt mem (mem s.ret).1)
           (stepWords n claims)) := by
  by_cases nb : Book.Broken hashPair Q
  · exact .inl nb
  have batch := Closing.checkedBatch_of_step_semantics hs step id status
  rw [inst, statement] at batch
  have paid := funded run header ok
  unfold Funding.queries at cov
  refine .inr ⟨paid, paid.debit.held cov.split.2.split.1.chain, cov.split.2.split.2.chain, ?_,
    fun ev Says => Closing.Runs.fold (Closing.run_closed batch)⟩
  obtain ⟨x, tape, hin, words, small⟩ := batch.opening
  rw [paid.debit.pair] at words
  simp only [stepWords, Ac.words, List.cons.injEq] at words
  obtain ⟨count, rest⟩ := words
  obtain ⟨cl, rest⟩ := List.append_inj rest rfl
  obtain ⟨ds, es⟩ := List.append_inj rest rfl
  refine ⟨x, tape, chain_eq nb hin.claims cov.split.1.chain (dg_of_words cl),
    inBlocks_inj (chain_eq nb hin.deposits (m := inBlocks []) trivial (dg_of_words ds)),
    outBlocks_inj (chain_eq nb hin.exits (m := outBlocks []) trivial (dg_of_words es)), ?_⟩
  rw [← count]
  simp [zeroAc, Ac.after, w64_toNat small]

/-- Private receiver semantics for this particular transaction. A credit
requires a successful derivation of the exact program from the same heap,
the entry, the signer check and the full statement. This does not change
Native.proves or grant a raw key a closing lane. -/
def Credit (m : Heap) (r : SRec) (f : Funding) (claims : List Dg) (e : Evidence)
    (vk : Digest) (st : LegStatement) : Prop :=
  BookSem Pool5Shield.book m (realSponge 12 0x1f) r ∧ entry r f = true ∧
  checkPair m f claims e = true ∧ vk = wide f.notesVk ∧
  st = legSt f.tx f.notes f.after f.cash f.asset f.tokens f.before f.notesNonce f.slot

open Classical in
noncomputable def receiver (Q : Asked) (m : Heap) (r : SRec) (f : Funding)
    (claims : List Dg) (e : Evidence) : Backend (Seen Unit) :=
  let base := l1Backend hashPair Q (signer (signature m) e) f.inst
  { base with leg := fun vk st p => match p with
      | .proof => decide (Credit m r f claims e vk st)
      | _ => base.leg vk st p }

variable {Q : Asked}

theorem receiver_credit {vk : Digest} {st : LegStatement}
    (ok : (receiver Q m r f claims e).leg vk st .proof = true) :
    Funded m r f claims e ∧ vk = wide f.notesVk ∧
      st = legSt f.tx f.notes f.after f.cash f.asset f.tokens f.before f.notesNonce f.slot := by
  classical
  have h : Credit m r f claims e vk st := of_decide_eq_true ok
  exact ⟨funded h.1 h.2.1 h.2.2.1, h.2.2.2⟩

theorem receiver_sigs : TakesSigs hashPair Q (receiver Q m r f claims e) f.inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path _ still h := ⟨.oneTime ps path, by
    classical
    exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, u, still, h⟩⟩
  change := (l1Backend_sigs (H := hashPair) (Q := Q) (signer (signature m) e) f.inst).change

/-- Both discharges use one backend. The proof branch is possible only
for the receipt characterized by receiver_credit. -/
theorem held_pair (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true)
    (cov : Covers Q f.queries) :
    ∀ y ∈ f.claims hashPair, Held hashPair Q (receiver Q m r f claims e) f.inst y := by
  classical
  have h := funded run header ok
  unfold Funding.queries at cov
  intro y mem
  simp only [Funding.claims, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, .leg f.tx f.payer f.payerCom (0#64 - f.cash) f.asset (0#64 - f.tokens)
      f.payerCom (signerVk f.payer) f.payerNonce f.slot (.signer (wide f.payer))
      (Call.finds_ok (Q := Q) h.debit.found), cov.split.2.split.1.chain, rfl⟩
  · have seen : Credit m r f claims e (wide f.notesVk)
        (legSt f.tx f.notes f.after f.cash f.asset f.tokens f.before f.notesNonce f.slot) :=
      ⟨run, header, ok, rfl, rfl⟩
    exact ⟨_, .leg f.tx f.notes f.after f.cash f.asset f.tokens f.before f.notesVk
      f.notesNonce f.slot .proof (decide_eq_true seen), cov.split.2.split.2.chain, rfl⟩

/-- Run the two kernel legs in order on one ledger. The first put
cannot shadow the second lookup, and the update advances both nonces
from the values in the same verified frame. -/
theorem execute_pair (Q : Asked) {l : Ledger} {u v : VkAccount} {p q : Dg}
    (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true)
    (payer : get (wide f.payer) l = some (.vk u)) (gu : GoodVk u)
    (uvk : u.vk = wide (signerVk f.payer)) (uc : u.commitment = wide f.payerCom)
    (un : u.nonce = f.payerNonce.toNat)
    (notes : get (wide f.notes) l = some (.vk v)) (gv : GoodVk v)
    (vvk : v.vk = wide f.notesVk) (vc : v.commitment = wide f.before)
    (vn : v.nonce = f.notesNonce.toNat)
    (debit : debitPort (portW u.port) f.cash f.asset f.tokens = some p)
    (credit : Pool5Shield.creditPort (portW v.port) f.cash f.asset f.tokens = some q) :
    let a := f.debitLeg
    let b := Pool5Shield.creditLeg m (Seen.proof : Seen Unit)
    legAll (receiver Q m r f claims e) (wide f.tx) f.slot.toNat l [a,b] =
      some (put (wide f.notes) (.vk (v.after b)) (put (wide f.payer) (.vk (u.after a)) l)) ∧
    (u.after a).nonce = u.nonce + 1 ∧ (v.after b).nonce = v.nonce + 1 ∧
    portW (u.after a).port = p ∧ portW (v.after b).port = q ∧
    p.b.toNat + q.b.toNat = (portW u.port).b.toNat + (portW v.port).b.toNat ∧
    p.d.toNat + q.d.toNat = (portW u.port).d.toNat + (portW v.port).d.toNat := by
  classical
  have h := funded run header ok
  have same := h.debit.same
  subst f
  obtain ⟨first, _, _, _, _, nu, pu⟩ := h.debit.execute Q payer gu uvk uc un debit
  obtain ⟨ne, _, _, _, _, _, _, room⟩ := of_decide_eq_true h.debit.valid
  let l' := put (wide (read m).payer) (.vk (u.after (read m).debitLeg)) l
  have secondKey : get (wide (read m).notes) l' = some (.vk v) := by
    unfold l'
    rw [get_put, ite_eq_right (fun eq => ne (wide_inj eq))]
    exact notes
  have second := (h.receive.execute_iff (receiver Q m r (read m) claims e) .proof
    secondKey gv vvk vc vn room credit).mpr (decide_eq_true
      (show Credit m r (read m) claims e (wide (recAt m 8))
        (legSt (recAt m 0) (recAt m 2) (recAt m 16) (m 808).1 (m 7).2 (m 816).1
          (recAt m 34) (m 6).1 (m 6).2) from ⟨run, header, ok, rfl, rfl⟩))
  obtain ⟨_, _, _, _, nv, _, pv⟩ := h.receive.after (Seen.proof : Seen Unit) gv vvk vc vn room credit
  have actual : leg (receiver Q m r (read m) claims e) (wide (read m).tx)
      (read m).slot.toNat l (read m).debitLeg = some l' := by
    unfold leg at first ⊢
    have found : get (read m).debitLeg.key l = some (.vk u) := payer
    rw [found] at first ⊢
    exact first
  refine ⟨?_, nu.trans (congrArg (· + 1) un.symm), nv.trans (congrArg (· + 1) vn.symm),
    pu, pv, (h.conserved debit credit).2.2⟩
  have paid : leg (receiver Q m r (read m) claims e) (wide (read m).tx)
      (read m).slot.toNat l' (Pool5Shield.creditLeg m (Seen.proof : Seen Unit)) =
      some (put (wide (read m).notes) (.vk (v.after (Pool5Shield.creditLeg m
        (Seen.proof : Seen Unit)))) l') := second
  simp only [legAll, actual, paid] <;> rfl

/-- The isolated step accepted by the private receiver has two actions
and no crossings. The checked leaf supplies its own closing. Both claims
are left, and the two discharges above account for both of them. -/
theorem settles_pair {sponge : SpongeRel} {mem : Heap} {s : SRec} {cfg : Config} {state : L2State}
    (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true)
    (hs : IsComp hashPair Q sponge) (cov : Covers Q f.queries)
    (step : BookSem solanaSquaredStepBook mem sponge s)
    (id : s.region = 0#64) (status : s.status = 0#64) (inst : dgAt s.carry 4 = f.inst)
    (statement : (List.range 13).map (spineWord mem (mem s.ret).2) = stepWords 2 claims)
    (bc : BookCfg hashPair Q cfg) (g : Good state) (w : StateIn hashPair Q state)
    (ri : RootIn hashPair Q state) (pre : rootOf hashPair state = dgAt s.carry 0) :
    Book.Broken hashPair Q ∨ ∃ (acts : List (Action (Seen Unit))) (post : L2State),
      applyAll cfg (receiver Q m r f claims e) state acts = some post ∧
      Good post ∧ StateIn hashPair Q post ∧ RootIn hashPair Q post ∧
      rootOf hashPair post = recAt mem (mem s.ret).1 ∧
      acts.length < 2 ^ 64 ∧ acts.length = 2 ∧ w64 acts.length = 2 ∧ acts.flatMap exitsOf = [] := by
  letI : Nonempty (Seen Unit) := ⟨.signer (wide f.payer)⟩
  have batch := Closing.checkedBatch_of_step_semantics hs step id status
  rw [inst, statement, (funded run header ok).debit.pair] at batch
  have held := held_pair run header ok cov
  unfold Funding.queries at cov
  exact Closing.closing_settles (By := fun _ => False) (n := 2) (ds := []) (es := [])
    bc receiver_sigs (fun _ h => h.elim) cov.split.1.chain held trivial trivial
    (Closing.run_closed batch) g w ri pre (fun _ h => absurd h (Nat.not_lt_zero _))

/-- The only collision domain needed for the step, state and comparisons.
In particular, this is never the all-input relation of the real sponge. -/
noncomputable def askedFor (T : Trace) (state : L2State) (f : Funding) : Asked :=
  fun a b => (a,b) ∈ blocks T ++ (stateInputs hashPair state ++ f.queries)

/-- Instantiate the step sponge from the checked hiding trace and construct
coverage and configuration for this proof and the authenticated pre-state. -/
theorem settles_trace (G : Geom) (sh : Shape) (W : Nat → Nat) (s : SRec)
    (state : L2State) (deposits : List Deposit)
    (hg : G.hash = zkHash 12 sh.spongeLg G.hash.sel) (rows : SpongeSat G sh W)
    (run : BookSem Pool5Shield.book m (realSponge 12 0x1f) r)
    (header : entry r f = true) (ok : checkPair m f claims e = true)
    (good : Good state) (reg : RegisteredMints hashPair state)
    (pre : rootOf hashPair state = dgAt s.carry 0)
    (id : s.region = 0#64) (status : s.status = 0#64) (inst : dgAt s.carry 4 = f.inst) :
    let T := readTrace G solanaSquaredStepBook sh W
    let mem := heapOf T.arena
    let D := askedFor T state f
    BookSem solanaSquaredStepBook mem T.spongeRel s →
    (List.range 13).map (spineWord mem (mem s.ret).2) = stepWords 2 claims →
    Book.Broken hashPair D ∨ ∃ (acts : List (Action (Seen Unit))) (post : L2State),
      applyAll (bookCfg hashPair D deposits) (receiver D m r f claims e) state acts = some post ∧
      Good post ∧ StateIn hashPair D post ∧ RootIn hashPair D post ∧
      rootOf hashPair post = recAt mem (mem s.ret).1 ∧
      acts.length < 2 ^ 64 ∧ acts.length = 2 ∧ w64 acts.length = 2 ∧ acts.flatMap exitsOf = [] := by
  intro T mem D step statement
  by_cases bad : Book.Broken hashPair D
  · exact .inl bad
  have cov : Covers D (blocks T ++ (stateInputs hashPair state ++ f.queries)) := fun _ _ h => h
  obtain ⟨trace, rest⟩ := cov.split
  obtain ⟨w, ri⟩ := rest.split.1.state reg
  have hs : IsComp hashPair D T.spongeRel := by
    intro a b y hy
    obtain ⟨out, asked⟩ := read_isComp G sh W hg rows a b y hy
    exact ⟨by rw [hashPair_eq]; exact out, trace _ _ asked⟩
  exact settles_pair run header ok hs rest.split.2 step id status inst statement
    (bookCfg_ok bad deposits) good w ri pre

#assert_std_axioms hashPair_eq settles_trace
#assert_std_axioms receiver_credit receiver_sigs held_pair execute_pair settles_pair
#assert_std_axioms p12_eq hashPair_real funded Funded.conserved reject_other_notes reject_other_opening closing_pair step_pair

end PanZk.Zkvm.SolanaSquared.Pool5ShieldPayer

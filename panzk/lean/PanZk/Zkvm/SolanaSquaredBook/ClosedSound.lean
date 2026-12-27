-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinks
import PanZk.Zkvm.SolanaSquaredBook.ClosedKeys
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramLane
import PanZk.Zkvm.SolanaSquaredBook.ClosedPaid
import PanZk.Zkvm.SolanaSquaredBook.ClosedSent
import PanZk.Zkvm.SolanaSquaredBook.ClosedStep
import PanZk.Zkvm.SolanaSquaredBook.Signature

/-!
# What a proof of the closed step book settles

* `closedStepBook_semantics`, `closedStepBook_sound`: an accepted run is a step of the step book, every claim of which was checked (`Shown`): an order
  that runs, a leg or a change of key that the account's key says, a leg that the program its key is takes, or a key that its floor lists. Its public outputs
  are the step's with zero for the claims.
* `shown_blocks`: a claim that was checked is of one of those forms, by its blocks, and what it says holds.
* `closed_settles`: who compares the outputs with a deposit list and an exit list, and holds nothing else, has a batch of the kernel under any verifiers
  that take such orders and what keys say (`TakesOrders`, `TakesKeys`). There is no bundle, and no account of claims that L1 established
  (`l1_claims_chain_settles` needs either).
* `closed_batch_is_orders`: under `closedBackend`, which takes those and nothing else, every transaction of that batch that wrote a Solana account is an
  order that ran at that point of the ledger (`RanAt`), a transfer of lamports or of tokens, and the entry of the queue taken in last carried its message.
* `Members.signed`: of a key of several, as many keys as it asks have signed, each at a place of its own in the key's list.
* `several_is_not_one`: a one-time signature under a key of several shows a block with the digest of one of the key's own two blocks. That is not `Broken`:
  it is one more thing that nobody is taken to find, as a block with the zero digest is.

All hold unless the blocks `Q` that were compressed are `Broken`. `P` is the permutation the sponge's aligned rows are of.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} {E : Type} {cfg : Config} {be : Backend E}

/-- `Keccak-p[1600, rounds]` on 25 words. -/
def keccakPerm (rounds : Nat) : Permutation := fun a =>
  (List.range 25).map (keccakPRounds rounds rounds fun j => if j < 25 then a.getD j 0#64 else 0#64)

/-- **The sponge that a trace is checked against has a permutation**: an instance of 50 words is one of `Keccak-p[1600, rounds]`, and of no other kind
(the relation is that of `SemVmLinkChecks.trace_sound_real`). So the hypothesis `IsPerm P sponge` of the theorems here holds of the machine that runs. -/
theorem isPerm_real (rounds : Nat) (dom : UInt8) :
    IsPerm (keccakPerm rounds) fun io => SemVmLinks.SpongeReal rounds dom io ∨ SemVmLinks.PermReal rounds io := by
  intro a b ha hb h
  have p : SemVmLinks.PermReal rounds (a ++ b) := h.resolve_left fun s => by
    have := s.1
    rw [List.length_append, ha, hb] at this
    omega
  apply List.ext_getElem (by simp [keccakPerm, hb])
  intro i hi _
  have hi' : i < 25 := by omega
  have e := p.2 i hi'
  have l : (a ++ b).getD (25 + i) 0#64 = b[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show 25 + i - a.length = i by omega, List.getElem?_eq_getElem hi]
    rfl
  have f : (fun j => if j < 25 then (a ++ b).getD j 0#64 else 0#64) = fun j => if j < 25 then a.getD j 0#64 else 0#64 := by
    funext j
    split
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    · rfl
  rw [l, f] at e
  simpa [keccakPerm] using e

theorem closedStepBook_anchors_ok : checkBookAnchors closedStepBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

/-- The tape of a program's key is short. -/
theorem programs_small : ∀ pr ∈ programs, pr.keyWords < 2 ^ 32 := by decide

set_option maxRecDepth 20000 in
/-- Every region of the book meets its contract. -/
theorem closedStepBook_regions (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    ∀ src ∈ closedStepBook.srcs, RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) src := by
  intro src m
  rcases List.mem_cons.1 m with rfl | m
  · exact close_region hp
  rcases List.mem_append.1 m with m | m
  · rcases List.mem_append.1 m with m | m
    · exact step_regions hs src m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m | m | m | m | m | m <;> rw [m]
    · exact open_region hs
    · exact end_region
    · exact sent_region hs hp
    · exact paid_region hs hp
    · exact consent_region hs
    · exact floor_region hs
    · exact legClaim_region hs
    · exact agreed_region hs
    · exact member_region hs
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    have at_ : programs[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.1 hx
    exact prog_region hs at_ (programs_small x.1 (List.mem_of_getElem? at_))

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a step whose claims were checked. -/
theorem closedStepBook_semantics (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem closedStepBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Closes H Q P mem (dgAt rec.carry 0) (dgAt rec.carry 4) rec.ret :=
  (prove_sembook_sound closedStepBook 0 closedStepBook_anchors_ok sponge (closedContracts H Q P) (closedStepBook_regions hs hp) mem rec sem entry ok).2

/-- What a proof of the closed book says of its public words: roots, instance and outputs. -/
def ClosedStep (H : Comp) (Q : Asked) (P : Permutation) (pre inst post : Dg) (outs : List Word) : Prop :=
  ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ (∃ here, RunsHere P inst here ∧ Rest H Q P inst here Dg.zero (chain H x.claims)) ∧
    outs = ({ zeroAc.after H x with claims := Dg.zero } : Ac).words

/-- **What an accepted proof of the closed step book says**, under the hypotheses of `solanaSquaredStepBook_sound`. -/
theorem closedStepBook_sound (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ closedStepBook.srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧ (SemReg.compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (SemReg.compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (SemReg.compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit stepAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord stepAbi obl).map we = (SemReg.compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts stepAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    ClosedStep H Q P (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs stepAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts stepAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract closedStepBook stepAbi 0 obl closedStepBook_anchors_ok sponge
    (closedContracts H Q P) (closedStepBook_regions hs hp) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨x, st, hin, rest, hw⟩ := hC.2
  refine ⟨x, ?_, hin, rest, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact st
  · rw [← hw]
    simp only [stateEntryOuts, stepAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-! ## The kernel -/

/-- The verifiers take an order that runs, of a message for the instance `inst`, as the evidence of what it did. -/
def TakesOrders (H : Comp) (Q : Asked) (P : Permutation) (be : Backend E) (inst : Dg) : Prop :=
  ∀ o : Order, o.Runs H → RunsHere P inst o.here → o.Hashed H Q P → ∃ p, be.ordered (stOf (o.tx H P) o.slot feeW (o.items H P)) p = true

/-- The verifiers take what a key says (`Says`): of a leg, for the slot that it names and for every one before it (`GoodIn`); of a change of key, for the instance; they take a leg that the
program its key is takes (`Ran`), which is of its own slot; and they take a key that a floor lists. -/
structure TakesKeys (H : Comp) (Q : Asked) (be : Backend E) (inst : Dg) : Prop where
  leg : ∀ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot u : Word), slot.toNat ≤ u.toNat →
    Says H Q vk nonce.toNat (chain H (legOf tx key com d0 a d1 before vk inst nonce u)) →
      ∃ p, be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true
  ran : ∀ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word),
    Ran H Q before com d0 a d1 vk (chain H (legOf tx key com d0 a d1 before vk inst nonce slot)) →
      ∃ p, be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true
  consent : ∀ (vk key next : Dg) (n : Word), ChainIn H Q Dg.zero (handoverOf key next n) →
    Says H Q vk n.toNat (chain H (sealOf (chain H (consentOf vk (chain H (handoverOf key next n)))) inst)) →
      ∃ p, be.handover (wide vk) (wide (chain H (handoverOf key next n))) (wide key) n.toNat (wide next) p = true
  floor : ∀ (root vk : Dg) (i : Nat) (sibs : List Dg), sibs.length = listDepth → Path H Q sibs i vk root →
    ∃ p, be.floor (wide (chain H (listOf root))) (wide vk) p = true

/-- Such verifiers take the one-time signatures that the step's own region reads. -/
theorem TakesKeys.sigs {inst : Dg} (keys : TakesKeys H Q be inst) : TakesSigs H Q be inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path _ still h := keys.leg tx key com d0 a d1 before vk nonce slot u still (.one ps path h)
  change vk key next n ps path _ hu h := keys.consent vk key next n hu (.one ps path h)

theorem wallet_good {n : Word} (h : n.toNat < lim) : goodSol (wallet n) = true := by
  simp only [wallet, goodSol, Bool.and_eq_true, decide_eq_true_eq, nar_wide]
  exact ⟨h, trivial⟩

theorem tokens_good {lam a n : Word} {x : Dg} (h : lam.toNat < lim) (ha : a ≠ 0#64) (hn : n.toNat < lim) : goodSol (tokens lam a n x) = true := by
  simp only [tokens, goodSol, Bool.and_eq_true, decide_eq_true_eq, nar_wide]
  exact ⟨⟨⟨h, ha⟩, hn⟩, trivial⟩

theorem Sent.Runs.after {s : Sent} (r : s.Runs) : (s.l - feeW - s.n).toNat = s.l.toNat - feeW.toNat - s.n.toNat ∧ (s.m + s.n).toNat = s.m.toNat + s.n.toNat := by
  have h := r.covers; have h₁ := lt_lim r.payer; have h₂ : s.m.toNat + s.n.toNat < 4611686018427387904 := r.fits
  have f : feeW.toNat = 5000 := rfl
  rw [f] at h ⊢
  constructor
  · rw [BitVec.toNat_sub, BitVec.toNat_sub, f]; omega
  · rw [BitVec.toNat_add]; omega

theorem Paid.Runs.after {t : Paid} (r : t.Runs H) : (t.l - feeW).toNat = t.l.toNat - feeW.toNat ∧ (t.a - t.n).toNat = t.a.toNat - t.n.toNat ∧
    (t.b + t.n).toNat = t.b.toNat + t.n.toNat := by
  have h := r.fee; have h₁ := lt_lim r.payer; have h₂ : t.b.toNat + t.n.toNat < 4611686018427387904 := r.fits
  have h₃ := r.covers; have h₄ := lt_lim r.held
  have f : feeW.toNat = 5000 := rfl
  rw [f] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_sub, f]; omega
  · rw [BitVec.toNat_sub]; omega
  · rw [BitVec.toNat_add]; omega

/-- What an order that runs writes: accounts the book keeps, each once, and first of all that nobody signed it here. -/
theorem Order.Runs.shape {o : Order} (r : o.Runs H) :
    (((o.items H P).filterMap EvItem.write?).map (·.1)).Nodup ∧ (o.items H P).all EvItem.good = true ∧ ∀ p : E, orderedAs (o.items H P) (Evidence.ordered p) = true := by
  cases o with
  | lamports s =>
    have r : s.Runs := r
    have a := r.after
    have g₁ : goodSol (wallet (s.l - feeW - s.n)) = true := wallet_good (by rw [a.1]; exact Nat.lt_of_le_of_lt (by omega) r.payer)
    have g₂ : goodSol (wallet (s.m + s.n)) = true := wallet_good (by rw [a.2]; exact r.fits)
    refine ⟨?_, ?_, fun _ => rfl⟩
    · show [s.src, s.dst].Nodup
      simp [r.two]
    · simp only [Order.items, Sent.items, List.all_cons, List.all_nil, EvItem.good, Bool.and_true, Bool.and_eq_true, Option.map_some, Option.getD_some]
      refine ⟨trivial, ⟨g₁, wallet_good r.payer⟩, g₂, ?_⟩
      cases s.there
      · rfl
      · exact wallet_good r.held
  | tokens t =>
    have r : t.Runs H := r
    have a := r.after
    have g₁ : goodSol (wallet (t.l - feeW)) = true := wallet_good (by rw [a.1]; exact Nat.lt_of_le_of_lt (by omega) r.payer)
    have g₂ := tokens_good (x := t.own.digest P) r.lamports.1 r.asset (n := t.a - t.n) (by rw [a.2.1]; exact Nat.lt_of_le_of_lt (by omega) r.held)
    have g₃ := tokens_good (x := t.other.digest P) r.lamports.2 r.asset (n := t.b + t.n) (by rw [a.2.2]; exact r.fits)
    refine ⟨?_, ?_, fun _ => rfl⟩
    · show [t.payer, t.src, t.dst].Nodup
      simp [r.apart.1, r.apart.2.1, r.apart.2.2]
    · simp only [Order.items, Paid.items, List.all_cons, List.all_nil, EvItem.good, Bool.and_true, Bool.and_eq_true, Option.map_some, Option.getD_some]
      exact ⟨trivial, ⟨g₁, wallet_good r.payer⟩, ⟨g₂, tokens_good r.lamports.1 r.asset r.held⟩, g₃, tokens_good r.lamports.2 r.asset r.others⟩

/-- **A claim that was checked holds**, for verifiers that take orders. -/
theorem Shown.held {inst y : Dg} {here : Word × Word × Word} (takes : TakesOrders H Q P be inst) (keys : TakesKeys H Q be inst)
    (named : RunsHere P inst here) (h : Shown H Q P inst here y) : Held H Q be inst y := by
  cases h with
  | order o runs e hashed =>
    subst e
    obtain ⟨p, ok⟩ := takes o runs named hashed
    have shape := runs.shape (P := P) (E := E)
    refine Discharge.held (inst := inst) (d := .evidence (o.tx H P) o.slot feeW (o.items H P) (.ordered p)) ?_
      ⟨hashed.claim, fun _ _ _ _ _ e => (nomatch e), fun _ _ _ _ _ e => by cases e; exact hashed.items⟩
    simp only [Discharge.ok, evidenceOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨shape.1, shape.2.1⟩, shape.2.2 p⟩, ok⟩
  | leg tx key com d0 a d1 before vk nonce slot _ hashed says =>
    obtain ⟨p, ok⟩ := keys.leg tx key com d0 a d1 before vk nonce slot slot (Nat.le_refl _) says
    exact ⟨_, .leg tx key com d0 a d1 before vk nonce slot p ok, hashed, rfl⟩
  | ran tx key com d0 a d1 before vk nonce slot hashed took =>
    obtain ⟨p, ok⟩ := keys.ran tx key com d0 a d1 before vk nonce slot took
    exact ⟨_, .leg tx key com d0 a d1 before vk nonce slot p ok, hashed, rfl⟩
  | consent vk key next n _ hu hashed sealed says =>
    obtain ⟨p, ok⟩ := keys.consent vk key next n hu says
    exact ⟨_, .consent vk key next n p hu ok, hashed, rfl⟩
  | floor root vk i sibs len listed list hashed =>
    obtain ⟨p, ok⟩ := keys.floor root vk i sibs len listed
    exact ⟨_, .floor _ vk p ok, hashed, rfl⟩

/-- **What was checked of a claim, by its blocks**: it is the evidence of an order that runs, or a leg that the key says or that the program the key is takes, or
a change of key that the key says, or a key that the floor lists. -/
theorem shown_blocks (nb : ¬ Broken H Q) {inst : Dg} {here : Word × Word × Word} {l : List Dg} (hl : ChainIn H Q Dg.zero l)
    (h : Shown H Q P inst here (chain H l)) :
    (∃ o : Order, o.Runs H ∧ o.here = here ∧ l = evBlocks H (o.tx H P) o.slot feeW (o.items H P)) ∨
    (∃ tx key com d0 a d1 before vk nonce slot, l = legOf tx key com d0 a d1 before vk inst nonce slot ∧
      (Says H Q vk nonce.toNat (chain H l) ∨ Ran H Q before com d0 a d1 vk (chain H l))) ∨
    (∃ vk key next n, l = consentOf vk (chain H (handoverOf key next n)) ∧ Says H Q vk n.toNat (chain H (sealOf (chain H l) inst))) ∨
    (∃ root vk i sibs, l = floorOf (chain H (listOf root)) vk ∧ sibs.length = listDepth ∧ Path H Q sibs i vk root) := by
  generalize e : chain H l = y at h
  cases h with
  | order o runs names hashed => exact .inl ⟨o, runs, names, chain_eq nb hl hashed.claim e⟩
  | leg tx key com d0 a d1 before vk nonce slot _ hashed says =>
    have el := chain_eq nb hl hashed e
    exact .inr (.inl ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, el, .inl (el ▸ says)⟩)
  | ran tx key com d0 a d1 before vk nonce slot hashed took =>
    have el := chain_eq nb hl hashed e
    exact .inr (.inl ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, el, .inr (el ▸ took)⟩)
  | consent vk key next n _ hu hashed sealed says =>
    have el := chain_eq nb hl hashed e
    exact .inr (.inr (.inl ⟨vk, key, next, n, el, says⟩))
  | floor root vk i sibs len listed list hashed =>
    exact .inr (.inr (.inr ⟨root, vk, i, sibs, chain_eq nb hl hashed e, len, listed⟩))

/-- **What a key of several says, as many of its keys signed**: `c` keys that are in its list, in their order there, each of which signed for the nonce `i`. -/
theorem Members.signed {i : Nat} {m : Dg} : ∀ {ks : List Dg} {c : Nat}, Members H Q i m ks c →
    ∃ l : List Dg, l.Sublist ks ∧ l.length = c ∧ ∀ k ∈ l, ∃ s path, SigOk H Q k i m s path
  | _, _, .none => ⟨[], .slnil, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, _, .signs k ks c s path ok rest => by
    obtain ⟨l, sub, len, all⟩ := Members.signed rest
    exact ⟨k :: l, sub.cons_cons k, by rw [List.length_cons, len], List.forall_mem_cons.2 ⟨⟨s, path, ok⟩, all⟩⟩
  | _, _, .skips k ks c rest => by
    obtain ⟨l, sub, len, all⟩ := Members.signed rest
    exact ⟨l, sub.cons k, len, all⟩

theorem Members.le {i : Nat} {m : Dg} {ks : List Dg} {c : Nat} (h : Members H Q i m ks c) : c ≤ ks.length := by
  obtain ⟨l, sub, len, _⟩ := h.signed
  rw [← len]; exact sub.length_le

/-! ### A key of several is no key of one

A key of one is told by nothing but that a path of `keyDepth` levels leads from it to the digest of a chain from the number of a generation; a member of a key that was a subtree of
it could sign for all. `quorumKey` is made so that the only such path goes down its tail to the chain of its members, which starts at its own block. -/

/-- Two chains with one digest, from `x` and from `y`: the same blocks from one start, or a block that was asked has the digest of a start. -/
theorem comb_inj (nb : ¬ Broken H Q) {x y : Dg} : ∀ (n : Nat) {l m : List Dg}, l.length ≤ n → ChainIn H Q x l → ChainIn H Q y m →
    chainFrom H x l = chainFrom H y m → (x = y ∧ l = m) ∨ ∃ a b, Q a b ∧ (H a b = x ∨ H a b = y) := by
  intro n
  induction n with
  | zero =>
    intro l m hn hl hm e
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    rcases List.eq_nil_or_concat m with rfl | ⟨m', b, rfl⟩
    · exact .inl ⟨e, rfl⟩
    · rw [List.concat_eq_append] at hm e
      simp only [chainFrom_append] at e
      exact .inr ⟨_, _, (ChainIn.append.1 hm).2.1, .inl e.symm⟩
  | succ n ih =>
    intro l m hn hl hm e
    rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩ <;> rcases List.eq_nil_or_concat m with rfl | ⟨m', b, rfl⟩
    · exact .inl ⟨e, rfl⟩
    · rw [List.concat_eq_append] at hm e
      simp only [chainFrom_append] at e
      exact .inr ⟨_, _, (ChainIn.append.1 hm).2.1, .inl e.symm⟩
    · rw [List.concat_eq_append] at hl e
      simp only [chainFrom_append] at e
      exact .inr ⟨_, _, (ChainIn.append.1 hl).2.1, .inr e⟩
    · simp only [List.concat_eq_append] at hl hm hn e ⊢
      simp only [chainFrom_append] at e
      obtain ⟨hl₁, hl₂⟩ := ChainIn.append.1 hl
      obtain ⟨hm₁, hm₂⟩ := ChainIn.append.1 hm
      obtain ⟨e₁, rfl⟩ := block_inj nb hl₂.1 hm₂.1 e
      rcases ih (by simp only [List.length_append, List.length_singleton] at hn; omega) hl₁ hm₁ e₁ with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr h

/-- A path of as many levels as a tail of the block `T` has, to the tail's end: it starts where the tail does, or at the block `T`, or a block that was asked
has the digest `T`. -/
theorem path_in_tail (nb : ¬ Broken H Q) {T : Dg} : ∀ (path : List Dg) {i : Nat} {v x : Dg}, ChainIn H Q x (List.replicate path.length T) →
    Path H Q path i v (chainFrom H x (List.replicate path.length T)) → v = x ∨ v = T ∨ ∃ a b, Q a b ∧ H a b = T
  | [], _, _, _, _, h => .inl h.2
  | s :: l, i, v, x, hc, h => by
    rw [List.length_cons, List.replicate_succ] at hc h
    obtain ⟨qx, hc⟩ := hc
    have e : chainFrom H x (T :: List.replicate l.length T) = chainFrom H (H x T) (List.replicate l.length T) := rfl
    rw [e] at h
    simp only [Path] at h
    split at h
    · obtain ⟨q, p⟩ := h
      rcases path_in_tail nb l hc p with e | e | e
      · exact .inr (.inl (block_inj nb q qx e).2)
      · exact .inr (.inr ⟨_, _, q, e⟩)
      · exact .inr (.inr e)
    · obtain ⟨q, p⟩ := h
      rcases path_in_tail nb l hc p with e | e | e
      · exact .inl (block_inj nb q qx e).1
      · exact .inr (.inr ⟨_, _, q, e⟩)
      · exact .inr (.inr e)

/-- **A key of several is no key of one.** A one-time signature under it shows a block that was asked whose digest is one of three blocks that nothing is the digest of but by
chance: the block its chain starts at, the block of its tail, or the number of a generation. So nobody signs for the members of a key, a member neither, without finding a block with
one of those three digests, which a holder of the key has no more reason to know than anybody. -/
theorem several_is_not_one (nb : ¬ Broken H Q) {t : Word} {ks : List Dg} (hq : QuorumIn H Q t ks) {i : Nat} {m : Dg} {s : Sig} {path : List Dg}
    (h : SigOk H Q (quorumKey H t ks) i m s path) : ∃ a b, Q a b ∧ (H a b = tailBlock ∨ H a b = quorumHead t ∨ H a b = genOf i) := by
  obtain ⟨len, plen, _, _, _, hin, up⟩ := h
  have hE : (ends H s.shown (salted H m s.salt)).length = sigChains := by rw [ends_length, len]
  generalize ends H s.shown (salted H m s.salt) = E at hin up hE
  obtain ⟨hk, ht⟩ := ChainIn.append.1 hq
  rw [quorumKey, chainFrom_append, ← plen] at up
  rw [← plen] at ht
  rcases path_in_tail nb path ht up with e | e | ⟨a, b, q, e⟩
  · rcases comb_inj nb E.length (Nat.le_refl _) hin hk e with ⟨z, _⟩ | ⟨a, b, q, e | e⟩
    · have z' : (0#64 : Word) = 13#64 := congrArg Dg.a z
      exact absurd z' (by decide)
    · exact ⟨a, b, q, .inr (.inr e)⟩
    · exact ⟨a, b, q, .inr (.inl e)⟩
  · rcases List.eq_nil_or_concat E with rfl | ⟨E', x, rfl⟩
    · exact absurd hE (by decide)
    · rw [List.concat_eq_append] at hin e
      simp only [chainFrom_append] at e
      exact ⟨_, _, (ChainIn.append.1 hin).2.1, .inl e⟩
  · exact ⟨a, b, q, .inl e⟩

/-- **A closed proof is a batch.** Its receiver compares the outputs with `n` actions, no claims, the deposits `ds` it made and the exits `es` it is asked
to pay, and looks at nothing else. Some `n` actions of the kernel then take the state under `pre` to one under `post`, or the blocks are broken. -/
theorem closed_settles [Nonempty E] (bc : BookCfg H Q cfg) {pre inst post : Dg} (keys : TakesKeys H Q be inst) (takes : TakesOrders H Q P be inst) {n : Word}
    {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : ClosedStep H Q P pre inst post (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action E)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨x, step, hin, ⟨here, names, cl, all, hc, ec⟩, outs⟩ := h
  have claims : x.claims = cl := chain_eq nb hin.claims hc ec.symm
  -- The outputs name the step's deposits, exits and count.
  have o := outs.symm
  simp only [Ac.words, List.cons.injEq] at o
  obtain ⟨o₀, o⟩ := o
  obtain ⟨_, o⟩ := List.append_inj o rfl
  obtain ⟨o₂, o₃⟩ := List.append_inj o rfl
  have d0 := inBlocks_inj (chain_eq nb hin.deposits hd (dg_of_words o₂))
  have e0 := outBlocks_inj (chain_eq nb hin.exits he (dg_of_words o₃))
  have n0 : w64 x.acts = n := by rw [← o₀]; simp [Ac.after, zeroAc]
  have held : ∀ y ∈ x.claims, Held H Q be inst y := fun y m => (all y (claims ▸ m)).held takes keys names
  refine (step_refines bc keys.sigs step held g w ri e (by rw [d0]; exact nd)).imp id ?_
  rintro ⟨acts, s', run, g', w', r', e', len, ex⟩
  exact ⟨acts, s', run, g', w', r', e', by rw [len]; exact n0, by rw [ex, e0]⟩

/-- What shows a transaction to `closedBackend`: an order. A leg, a change of key and a floor are shown by nothing but that it is so. -/
abbrev Seal := Option Order

open Classical in
/-- **The verifiers a closed proof stands for**: an order that ran, of a message for this instance that the queue carried; a leg that the account's key says, by
its one-time signature or by those of as many of its keys as it asks, or that the program the key is takes; a change of key that the present key says, for this
instance; and a floor that lists the key. No other evidence is good. -/
noncomputable def closedBackend (H : Comp) (Q : Asked) (P : Permutation) (inst : Dg) : Backend Seal where
  builtin _ _ := false
  bytecode _ _ := false
  ordered st p := p.elim false fun o => decide (o.Runs H ∧ RunsHere P inst o.here ∧ o.Hashed H Q P ∧ st = stOf (o.tx H P) o.slot feeW (o.items H P))
  leg vk st _ := decide (∃ (tx key com : Dg) (d0 a d1 : Word) (before v : Dg) (nonce slot : Word), vk = wide v ∧
    st = legSt tx key com d0 a d1 before nonce slot ∧
      ((∃ u : Word, slot.toNat ≤ u.toNat ∧ Says H Q v nonce.toNat (chain H (legOf tx key com d0 a d1 before v inst nonce u))) ∨
        Ran H Q before com d0 a d1 v (chain H (legOf tx key com d0 a d1 before v inst nonce slot))))
  handover vk u key n next _ := decide (∃ (v k x : Dg) (m : Word), vk = wide v ∧ key = wide k ∧ next = wide x ∧ n = m.toNat ∧
    ChainIn H Q Dg.zero (handoverOf k x m) ∧ u = wide (chain H (handoverOf k x m)) ∧
    Says H Q v m.toNat (chain H (sealOf (chain H (consentOf v (chain H (handoverOf k x m)))) inst)))
  floor f vk _ := decide (∃ (root v : Dg) (i : Nat) (sibs : List Dg), f = wide (chain H (listOf root)) ∧ vk = wide v ∧ sibs.length = listDepth ∧
    Path H Q sibs i v root)

theorem closedBackend_orders (inst : Dg) : TakesOrders H Q P (closedBackend H Q P inst) inst :=
  fun o r c h => ⟨some o, by classical exact decide_eq_true ⟨r, c, h, rfl⟩⟩

theorem closedBackend_keys (inst : Dg) : TakesKeys H Q (closedBackend H Q P inst) inst where
  leg tx key com d0 a d1 before vk nonce slot u still says :=
    ⟨none, by classical exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, .inl ⟨u, still, says⟩⟩⟩
  ran tx key com d0 a d1 before vk nonce slot took :=
    ⟨none, by classical exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, .inr took⟩⟩
  consent vk key next n hu says := ⟨none, by classical exact decide_eq_true ⟨vk, key, next, n, rfl, rfl, rfl, rfl, hu, rfl, says⟩⟩
  floor root vk i sibs len listed := ⟨none, by classical exact decide_eq_true ⟨root, vk, i, sibs, rfl, rfl, len, listed⟩⟩

/-- What the ledger `l` held before a transfer of lamports and what the transaction wrote. -/
def Sent.Did (s : Sent) (l : Ledger) (writes : List (Key × Account)) : Prop :=
  get (wide s.src) l = some (.svm s.l.toNat none (wide emptyData)) ∧
    get (wide s.dst) l = (if s.there then some (.svm s.m.toNat none (wide emptyData)) else none) ∧
    writes = [(wide s.src, .svm (s.l.toNat - 5000 - s.n.toNat) none (wide emptyData)), (wide s.dst, .svm (s.m.toNat + s.n.toNat) none (wide emptyData))]

/-- The same of a transfer of tokens: `n` of the mint's asset went from the one account to the other, whose data the ledger's digests are of and stay of; the payer
paid the fee and owns the account they came from. -/
def Paid.Did (H : Comp) (P : Permutation) (t : Paid) (l : Ledger) (writes : List (Key × Account)) : Prop :=
  get (wide t.payer) l = some (.svm t.l.toNat none (wide emptyData)) ∧
    get (wide t.src) l = some (.svm t.ls.toNat (some (t.asset H, t.a.toNat)) (wide (t.own.digest P))) ∧
    get (wide t.dst) l = some (.svm t.ld.toNat (some (t.asset H, t.b.toNat)) (wide (t.other.digest P))) ∧
    writes = [(wide t.payer, .svm (t.l.toNat - 5000) none (wide emptyData)),
      (wide t.src, .svm t.ls.toNat (some (t.asset H, t.a.toNat - t.n.toNat)) (wide (t.own.digest P))),
      (wide t.dst, .svm t.ld.toNat (some (t.asset H, t.b.toNat + t.n.toNat)) (wide (t.other.digest P)))]

def Order.Did (H : Comp) (P : Permutation) : Order → Ledger → List (Key × Account) → Prop
  | .lamports s => s.Did
  | .tokens t => t.Did H P

/-- What a transaction `e` that wrote Solana accounts at the state `m` did: it is the order `o`, which ran there, and the entry of the queue taken in last carried
the message whose digest is the order's. -/
structure RanAt (H : Comp) (P : Permutation) (cfg : Config) (inst : Dg) (m : L2State) (e : Exec Seal) (o : Order) : Prop where
  runs : o.Runs H
  /-- Its message was written for this instance. -/
  names : RunsHere P inst o.here
  tx : e.tx = wide (o.tx H P)
  fee : e.fee = 5000
  slot : m.slot = o.slot.toNat
  did : o.Did H P m.accounts e.writes
  moves : e.legs = [] ∧ e.exits = []
  ordered : ∃ d, 0 < m.inbox ∧ cfg.deposits[m.inbox - 1]? = some d ∧ d.call = some (wide (o.salt P))

theorem Order.Runs.did {o : Order} (r : o.Runs H) {m : L2State} {e : Exec Seal} (st : statementOf m e = stOf (o.tx H P) o.slot feeW (o.items H P)) :
    o.Did H P m.accounts e.writes ∧ e.writes.length ≠ 0 := by
  have after := congrArg SvmStatement.after st
  have before := congrArg SvmStatement.before st
  have f : feeW.toNat = 5000 := rfl
  cases o with
  | lamports s =>
    have a := Sent.Runs.after r; rw [f] at a
    have after : e.writes = [(wide s.src, wallet (s.l - feeW - s.n)), (wide s.dst, wallet (s.m + s.n))] := after
    simp only [statementOf, after, List.map_cons, List.map_nil, stOf, Order.items, Sent.items, List.filterMap_cons, List.filterMap_nil, EvItem.write?, List.cons.injEq,
      Prod.mk.injEq, true_and, and_true] at before
    refine ⟨⟨before.1, ?_, ?_⟩, by rw [after]; simp⟩
    · rw [before.2]; rfl
    · rw [after, wallet, wallet, a.1, a.2]
  | tokens t =>
    have a := Paid.Runs.after r; rw [f] at a
    have after : e.writes = [(wide t.payer, wallet (t.l - feeW)), (wide t.src, Book.tokens t.ls (t.asset H) (t.a - t.n) (t.own.digest P)),
      (wide t.dst, Book.tokens t.ld (t.asset H) (t.b + t.n) (t.other.digest P))] := after
    simp only [statementOf, after, List.map_cons, List.map_nil, stOf, Order.items, Paid.items, List.filterMap_cons, List.filterMap_nil, EvItem.write?, List.cons.injEq,
      Prod.mk.injEq, true_and, and_true] at before
    refine ⟨⟨before.1, before.2.1, before.2.2, ?_⟩, by rw [after]; simp⟩
    rw [after, wallet, Book.tokens, Book.tokens, a.1, a.2.1, a.2.2]

theorem exec_is_order (bc : BookCfg H Q cfg) {inst : Dg} {m m' : L2State} {e : Exec Seal} (h : exec cfg (closedBackend H Q P inst) m e = some m')
    (some_ : e.writes ≠ []) : ∃ o, RanAt H P cfg inst m e o := by
  classical
  have clear := (exec_clears h).2
  have acc := (clear_some clear).2.1.resolve_left some_
  cases ev : e.evidence with
  | builtin p => rw [ev] at acc; cases acc
  | bytecode p => rw [ev] at acc; cases acc
  | ordered p =>
    rw [ev] at acc
    cases p with
    | none => cases acc
    | some o =>
      obtain ⟨runs, names, hashed, st⟩ := of_decide_eq_true (show decide (o.Runs H ∧ RunsHere P inst o.here ∧ o.Hashed H Q P ∧
        statementOf m e = stOf (o.tx H P) o.slot feeW (o.items H P)) = true from acc)
      have tx : e.tx = wide (o.tx H P) := congrArg SvmStatement.tx st
      obtain ⟨d, x, pos, there, call, salt⟩ := ordered_in_turn clear some_ ev
      have own := bc.salt (o.salt P) Dg.zero o.keys hashed.salt hashed.names
      rw [tx] at salt
      have same : x = wide (o.salt P) := Option.some.inj (salt.symm.trans own)
      refine ⟨o, runs, names, tx, congrArg SvmStatement.fee st, congrArg SvmStatement.slot st, (runs.did st).1, ⟨?_, ?_⟩, d, pos, there, same ▸ call⟩
      · have c : (statementOf m e).calls = [] := by rw [st]; cases o <;> rfl
        exact List.map_eq_nil_iff.1 c
      · have c : (statementOf m e).exits = [] := by rw [st]; cases o <;> rfl
        exact c

/-- **Every Solana write of a closed batch is an order that ran.** -/
theorem closed_batch_is_orders (bc : BookCfg H Q cfg) {inst : Dg} : ∀ {acts : List (Action Seal)} {s s' : L2State},
    applyAll cfg (closedBackend H Q P inst) s acts = some s' → ∀ before e after, acts = before ++ .exec e :: after → e.writes ≠ [] →
      ∃ m o, applyAll cfg (closedBackend H Q P inst) s before = some m ∧ RanAt H P cfg inst m e o
  | [], _, _, _, before, _, _, q, _ => by simp at q
  | a :: acts, s, s', h, before, e, after, q, some_ => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e₁
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at q
      obtain ⟨rfl, _⟩ := q
      obtain ⟨o, ho⟩ := exec_is_order bc e₁ some_
      exact ⟨s, o, rfl, ho⟩
    | cons b before =>
      simp only [List.cons_append, List.cons.injEq] at q
      obtain ⟨rfl, q⟩ := q
      obtain ⟨m, o, run, ran⟩ := closed_batch_is_orders bc h before e after q some_
      exact ⟨m, o, by simp only [applyAll, e₁]; exact run, ran⟩

/-- **L1 settles a closed batch by one proof.** It holds the proof's outputs, in which the claims are zero, and the entries and exits it told itself. The state goes
where the kernel's own actions take it under `closedBackend`: a key's account moves, and has another key, on what its key says, and each Solana account written is
written by a transfer that ran, whose message its queue carried. L1 carries nothing out and hears of no claim. -/
theorem closed_settles_on_l1 (bc : BookCfg H Q cfg) {pre inst post : Dg} {n : Word} {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : ClosedStep H Q P pre inst post (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Broken H Q ∨ ∃ (acts : List (Action Seal)) (s' : L2State), applyAll cfg (closedBackend H Q P inst) s acts = some s' ∧
      rootOf H s' = post ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map (fun e => e.pays H) ∧
      ∀ before x after, acts = before ++ .exec x :: after → x.writes ≠ [] →
        ∃ m t, applyAll cfg (closedBackend H Q P inst) s before = some m ∧ RanAt H P cfg inst m x t := by
  haveI : Nonempty Seal := ⟨none⟩
  refine (closed_settles bc (closedBackend_keys inst) (closedBackend_orders inst) hd he h g w ri e nd).imp id ?_
  rintro ⟨acts, s', run, _, _, _, e', len, ex⟩
  exact ⟨acts, s', run, e', len, ex, closed_batch_is_orders bc run⟩

/-! ## The hypotheses are met, and what is refused -/

/-- A transfer that runs. -/
def aTransfer : Sent := ⟨⟨7#64, 0#64, 0#64, 0#64⟩, ⟨8#64, 0#64, 0#64, 0#64⟩, Dg.zero, 100#64, 6000#64, 0#64, false, 3#64⟩

theorem aTransfer_runs : aTransfer.Runs := by constructor <;> decide

/-- A payer without the fee, a transfer to itself, and one to the bridge do not run. -/
#tooth tooth_what_does_not_run : ¬ ({ aTransfer with l := 5099#64 } : Sent).Runs ∧ ¬ ({ aTransfer with dst := aTransfer.src } : Sent).Runs ∧
    ¬ ({ aTransfer with dst := bridgeKey } : Sent).Runs :=
  ⟨fun h => absurd h.covers (by decide), fun h => h.two rfl, fun h => h.bridge rfl⟩

/-- **A write that no order makes is no claim of a closed run**: whatever is claimed of a transaction, if its blocks are not those of an order that runs, then it
is not among the claims checked, or the blocks are broken. -/
#tooth tooth_no_other_claim : ∀ {tx : Dg} {slot fee : Word} {items : List EvItem}, ChainIn H Q Dg.zero (evBlocks H tx slot fee items) →
    (∀ o : Order, o.Runs H → evBlocks H tx slot fee items ≠ evBlocks H (o.tx H P) o.slot feeW (o.items H P)) →
    Broken H Q ∨ ∀ inst here, ¬ Shown H Q P inst here (chain H (evBlocks H tx slot fee items)) := by
  intro tx slot fee items hl no
  by_cases nb : Broken H Q
  · exact .inl nb
  refine .inr fun inst here h => ?_
  have last := last_ev (H := H) tx slot fee items
  rcases shown_blocks nb hl h with ⟨o, runs, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩
  · exact no o runs e
  · rw [e] at last; simp [legOf, callOf, evEnd] at last
  · rw [e] at last; simp [consentOf, evEnd] at last
  · rw [e] at last; simp [floorOf, evEnd] at last

/-- **What a key signs of a change of key names the instance**: the digest signed for one is that for another only if they are one. -/
#tooth tooth_consent_names_its_instance : ∀ {y inst other : Dg}, ChainIn H Q Dg.zero (sealOf y inst) → ChainIn H Q Dg.zero (sealOf y other) →
    chain H (sealOf y inst) = chain H (sealOf y other) → Broken H Q ∨ inst = other := by
  intro y inst other h₁ h₂ e
  by_cases nb : Broken H Q
  · exact .inl nb
  have := chain_eq nb h₁ h₂ e
  simp only [sealOf, List.cons.injEq, and_true, true_and] at this
  exact .inr this

/-- **A key of several that asks for more signatures than it has keys says nothing.** -/
#tooth tooth_more_than_there_are : ∀ {i : Nat} {m : Dg} {ks : List Dg} {c : Nat}, ks.length < c → ¬ Members H Q i m ks c :=
  fun lt h => absurd h.le (by omega)

/-- **Tokens go only from the payer's own account, to one of the same mint, and no more than there are.** -/
#tooth tooth_tokens_that_do_not_go : ∀ {t : Paid}, t.own.owner ≠ t.payer ∨ t.other.mint ≠ t.own.mint ∨ t.a.toNat < t.n.toNat → ¬ t.Runs H := by
  rintro t (h | h | h) r
  · exact h r.owner
  · exact h r.mint
  · exact absurd r.covers (by omega)

/-- The bytes of the closed step book, and the digest that names it in a statement. -/
def closedStateBook : ByteArray := encodeStateBook closedStepBook stepAbi
def closedBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List closedStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms isPerm_real closedStepBook_regions closedStepBook_semantics closedStepBook_sound Shown.held shown_blocks Members.signed Members.le comb_inj path_in_tail
  several_is_not_one closed_settles
  closedBackend_orders closedBackend_keys exec_is_order closed_batch_is_orders closed_settles_on_l1 aTransfer_runs tooth_what_does_not_run tooth_no_other_claim
  tooth_tokens_that_do_not_go tooth_consent_names_its_instance tooth_more_than_there_are

end PanZk.Zkvm.SolanaSquared.Book

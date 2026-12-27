-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Entry
import PanZk.Zkvm.SovereignBook.Moves
import PanZk.Zkvm.SovereignBook.Facts
import PanZk.Zkvm.SolanaSquaredClosingBound

/-!
# What a proof of an agent's move says

* `agentBook_sound`: an accepted run is a move of **every** agent whose commitment is the root before, under every terms whose digest are the arguments: `Sovereign.step` makes it in the slot that the outputs name,
  the agent after it has the root after as its commitment, the lamports that the outputs name are the move's gain, and the transaction that they name is one that the move can be in (`InTx`). The host of
  that step has no other draws than those that the terms' roots open (`drawOf`), and a crank comes with the opened draw of the first slot after the cut.
* `Shows.keeps`: the agent after has again all that the theorem asks of the agent before, so runs follow one another.
* `crank_once`: two accepted cranks of one agent in the same or in different slots leave one commitment and gain the same. After either, there is no cut that a third could be of (`cranked_is_over`).
* `agent_leg`: with `Closing.bound_leg`, a leg of an account under the bound key of this book is such a move, in the leg's own transaction, count, slot, account and ledger.

All of it holds unless two of the blocks that were hashed have one digest, or one has the digest zero (`Broken`).
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 2048

variable {H : Comp} {Q : Asked}

/-! ## The book -/

private theorem list15 {α : Type} {P : α → Prop} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α}
    (h0 : P a0) (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6) (h7 : P a7)
    (h8 : P a8) (h9 : P a9) (h10 : P a10) (h11 : P a11) (h12 : P a12) (h13 : P a13) (h14 : P a14) :
    ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14

private theorem agentContracts_move : ∀ i, 2 ≤ i → i ≤ 8 → agentContracts H Q i = fun mem _ _ cs _ => moveC H Q mem (dgAt cs 0) i := by
  intro i lo hi
  unfold agentContracts
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]

theorem agentBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) : ∀ src ∈ agentBook.srcs, RegionSatisfiesContract agentBook sponge (agentContracts H Q) src :=
  list15
    (@entry_region H Q agentBook sponge hs (agentContracts H Q) (@agentContracts_move H Q) rfl)
    (@Samasika.Book.path_region H Q sponge hs agentBook (agentContracts H Q) (fun _ _ _ _ _ => Iff.rfl))
    (@mail_region H Q agentBook sponge hs (agentContracts H Q) rfl (@agentContracts_move H Q 2 (by decide) (by decide)))
    (@fund_region agentBook sponge (agentContracts H Q) (@agentContracts_move H Q 3 (by decide) (by decide)))
    (@cut_region H Q agentBook sponge hs (agentContracts H Q) (@agentContracts_move H Q 4 (by decide) (by decide)))
    (@crank_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl rfl (@agentContracts_move H Q 5 (by decide) (by decide)))
    (@pass_region H Q agentBook sponge hs (agentContracts H Q) (@agentContracts_move H Q 6 (by decide) (by decide)))
    (@collect_region H Q agentBook sponge hs (agentContracts H Q) rfl (@agentContracts_move H Q 7 (by decide) (by decide)))
    (@lapse_region H Q agentBook sponge hs (agentContracts H Q) rfl (@agentContracts_move H Q 8 (by decide) (by decide)))
    (@beacon_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl)
    (@letters_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl rfl)
    (@rules_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl)
    (@acts_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl)
    (@word_region H Q agentBook sponge hs (agentContracts H Q) rfl)
    (@without_region H Q agentBook sponge hs (agentContracts H Q) rfl)

/-! ## What it shows -/

/-- What is known of an agent under these terms: every agent has it from its first state on (`Knows.genesis`), and every shown move keeps it. -/
structure Knows (H : Comp) (Q : Asked) (T : Terms) (s : Agent Reflex) : Prop where
  asked : AgentIn H Q s
  fits : Fits T s
  good : Good T s

/-- What the terms of an account are: numbers that words hold, by blocks that were asked. -/
structure KnownTerms (H : Comp) (Q : Asked) (T : Terms) : Prop where
  asked : TermsIn H Q T
  fits : FitsTerms T

/-- Where a leg is. -/
structure Place where
  tx : Dg
  nonce : Word
  slot : Word
  me : Dg
  inst : Dg

/-- **One shown move**: `s` makes the move `m` at the place `p` and is `t`, and its account gains `gain` lamports. -/
structure Shows (H : Comp) (Q : Asked) (T : Terms) (p : Place) (gain : Word) (s : Agent Reflex) (m : Move Reflex) (t : Agent Reflex) : Prop where
  step : step (around_ H Q T p.me) T p.slot.toNat s m = some t
  gain : gain = BitVec.ofInt 64 (m.gain (around_ H Q T p.me) T s)
  tx : InTx H p.me p.tx s m
  /-- An episode is of an opened draw, that of the first slot after its cut. -/
  drawn : (∃ x, m = .crank x) → ∃ c d, s.cut = some c ∧ T.Draws H Q (c.slot + 1) d ∧ (around_ H Q T p.me).beacon (c.slot + 1) = some d
  keeps : Knows H Q T t

/-- What a statement of the book says: the digests of the terms, and of the agent before and after; the lamports; and the place. -/
def Accepted (H : Comp) (Q : Asked) (terms pre post : Dg) (gain : Word) (p : Place) : Prop :=
  ∀ (T : Terms) (s : Agent Reflex), KnownTerms H Q T → T.dg H = terms → Knows H Q T s → s.dg H = pre → ∃ m t, Shows H Q T p gain s m t ∧ t.dg H = post

/-- What the entry's contract says of the agents that were opened. -/
theorem entry_shows (nb : ¬ Book.Broken H Q) {mem : Heap} {pre terms : Dg} {a0 a1 ret : Word} {cs : List Word} (hp : dgAt cs 0 = pre) (ht : dgAt cs 4 = terms) (h : entryC H Q mem a0 a1 cs ret) :
    Accepted H Q terms pre (recAt mem (mem ret).1) (cellD mem cAt).d ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩ := by
  obtain ⟨qT, eT, qO, eO, qN, mv, post, _⟩ := h
  rw [ht] at eT mv
  rw [hp] at eO
  intro T s kt eqT ks eqS
  have hT := chain_eq nb kt.asked.whole qT (eqT.trans eT.symm)
  have hS := chain_eq nb ks.asked.whole qO (eqS.trans eO.symm)
  have b : Before H Q mem T s := ⟨nb, isTerms_of (List.cons.inj hT).2.symm, isAgent_of (List.cons.inj hS).2.symm, kt.asked, ks.asked.toPartsIn, kt.fits, ks.fits, ks.good⟩
  have fin : ∀ m t, Moved H Q mem T s m t → ((∃ x, m = .crank x) → ∃ c d, s.cut = some c ∧ T.Draws H Q (c.slot + 1) d) →
      ∃ m t, Shows H Q T ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩ (cellD mem cAt).d s m t ∧ t.dg H = recAt mem (mem ret).1 := by
    intro m t mo dr
    have cells : newCells mem = agentTag :: t.blocks H := congrArg (agentTag :: ·) mo.after.blocks
    refine ⟨m, t, ⟨mo.step, mo.gain, mo.tx, fun x => ?_, ⟨⟨mo.parts, by rw [← cells]; exact qN⟩, mo.fits, step_good ks.good mo.step⟩⟩, by rw [post, cells]; rfl⟩
    obtain ⟨c, d, hc, hd⟩ := dr x
    exact ⟨c, d, hc, hd, by unfold around_ host; exact drawOf_eq nb hd⟩
  rw [← eqT] at mv
  generalize (cellD mem cAt).c.toNat = k at mv
  match k, mv with
  | 2, mv => obtain ⟨m, t, mo⟩ := mail_moves b mv; exact fin m t mo fun ⟨x, e⟩ => crank_drawn b mo e
  | 3, mv => obtain ⟨m, t, mo⟩ := fund_moves b mv; exact fin m t mo fun ⟨x, e⟩ => crank_drawn b mo e
  | 4, mv => obtain ⟨m, t, mo⟩ := cut_moves b mv; exact fin m t mo fun ⟨x, e⟩ => crank_drawn b mo e
  | 5, mv => obtain ⟨c, d, t, hc, hd, mo⟩ := crank_moves b mv; exact fin _ t mo fun _ => ⟨c, d, hc, hd⟩
  | 6, mv => obtain ⟨m, t, mo⟩ := pass_moves b mv; exact fin m t mo fun ⟨x, e⟩ => crank_drawn b mo e
  | 7, mv => obtain ⟨m, t, mo⟩ := collect_moves b mv; exact fin m t mo fun ⟨x, e⟩ => crank_drawn b mo e
  | 8, mv => obtain ⟨m, t, mo⟩ := lapse_moves b mv; exact fin m t mo fun ⟨x, e⟩ => crank_drawn b mo e
  | 0, mv | 1, mv | _ + 9, mv => exact mv.elim
where
  crank_drawn {mem : Heap} {T : Terms} {s : Agent Reflex} (_ : Before H Q mem T s) {m : Move Reflex} {t : Agent Reflex} (mo : Moved H Q mem T s m t) {x : Option Shown} (e : m = .crank x) :
      ∃ c d, s.cut = some c ∧ T.Draws H Q (c.slot + 1) d := by
    subst e
    obtain ⟨c, d, _, hc, _, _, hd, _⟩ := crank_some mo.step
    unfold around_ host drawOf at hd
    dsimp only at hd
    exact open Classical in
      if h : ∃ d', T.Draws H Q (c.slot + 1) d' then ⟨c, h.choose, hc, h.choose_spec⟩
      else by rw [dite_eq_right h] at hd; cases hd

/-- The seventeen words of a statement: the move's number, the lamports, no other asset, and the place. -/
def outWords (own gain : Word) (p : Place) : List Word := own :: gain :: 0#64 :: (p.tx.words ++ (p.nonce :: p.slot :: (p.me.words ++ p.inst.words)))

/-- **What an accepted proof of the book says.** Lanes satisfying their circuits, the state entry satisfied on region `0` with status `0`, and the link facts (as in `cpmmFissionBook_sound`). -/
theorem agentBook_sound (nb : ¬ Book.Broken H Q) {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ agentBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit agentAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord agentAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts agentAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    ∃ own gain p, (stateEntryOuts agentAbi obl).map we = outWords own gain p ∧
      Accepted H Q (dgAt ((stateEntryArgs agentAbi obl).map we) 0) (dgAt (entryPreRoots.map we) 0) (dgAt (entrySettledRoots.map we) 0) gain p := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract agentBook agentAbi 0 obl agentBook_anchors_ok sponge
    (agentContracts H Q) (agentBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  have outs := hC.2.2.2.2.2.2.2
  refine ⟨(cellD mem cAt).c, (cellD mem cAt).d, ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩, ?_, ?_⟩
  · refine Eq.trans ?_ outs
    simp only [stateEntryOuts, agentAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]
    have hpre4 : entryPreRoots.map we = [we (entryWPreRoot 0), we (entryWPreRoot 1), we (entryWPreRoot 2), we (entryWPreRoot 3)] := rfl
    have hpre : dgAt (entryPreRoots.map we ++ (stateEntryArgs agentAbi obl).map we) 0 = dgAt (entryPreRoots.map we) 0 := by
      rw [hpre4]; rfl
    have hterms : dgAt (entryPreRoots.map we ++ (stateEntryArgs agentAbi obl).map we) 4 = dgAt ((stateEntryArgs agentAbi obl).map we) 0 := by
      rw [hpre4]; rfl
    exact entry_shows nb (a0 := we entryWArg0) (a1 := we entryWArg1) hpre hterms hC

/-! ## One outcome of a cut -/

/-- **One cut, one outcome.** Two proofs show a crank of the agent `s`, whoever made them, for whatever keepers and in whatever slots. They leave one agent, and take the same reward. -/
theorem crank_once {T : Terms} {p q : Place} {g g' : Word} {s t u : Agent Reflex} {x y : Option Shown} (same : p.me = q.me) (h : Shows H Q T p g s (.crank x) t) (k : Shows H Q T q g' s (.crank y) u)
    (r : Reflex) (hr : s.mind = .reflex r) : t = u ∧ g = g' := by
  obtain ⟨tx, n, slot, me, inst⟩ := p
  obtain ⟨tx', n', slot', me', inst'⟩ := q
  obtain rfl : me = me' := same
  have h₁ := h.step; have k₁ := k.step
  obtain ⟨c, hc⟩ : ∃ c, s.cut = some c := by obtain ⟨c, _, _, e, _⟩ := crank_some h₁; exact ⟨c, e⟩
  have one : ∀ d, (around_ H Q T me).beacon (c.slot + 1) = some d → (around_ H Q T me).OneThought (fun _ _ => none) (s.asks c) ((around_ H Q T me).seed (s.asks c) d) [x, y] := by
    intro d _
    unfold Host.OneThought
    rw [show (s.asks c).mind = .reflex r from hr]
    trivial
  obtain ⟨_, _, _, _, _, e₁, e₂, _⟩ := episode_output_unique one hc (.nil s) (.nil s) h₁ k₁
  exact ⟨e₁.trans e₂.symm, h.gain.trans k.gain.symm⟩

/-- An episode is made once: nobody cranks or passes over the agent that it left, until another cut. -/
theorem cranked_is_over {T : Terms} {p q : Place} {g g' : Word} {s t u : Agent Reflex} {x : Option Shown} (h : Shows H Q T p g s (.crank x) t) {m : Move Reflex} (hm : (∃ y, m = .crank y) ∨ m = .pass) :
    ¬ Shows H Q T q g' t m u := by
  intro k
  obtain ⟨c, b, th, _, _, _, _, _, rfl⟩ := crank_some h.step
  have k := k.step
  rcases hm with ⟨y, rfl⟩ | rfl
  · obtain ⟨_, _, _, e, _⟩ := crank_some k; cases e
  · obtain ⟨_, e, _⟩ := pass_some k; cases e

/-- One that nobody has written to or paid. -/
theorem Knows.genesis {T : Terms} (r : Reflex) (ask : AgentIn H Q { mind := .reflex r, memory := List.replicate r.length 0 }) (fr : ∀ x ∈ r, FitsRule x) (short : r.length ≤ T.words) :
    Knows H Q T { mind := .reflex r, memory := List.replicate r.length 0 } where
  asked := ask
  fits := by
    refine ⟨show 0 < lim by decide, show 0 < word64 by decide, show 0 < lim by decide, show fees [] < lim by decide, fun _ h => (nomatch h), fun m h => ?_, by simpa using short, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun r' h => ?_⟩
    · rw [(List.mem_replicate.1 h).2]; decide
    · cases h; exact fr
  good := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => (nomatch h), fun _ h => (nomatch h), List.nodup_nil⟩

/-! ## A leg in the ledger -/

/-- **A leg of an agent's account is a move of the agent**, where the proofs under the names `l` are of this book: `Says` gives what such a proof states, by the words of its statement (`Closing.Gains`,
`Closing.Where`). The move is in the leg's own transaction, count, slot, account and ledger; or one of some blocks was hit that no key of an owner is the digest of. -/
theorem agent_leg (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {inst tx key com before : Dg} {T : Terms} {s : Agent Reflex} {l : List Dg} {d0 a d1 nonce slot : Word}
    (book : ∀ name ∈ l, ∀ S com' before' terms' g g1 tx' key' nonce' slot', Says name S → Closing.Gains S before' com' terms' g g1 → Closing.Where S tx' key' inst nonce' slot' →
      Accepted H Q terms' before' com' g ⟨tx', nonce', slot', key', inst⟩)
    (hl : ChainIn H Q Dg.zero l) (hk : ChainIn H Q (Closing.boundHead 0#64) (Closing.provenBlocks (chain H l) (T.dg H))) (kt : KnownTerms H Q T) (ks : Knows H Q T s) (hs : s.dg H = before)
    (h : (Closing.provenBackend H Q Says inst).leg (wide (Closing.boundKey H (chain H l) (T.dg H) 0#64)) (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = Closing.provenTail ∨ H x y = Closing.boundHead 0#64 ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk Closing.rightsPerm home kind)) ∨
      ∃ m t, Shows H Q T ⟨tx, nonce, slot, key, inst⟩ d0 s m t ∧ t.dg H = com := by
  rcases Closing.bound_leg nb hl hk h with hit | ⟨name, m, S, d1', says, g, _, w⟩
  · exact .inl hit
  · exact .inr (book name m S com before (T.dg H) d0 d1' tx key nonce slot says g w T s kt rfl ks hs)


/-! ## Producers from accepted region runs and concrete genesis instances -/

section Producers

theorem Amount.fits_lit {n : Nat} (h : n < word64) : Amount.Fits (.lit n) := h
theorem Does.fits_pay_lit (to : Whom) {n : Nat} (h : n < word64) : Does.Fits (.pay to (.lit n)) := h

theorem FitsRule.of_pay {tag odds times : Nat} (ht : tag < word64) (ho : odds < word64) (hm : times < word64)
    {to : Whom} {n : Nat} (hn : n < word64) : FitsRule ⟨some tag, odds, times, [.pay to (.lit n)]⟩ where
  tag _ h := by cases h; exact ht
  odds := ho
  times := hm
  does d hd := by simp only [List.mem_singleton] at hd; subst hd; exact Does.fits_pay_lit to hn

def compSponge (H : Comp) (Q : Asked) : SpongeRel :=
  fun ws => ∃ a b : Dg, Q a b ∧ ws = a.words ++ b.words ++ (H a b).words

theorem isComp_compSponge (H : Comp) (Q : Asked) : IsComp H Q (compSponge H Q) := by
  intro a b r ⟨a', b', hq, heq⟩
  simp only [Dg.words, List.cons_append, List.nil_append, List.cons.injEq] at heq
  rcases heq with ⟨ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hr1, hr2, hr3, hr4, _⟩
  have ha : a = a' := by cases a; cases a'; simp_all
  have hb : b = b' := by cases b; cases b'; simp_all
  subst ha; subst hb
  exact ⟨by cases r; cases hx : H a b; simp_all, hq⟩

theorem Terms.withinBeacon_of_lt {T : Terms} {slot : Nat} (h : slot + 1 < 2 ^ T.depth) : T.withinBeacon slot :=
  Or.inr h

theorem OpensFrom.single {H : Comp} {Q : Asked} {j : Nat} {x sib : Dg}
    (hq1 : Q x (beaconBlock 1 j)) (hq2 : Q sib (H x (beaconBlock 1 j))) :
    OpensFrom H Q 1 1 j [H sib (H x (beaconBlock 1 j))] [x] :=
  ⟨hq1, ⟨[sib], rfl, ⟨hq2, rfl, rfl⟩⟩, trivial⟩

theorem PairIn.of_asked {Q : Asked} {a b : Dg} (h : Q a b) : PairIn Q a b := fun _ => h

theorem AssetsIn.of_single {H : Comp} {Q : Asked} (v : AssetVault) (d : AssetDue)
    (hv : Q Dg.zero (numD v.asset.toNat v.treasury v.spent 0))
    (hd2 : Q Dg.zero (chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas]))
    (hp : Q (chain H [numD v.asset.toNat v.treasury v.spent 0]) (chain H [chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas]])) :
    AssetsIn H Q [v] [d] where
  vaults := ⟨hv, trivial⟩
  dues := ⟨hd2, trivial⟩
  pair := PairIn.of_asked hp

theorem MindIn.of_reflex_single {H : Comp} {Q : Asked} (r : Rule)
    (hr : RuleIn H Q r)
    (h1 : Q Dg.zero reflexTag)
    (h2 : Q (H Dg.zero reflexTag) (r.dg H)) :
    MindIn H Q (.reflex [r]) :=
  ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hr, ⟨h1, h2, trivial⟩⟩

theorem AgentIn.of_genesis {H : Comp} {Q : Asked} (r : Reflex)
    (hm : MindIn H Q (.reflex r))
    (hmem : WordsIn H Q (List.replicate r.length 0))
    (hwhole : ChainIn H Q Dg.zero (agentTag :: ({ mind := .reflex r, memory := List.replicate r.length 0 } : Agent Reflex).blocks H)) :
    AgentIn H Q { mind := .reflex r, memory := List.replicate r.length 0 } where
  mind := hm
  memory := hmem
  inbox := ⟨(fun _ h => nomatch h), trivial⟩
  cut _ h := by cases h
  dues := ⟨(fun _ h => nomatch h), trivial⟩
  next := trivial
  assets := ⟨trivial, trivial, fun h => absurd ⟨rfl, rfl⟩ h⟩
  whole := hwhole

private theorem src_regionId_eq {α : PanZk.Zkvm.SemDsl.SemTy} {src : SemSrc}
    (id : Nat) (name : String) (cost ncarry : Nat)
    (p : PanZk.Zkvm.SemDsl.SemM (PanZk.Zkvm.SemDsl.W α))
    (hdef : src = PanZk.Zkvm.SemDsl.SemM.regionC id name cost ncarry p) :
    src.regionId = id := by
  subst hdef
  rw [(PanZk.Zkvm.SemDsl.semRegionC_no_slots id name cost ncarry p).1]

private theorem eval_region_contract {book : SemBook} {sponge : SpongeRel} {K : BookContracts book}
    {src : SemSrc} {i : Nat} {C : RegionContract}
    (hr : RegionSatisfiesContract book sponge K src)
    (hid : src.regionId = i) (hC : K i = C)
    {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = src.ncarry) (hst : (evalSrc src a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk K mem) qr) :
    C mem a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret := by
  have h := hr mem a0 a1 fuelIn cs rs hcl hst hlog
  rw [hid, hC] at h
  exact h

theorem mailC_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = mailSrc.ncarry) (hst : (evalSrc mailSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc mailSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    mailC H Q mem :=
  eval_region_contract (@mail_region H Q agentBook sponge hs (agentContracts H Q) rfl (@agentContracts_move H Q 2 (by decide) (by decide)))
    (src_regionId_eq 2 "agent_mail" 1 4 mailProg rfl) (C := fun mem _ _ _ _ => mailC H Q mem)
    (@agentContracts_move H Q 2 (by decide) (by decide)) hcl hst hlog

theorem fundC_of_eval {sponge : SpongeRel} {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = fundSrc.ncarry) (hst : (evalSrc fundSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc fundSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    fundC mem :=
  eval_region_contract (@fund_region agentBook sponge (agentContracts H Q) (@agentContracts_move H Q 3 (by decide) (by decide)))
    (src_regionId_eq 3 "agent_fund" 1 4 fundProg rfl) (C := fun mem _ _ _ _ => fundC mem)
    (@agentContracts_move H Q 3 (by decide) (by decide)) hcl hst hlog

theorem cutC_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = cutSrc.ncarry) (hst : (evalSrc cutSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc cutSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    cutC H Q mem :=
  eval_region_contract (@cut_region H Q agentBook sponge hs (agentContracts H Q) (@agentContracts_move H Q 4 (by decide) (by decide)))
    (src_regionId_eq 4 "agent_cut" 1 4 cutProg rfl) (C := fun mem _ _ _ _ => cutC H Q mem)
    (@agentContracts_move H Q 4 (by decide) (by decide)) hcl hst hlog

theorem crankC_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = crankSrc.ncarry) (hst : (evalSrc crankSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc crankSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    crankC H Q mem (dgAt cs 0) :=
  eval_region_contract (@crank_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl rfl (@agentContracts_move H Q 5 (by decide) (by decide)))
    (src_regionId_eq 5 "agent_crank" 1 4 crankProg rfl) (C := fun mem _ _ cs _ => crankC H Q mem (dgAt cs 0))
    (@agentContracts_move H Q 5 (by decide) (by decide)) hcl hst hlog

theorem passC_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = passSrc.ncarry) (hst : (evalSrc passSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc passSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    passC H Q mem :=
  eval_region_contract (@pass_region H Q agentBook sponge hs (agentContracts H Q) (@agentContracts_move H Q 6 (by decide) (by decide)))
    (src_regionId_eq 6 "agent_pass" 1 4 passProg rfl) (C := fun mem _ _ _ _ => passC H Q mem)
    (@agentContracts_move H Q 6 (by decide) (by decide)) hcl hst hlog

theorem collectC_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = collectSrc.ncarry) (hst : (evalSrc collectSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc collectSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    collectC H Q mem :=
  eval_region_contract (@collect_region H Q agentBook sponge hs (agentContracts H Q) rfl (@agentContracts_move H Q 7 (by decide) (by decide)))
    (src_regionId_eq 7 "agent_collect" 1 4 collectProg rfl) (C := fun mem _ _ _ _ => collectC H Q mem)
    (@agentContracts_move H Q 7 (by decide) (by decide)) hcl hst hlog

theorem lapseC_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hcl : cs.length = lapseSrc.ncarry) (hst : (evalSrc lapseSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc lapseSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    lapseC H Q mem :=
  eval_region_contract (@lapse_region H Q agentBook sponge hs (agentContracts H Q) rfl (@agentContracts_move H Q 8 (by decide) (by decide)))
    (src_regionId_eq 8 "agent_lapse" 1 4 lapseProg rfl) (C := fun mem _ _ _ _ => lapseC H Q mem)
    (@agentContracts_move H Q 8 (by decide) (by decide)) hcl hst hlog

theorem without_of_collectC {mem : Heap} (h : collectC H Q mem) : Without H Q mem (chain H (dueCells mem)) := h.2.1

theorem deeds_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    {b : Bool} (hb : cs.getD 2 0#64 = flag b)
    (hcl : cs.length = actsSrc.ncarry) (hst : (evalSrc actsSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc actsSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    ∃ ys : List Deed, Deeds H Q (aroundM mem) b (recAt mem (cs.getD 1 0#64)) (recK mem (cs.getD 1 0#64) 2)
      (Amounts H Q b (recK mem (cs.getD 1 0#64) 4)) ys ⟨dgAt cs 3, dgAt cs 7, dgAt cs 11, dgAt cs 15⟩ (stAt mem (cs.getD 0 0#64)) := by
  have h := eval_region_contract (@acts_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl)
    (src_regionId_eq 12 "agent_acts" 1 27 actsProg rfl) (C := actsC H Q) rfl hcl hst hlog
  obtain ⟨ys, _, _, _, hd⟩ := h b hb
  exact ⟨ys, hd⟩

theorem rulesRun_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    {b : Bool} (hb : cs.getD 3 0#64 = flag b)
    (hcl : cs.length = rulesSrc.ncarry) (hst : (evalSrc rulesSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc rulesSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    ∃ rws : List RuleW, RulesRun H Q (aroundM mem) ⟨b, cs.getD 4 0#64, cs.getD 5 0#64⟩ (recAt mem (cs.getD 2 0#64)) (recK mem (cs.getD 2 0#64) 2)
      (Amounts H Q b (recK mem (cs.getD 2 0#64) 4)) (stAt mem (cs.getD 0 0#64)) (stAt mem (cs.getD 1 0#64)) (recAt mem (cs.getD 1 0#64)) rws (cs.getD 6 0#64) (dgAt cs 15) := by
  have h := eval_region_contract (@rules_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl)
    (src_regionId_eq 11 "agent_rules" 1 19 rulesProg rfl) (C := rulesC H Q) rfl hcl hst hlog
  obtain ⟨rws, _, _, _, _, _, _, hrr⟩ := h b hb
  exact ⟨rws, hrr⟩

theorem letters_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hrt : dgAt cs 10 = H Dg.zero reflexTag)
    (hcl : cs.length = lettersSrc.ncarry) (hst : (evalSrc lettersSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc lettersSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    ∃ xs : List LetterW, Letters H Q (aroundM mem) (oldD mem 3) (dgAt cs 6) (recAt mem (evalSrc lettersSrc a0 a1 fuelIn cs rs).ret)
      (stAt mem (evalSrc lettersSrc a0 a1 fuelIn cs rs).ret) xs (cs.getD 1 0#64) (recAt mem (cs.getD 0 0#64)) (stAt mem (cs.getD 0 0#64)) := by
  have h := eval_region_contract (@letters_region H Q agentBook sponge hs (agentContracts H Q) rfl rfl rfl)
    (src_regionId_eq 10 "agent_letters" 1 14 lettersProg rfl) (C := lettersC H Q) rfl hcl hst hlog
  obtain ⟨xs, _, _, _, hl⟩ := h hrt
  exact ⟨xs, hl⟩

theorem rules_of_crankC {mem : Heap} {terms : Dg} (h : crankC H Q mem terms) (hw : (cellD mem (cX 0)).b ≠ 0#64) :
    ∃ lf lh words m₁ m₂ s₁ s₂ n,
      Rules H Q (aroundM mem) ⟨false, 0#64, luckW H (chain H (seedCells mem terms)) n⟩ lf lh (Amounts H Q false words) (oldD mem 3) m₁ m₂ s₁ s₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨ls, m₁, m₂, s₁, s₂, n, _, _, _, _, hwake, _⟩, _⟩ := h
  obtain ⟨lf, lh, words, hr⟩ := hwake hw
  exact ⟨lf, lh, words, m₁, m₂, s₁, s₂, n, hr⟩

theorem wordAt_of_eval {sponge : SpongeRel} (hs : IsComp H Q sponge) {mem : Heap} {a0 a1 fuelIn : Word} {cs : List Word} {rs : List Reply}
    (hz : dgAt cs 2 = Dg.zero) (h0 : cs.getD 1 0#64 = 0#64)
    (hcl : cs.length = wordSrc.ncarry) (hst : (evalSrc wordSrc a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc wordSrc a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk (agentContracts H Q) mem) qr) :
    WordAt H Q (dgAt cs 6) (cs.getD 0 0#64) (evalSrc wordSrc a0 a1 fuelIn cs rs).ret := by
  have h := eval_region_contract (@word_region H Q agentBook sponge hs (agentContracts H Q) rfl)
    (src_regionId_eq 13 "agent_word" 1 10 wordProg rfl) (C := wordC H Q) rfl hcl hst hlog
  obtain ⟨ws, hlen, hch, heq, hret⟩ := h
  rw [hz] at hch heq
  refine ⟨ws, hch, heq, ?_⟩
  rw [hret, h0]
  split
  · rfl
  · rename_i hge
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem Amounts.of_word {words : Dg} {y : Deed} (h1 : y.a.c ≠ 0#64) (hw : WordAt H Q words y.a.d y.v) :
    Amounts H Q true words y := by
  unfold Amounts
  rw [ite_eq_right h1, ite_eq_left rfl]
  exact hw

theorem Shows.of_accepted {T : Terms} {s : Agent Reflex} {terms pre post : Dg} {gain : Word} {p : Place}
    (ha : Accepted H Q terms pre post gain p) (kt : KnownTerms H Q T) (eqT : T.dg H = terms)
    (ks : Knows H Q T s) (eqS : s.dg H = pre) :
    ∃ m t, Shows H Q T p gain s m t ∧ t.dg H = post :=
  ha T s kt eqT ks eqS

end Producers

#assert_std_axioms agentFacts_eq agentBook_anchors_ok agentBook_regions entry_shows agentBook_sound crank_once cranked_is_over Knows.genesis agent_leg Amount.fits_lit Does.fits_pay_lit FitsRule.of_pay isComp_compSponge Terms.withinBeacon_of_lt OpensFrom.single PairIn.of_asked AssetsIn.of_single MindIn.of_reflex_single AgentIn.of_genesis mailC_of_eval fundC_of_eval cutC_of_eval crankC_of_eval passC_of_eval collectC_of_eval lapseC_of_eval without_of_collectC deeds_of_eval rulesRun_of_eval letters_of_eval rules_of_crankC wordAt_of_eval Amounts.of_word Shows.of_accepted

end PanZk.Zkvm.SolanaSquared.Sovereign.Book

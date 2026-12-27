-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Contracts

/-! # What the regions say, as moves of an agent

For every agent whose blocks were opened: the blocks after are those of the agent that `Sovereign.step` leaves, for a move that the leg's gain and transaction are of. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Comp} {Q : Asked}

/-! ## The host that the terms make -/

open Classical in
/-- The draw of a slot under an agent's terms, once somebody showed it: `draws_unique` says that there is one. -/
noncomputable def drawOf (H : Comp) (Q : Asked) (T : Terms) (slot : Nat) : Option Digest := if h : ∃ d, T.Draws H Q slot d then some h.choose else none

theorem drawOf_eq (nb : ¬ Book.Broken H Q) {T : Terms} {slot : Nat} {d : Digest} (h : T.Draws H Q slot d) : drawOf H Q T slot = some d := by
  have e : ∃ d, T.Draws H Q slot d := ⟨d, h⟩
  unfold drawOf
  rw [dite_eq_left e, draws_unique nb e.choose_spec h]

/-- What is around the agent at `me` in a ledger that knows nothing but the agent's terms. -/
noncomputable def around_ (H : Comp) (Q : Asked) (T : Terms) (me : Dg) : Host Reflex := host H T (wide me) (drawOf H Q T)

/-! ## The blocks by their places -/

/-- `f` gives the ten blocks of `s`. -/
structure IsAgent (H : Comp) (f : Nat → Dg) (s : Agent Reflex) : Prop where
  b0 : f 0 = numD s.treasury s.epoch s.spent s.episode
  b1 : f 1 = numD s.inbox.length (fees s.inbox) s.dues.length 0
  b2 : f 2 = wakeD s.wakeAt
  b3 : f 3 = s.mind.dg H
  b4 : f 4 = wordsD H s.memory
  b5 : f 5 = lettersD H s.inbox
  b6 : f 6 = cutD H s.cut
  b7 : f 7 = duesD H s.dues
  b8 : f 8 = nextD H s.next
  b9 : f 9 = assetsD H s.assetVaults s.assetDues

theorem isAgent_of {f : Nat → Dg} {s : Agent Reflex} (h : (List.range 10).map f = s.blocks H) : IsAgent H f s := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Agent.blocks, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem IsAgent.blocks {f : Nat → Dg} {s : Agent Reflex} (h : IsAgent H f s) : (List.range 10).map f = s.blocks H := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Agent.blocks, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7, h.b8, h.b9]

structure IsTerms (H : Comp) (f : Nat → Dg) (T : Terms) : Prop where
  b0 : f 0 = numD T.least T.reserve T.epochCap T.epochSlots
  b1 : f 1 = numD T.bounty T.room T.words T.lapse
  b2 : f 2 = numD T.delay T.depth 0 0
  b3 : f 3 = chain H (T.roots.map nar)
  b4 : f 4 = chain H (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0)
  b5 : f 5 = chain H (T.soonVks.map fun d => H (nar d) (hi d))

theorem isTerms_of {f : Nat → Dg} {T : Terms} (h : (List.range 7).map f = T.blocks H) : IsTerms H f T := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Terms.blocks, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-! ## The transaction of a move -/

theorem exitD_owed (to : Dg) (n : Word) : exitD H to n = Book.owed H [⟨to, n, kValue, Dg.zero⟩] := rfl

/-- **The transaction that a move has to be in**: a letter's is of the letter and has the sender beside the agent; a payment's touches the agent and whoever is paid, or has the exit to it. An account that a
transaction names has a leg in it, so its key has agreed. -/
def InTx (H : Comp) (me tx : Dg) (s : Agent Reflex) : Move Reflex → Prop
  | .mail l => hi l.sender = Dg.zero ∧ ∃ number, tx = chain H [H (chain H (mailSalt number me (l.dg H))) Dg.zero, nar l.sender, me]
  | .collect i => ∀ d, s.dues[i]? = some d → hi d.to = Dg.zero ∧ match d.way with
    | .here => ∃ salt, tx = chain H [H salt Dg.zero, me, nar d.to]
    | .above => ∃ salt, tx = chain H [H salt (Book.owed H [⟨nar d.to, w64 d.lamports, kValue, Dg.zero⟩]), me]
    | .letter ws => ∃ number, tx = chain H [H (chain H (mailSalt number (nar d.to) (Letter.dg H ⟨wide me, ws, d.lamports⟩))) Dg.zero, me, nar d.to]
    | .call _ => False
  | _ => True

/-- What a run shows of an agent `s`: a move, the agent after it, and that the leg is of both. -/
structure Moved (H : Comp) (Q : Asked) (mem : Heap) (T : Terms) (s : Agent Reflex) (m : Move Reflex) (t : Agent Reflex) : Prop where
  step : step (around_ H Q T (cellD mem cMe)) T (cellD mem cAt).b.toNat s m = some t
  after : IsAgent H (newD mem) t
  parts : PartsIn H Q t
  fits : Fits T t
  gain : (cellD mem cAt).d = BitVec.ofInt 64 (m.gain (around_ H Q T (cellD mem cMe)) T s)
  tx : InTx H (cellD mem cMe) (cellD mem cTx) s m

/-- What is known before a move. -/
structure Before (H : Comp) (Q : Asked) (mem : Heap) (T : Terms) (s : Agent Reflex) : Prop where
  nb : ¬ Book.Broken H Q
  terms : IsTerms H (termD mem) T
  old : IsAgent H (oldD mem) s
  termsIn : TermsIn H Q T
  parts : PartsIn H Q s
  ft : FitsTerms T
  fits : Fits T s
  good : Good T s

theorem ofInt_neg (n : Nat) : BitVec.ofInt 64 (-(n : Int)) = 0#64 - w64 n := by
  rw [BitVec.ofInt_neg, ofInt_nat]; simp

theorem word_nat (x : Word) : x = w64 x.toNat := (w64_of_toNat x).symm

variable {mem : Heap} {T : Terms} {s : Agent Reflex}

/-- A key that is four words. -/
theorem nar_hi {x : Dg} : nar (wide x) = x ∧ hi (wide x) = Dg.zero := ⟨nar_wide x, hi_wide x⟩

theorem fund_moves (b : Before H Q mem T s) (h : fundC mem) : ∃ m t, Moved H Q mem T s m t := by
  obtain ⟨l₁, l₂, n0, keep⟩ := h
  have o := b.old
  rw [o.b0] at l₂ n0
  have e : w64 s.treasury + (cellD mem cAt).d = w64 (s.treasury + (cellD mem cAt).d.toNat) := by rw [← w64_add, w64_of_toNat]
  have t1 := b.fits.treasury
  change (w64 s.treasury + _).toNat < lim at l₂
  unfold lim at l₁ l₂ t1
  rw [e, w64_toNat (by omega)] at l₂
  refine ⟨.fund (cellD mem cAt).d.toNat, _, ⟨rfl, ?_, ⟨b.parts.mind, b.parts.memory, b.parts.inbox, b.parts.cut, b.parts.dues, b.parts.next, b.parts.assets⟩, ?_, ?_, trivial⟩⟩
  · have k : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9], newD mem i = oldD mem i := keep
    refine ⟨n0.trans ?_, (k 1 (by decide)).trans o.b1, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4, (k 5 (by decide)).trans o.b5,
      (k 6 (by decide)).trans o.b6, (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
    show (⟨w64 s.treasury + _, _, _, _⟩ : Dg) = _
    rw [e]; rfl
  · exact { b.fits with treasury := l₂ }
  · exact (word_nat _).trans (ofInt_nat _).symm

theorem letters_append (l : List Letter) (x : Letter) : lettersD H (l ++ [x]) = H (lettersD H l) (x.dg H) := by simp [lettersD, chain, chainFrom]
theorem fees_one (l : List Letter) (x : Letter) : fees (l ++ [x]) = fees l + x.fee := by simp [fees]

theorem LettersIn.append {l : List Letter} {x : Letter} (h : LettersIn H Q l) (hx : LetterIn H Q x) (q : Q (lettersD H l) (x.dg H)) : LettersIn H Q (l ++ [x]) := by
  refine ⟨fun y m => ?_, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact h.each y m
    · rw [List.mem_singleton.1 m]; exact hx
  · rw [List.map_append]; exact ChainIn.append.2 ⟨h.whole, q, trivial⟩

theorem mail_moves (b : Before H Q mem T s) (h : mailC H Q mem) : ∃ m t, Moved H Q mem T s m t := by
  obtain ⟨l₀, inB, ⟨za, zb, zc⟩, least, gain, ⟨ws, len, qw, ew⟩, ql, room, l₁, l₂, n1, ⟨q5, n5⟩, tx, keep⟩ := h
  have o := b.old
  have ft := b.ft
  have wb : T.withinBeacon (cellD mem cAt).b.toNat := by
    right
    rw [b.terms.b2] at inB
    have hd : (numD T.delay T.depth 0 0).b.toNat = T.depth := numD_b (by have := ft.depth.2; omega)
    rw [pow2W_toNat (by rw [hd]; exact ft.depth.2), hd] at inB
    unfold lim at l₀
    rw [word_nat (cellD mem cAt).b, show (1#64 : Word) = w64 1 from rfl, w64_add, w64_toNat (by omega)] at inB
    exact inB
  have k : ∀ i ∈ [0, 2, 3, 4, 6, 7, 8, 9], newD mem i = oldD mem i := keep
  let l : Letter := ⟨wide (cellD mem (cX 0)), ws.map (·.toNat), (cellD mem (cX 1)).d.toNat⟩
  have wd : wordsD H l.words = cellD mem (cX 2) ∧ WordsIn H Q l.words := by
    unfold wordsD WordsIn
    have : (l.words.map fun n => numD n 0 0 0) = ws.map wordB := by
      show ((ws.map (·.toNat)).map _) = _
      rw [List.map_map]
      refine List.map_congr_left fun w _ => ?_
      show (⟨w64 w.toNat, _, _, _⟩ : Dg) = _
      rw [w64_of_toNat]; rfl
    rw [this]; exact ⟨ew, qw⟩
  have bl : l.blocks H = [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2)] := by
    unfold Letter.blocks
    rw [wd.1]
    have h1 : nar l.sender = cellD mem (cX 0) := nar_wide _
    have h2 : hiN l.sender l.fee = cellD mem (cX 1) := by
      unfold hiN
      rw [show hi l.sender = Dg.zero from hi_wide _]
      refine Dg.ext za.symm zb.symm zc.symm (w64_of_toNat _)
    rw [h1, h2]
  have dg : l.dg H = chain H [cellD mem (cX 0), cellD mem (cX 1), cellD mem (cX 2)] := by unfold Letter.dg; rw [bl]
  have lin : LetterIn H Q l := ⟨wd.2, by rw [bl]; exact ql⟩
  have inboxLt : s.inbox.length < word64 := by have := b.good.inbox; have := ft.room; omega
  rw [b.terms.b0, numD_a (lt_word ft.least)] at least
  rw [b.terms.b1, numD_c (by have := ft.words; omega)] at len
  rw [b.terms.b1, o.b1, numD_a inboxLt, numD_b (by have := ft.room; omega)] at room
  have ff := b.fits.fees
  rw [o.b1] at l₂ n1
  change (w64 (fees s.inbox) + _).toNat < lim at l₂
  rw [word_nat (cellD mem (cX 1)).d, w64_add] at l₂
  unfold lim at l₁ l₂ ff
  rw [w64_toNat (by omega)] at l₂
  rw [← dg] at q5 n5 tx
  rw [o.b5] at q5 n5
  have st : step (around_ H Q T (cellD mem cMe)) T (cellD mem cAt).b.toNat s (.mail l) = some { s with inbox := s.inbox ++ [l] } :=
    ite_eq_left ⟨least, by show (ws.map _).length ≤ _; rw [List.length_map]; exact len, room, wb⟩
  refine ⟨.mail l, _, ⟨st, ?_, ⟨b.parts.mind, b.parts.memory, b.parts.inbox.append lin q5, b.parts.cut, b.parts.dues, b.parts.next, b.parts.assets⟩, ?_, ?_, ⟨hi_wide _, (cellD mem cArg).c, ?_⟩⟩⟩
  · refine ⟨(k 0 (by decide)).trans o.b0, n1.trans ?_, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4, n5.trans (letters_append _ _).symm,
      (k 6 (by decide)).trans o.b6, (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
    show (⟨w64 s.inbox.length + 1#64, w64 (fees s.inbox) + _, w64 s.dues.length, w64 0⟩ : Dg) = numD (s.inbox ++ [l]).length (fees (s.inbox ++ [l])) s.dues.length 0
    rw [show (1#64 : Word) = w64 1 from rfl, w64_add, fees_one, List.length_append, word_nat (cellD mem (cX 1)).d, w64_add]
    rfl
  · refine { b.fits with fees := by rw [fees_one]; exact l₂, inbox := fun x m => ?_ }
    rcases List.mem_append.1 m with m | m
    · exact b.fits.inbox x m
    · rw [List.mem_singleton.1 m]
      refine ⟨l₁, fun w mw => ?_⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 mw
      exact x.isLt
  · rw [gain]; exact (word_nat _).trans (ofInt_nat _).symm
  · rw [show nar l.sender = cellD mem (cX 0) from nar_wide _]; exact tx

/-- The cut that is under way, by its cells. -/
theorem cut_opened (b : Before H Q mem T s) {last : Dg} (q : ChainIn H Q Dg.zero (cutCells mem last)) (e : chain H (cutCells mem last) = oldD mem 6) :
    ∃ c, s.cut = some c ∧ CutIn H Q c ∧ FitsCut c ∧ cutCells mem last = c.blocks H := by
  rw [b.old.b6] at e
  cases hc : s.cut with
  | none => rw [hc] at e; exact absurd e (chain_ne_zero b.nb q (by simp [cutCells]))
  | some c =>
    rw [hc] at e
    have ci := b.parts.cut c hc
    exact ⟨c, rfl, ci, b.fits.cut c hc, chain_eq b.nb q ci.whole e⟩

theorem bool_word {x : Bool} : (w64 x.toNat ≠ 0#64) ↔ x = true := by cases x <;> decide

theorem pass_moves (b : Before H Q mem T s) (h : passC H Q mem) : ∃ m t, Moved H Q mem T s m t := by
  obtain ⟨l₀, gain, q, e, late, l₁, l₂, n0, n2, n6, keep⟩ := h
  obtain ⟨c, hc, ci, fc, bl⟩ := cut_opened b q e
  have o := b.old
  have k : ∀ i ∈ [1, 3, 4, 5, 7, 8, 9], newD mem i = oldD mem i := keep
  simp only [cutCells, Cut.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨c0, _⟩ := bl
  have f1 := fc.slot; have f2 := fc.reward; have f3 := b.fits.treasury; have f4 := b.fits.episode; have f5 := b.ft.lapse
  unfold lim at f1 f2 f3 f4 l₁ l₂
  rw [c0, b.terms.b1] at late
  change (w64 c.slot + w64 T.lapse).toNat < _ at late
  rw [w64_add, w64_toNat (by omega)] at late
  rw [c0, o.b0] at l₁ n0
  change (w64 s.treasury + w64 c.reward).toNat < _ at l₁
  rw [w64_add, w64_toNat (by omega)] at l₁
  rw [o.b0] at l₂
  change (w64 s.episode + w64 1).toNat < _ at l₂
  rw [w64_add, w64_toNat (by omega)] at l₂
  have st : step (around_ H Q T (cellD mem cMe)) T (cellD mem cAt).b.toNat s .pass = some (s.passed c) := (withheld_draw_never_blocks hc late).1
  have wk : ∀ n, (s.passed c).wakeAt = some n → n < word64 := by
    intro n hn
    unfold Agent.passed at hn
    dsimp only at hn
    split at hn
    · cases hn
    · exact b.fits.wake n hn
  refine ⟨.pass, _, ⟨st, ?_, ⟨b.parts.mind, b.parts.memory, b.parts.inbox, fun _ h => (nomatch h), b.parts.dues, b.parts.next, b.parts.assets⟩, ?_, gain, trivial⟩⟩
  · refine ⟨n0.trans ?_, (k 1 (by decide)).trans o.b1, n2.trans ?_, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4, (k 5 (by decide)).trans o.b5, n6,
      (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
    · show (⟨w64 s.treasury + w64 c.reward, _, _, w64 s.episode + w64 1⟩ : Dg) = numD (s.treasury + c.reward) s.epoch s.spent (s.episode + 1)
      rw [w64_add, w64_add]; rfl
    · rw [c0, o.b2]
      show (if w64 c.woke.toNat ≠ 0#64 then _ else _) = wakeD (if c.woke then none else s.wakeAt)
      by_cases w : c.woke = true
      · rw [ite_eq_left (bool_word.2 w), w]; rfl
      · rw [ite_eq_right (fun h => w (bool_word.1 h)), ite_eq_right w]
  · exact { b.fits with treasury := l₁, episode := l₂, wake := wk, cut := fun _ h => (nomatch h) }

theorem div_of {q e x : Nat} (h₁ : q * e ≤ x) (h₂ : x - q * e < e) : x / e = q :=
  Nat.div_eq_of_lt_le h₁ (by rw [Nat.succ_mul]; omega)

theorem cut_moves (b : Before H Q mem T s) (h : cutC H Q mem) : ∃ m t, Moved H Q mem T s m t := by
  obtain ⟨l₀, inB, gain, o6, o9, ⟨e₁, e₂⟩, own_, qc, n6, n0, n1, n5, keep⟩ := h
  have o := b.old
  have ft := b.ft
  have wb : T.withinBeacon (cellD mem cAt).b.toNat := by
    right
    rw [b.terms.b2] at inB
    have hd : (numD T.delay T.depth 0 0).b.toNat = T.depth := numD_b (by have := ft.depth.2; omega)
    rw [pow2W_toNat (by rw [hd]; exact ft.depth.2), hd] at inB
    unfold lim at l₀
    rw [word_nat (cellD mem cAt).b, show (1#64 : Word) = w64 1 from rfl, w64_add, w64_toNat (by omega)] at inB
    exact inB
  have fs := b.fits
  have k : ∀ i ∈ [2, 3, 4, 7, 8, 9], newD mem i = oldD mem i := keep
  -- No cut is under way, and there are no other assets.
  have none_ : s.cut = none := by
    rw [o.b6] at o6
    cases hc : s.cut with
    | none => rfl
    | some c => rw [hc] at o6; exact absurd o6 (chain_ne_zero b.nb (b.parts.cut c hc).whole (by simp [Cut.blocks]))
  rw [o.b9] at o9
  obtain ⟨vs, ds⟩ := no_assets b.nb b.parts.assets o9
  have r1 := ft.room; have f1 := fs.treasury; have f2 := ft.bounty; have f3 := ft.cap; have f4 := b.good.cap; have f5 := ft.reserve; have f6 := fs.fees; have f7 := b.good.inbox; have f8 := b.good.dues
  unfold lim at l₀ f1 f2 f3 f5 f6
  have oa : (oldD mem 1).a = w64 s.inbox.length := by rw [o.b1]; rfl
  have ob : (oldD mem 1).b = w64 (fees s.inbox) := by rw [o.b1]; rfl
  have oc : (oldD mem 1).c = w64 s.dues.length := by rw [o.b1]; rfl
  have od : (oldD mem 1).d = w64 0 := by rw [o.b1]; rfl
  have za : (oldD mem 0).a = w64 s.treasury := by rw [o.b0]; rfl
  have zb : (oldD mem 0).b = w64 s.epoch := by rw [o.b0]; rfl
  have zc : (oldD mem 0).c = w64 s.spent := by rw [o.b0]; rfl
  have zd : (oldD mem 0).d = w64 s.episode := by rw [o.b0]; rfl
  have t0b : (termD mem 0).b = w64 T.reserve := by rw [b.terms.b0]; rfl
  have t0c : (termD mem 0).c = w64 T.epochCap := by rw [b.terms.b0]; rfl
  have t0d : (termD mem 0).d = w64 T.epochSlots := by rw [b.terms.b0]; rfl
  have t1a : (termD mem 1).a = w64 T.bounty := by rw [b.terms.b1]; rfl
  have t1b : (termD mem 1).b = w64 T.room := by rw [b.terms.b1]; rfl
  rw [t0d, w64_toNat ft.epoch] at e₁ e₂
  have q := div_of e₁ e₂
  generalize hslot : (cellD mem cAt).b.toNat = slot at *
  have slotW : (cellD mem cAt).b = w64 slot := by rw [← hslot, w64_of_toNat]
  have epochW : (newD mem 0).b = w64 (slot / T.epochSlots) := by rw [q, w64_of_toNat]
  -- The numbers.
  have used_ : (if (newD mem 0).b = (oldD mem 0).b then (oldD mem 0).c else 0#64) = w64 (s.used T slot) := by
    unfold Agent.used
    rw [epochW, zb, zc]
    have small : slot / T.epochSlots < word64 := by have := Nat.div_le_self slot T.epochSlots; omega
    by_cases p : slot / T.epochSlots = s.epoch
    · rw [ite_eq_left (by rw [p]), ite_eq_left p]
    · rw [ite_eq_right (fun h => p (w64_inj small fs.epoch h)), ite_eq_right p]; rfl
  have usedLe : s.used T slot ≤ T.epochCap := b.good.used slot
  have due_ : ((oldD mem 2).a ≠ 0#64 ∧ (oldD mem 2).b.toNat ≤ slot) ↔ s.due slot = true := by
    rw [o.b2]
    unfold Agent.due
    cases w : s.wakeAt with
    | none => simp [wakeD, Dg.zero]
    | some n =>
      simp only [wakeD, Option.map_some, Option.getD_some, decide_eq_true_eq]
      rw [numD_b (fs.wake n w)]
      exact ⟨fun h => h.2, fun h => ⟨by show w64 1 ≠ 0#64; decide, h⟩⟩
  have hasW : (w64 s.inbox.length ≠ 0#64) ↔ s.inbox ≠ [] := by
    rw [Ne, w64_eq_zero (by omega), List.length_eq_zero_iff]
  have placesW : (if (termD mem 1).b.toNat < (oldD mem 1).c.toNat then 0#64 else (termD mem 1).b - (oldD mem 1).c) = w64 (T.room - s.dues.length) := by
    rw [t1b, oc, w64_toNat (by omega), w64_toNat (by omega), ite_eq_right (by omega), w64_sub f8 (by omega)]
  have reset : resetVaultEpoch (slot / T.epochSlots == s.epoch) s.assetVaults = [] := by rw [vs]; unfold resetVaultEpoch; split <;> rfl
  have after : ∀ (t : Agent Reflex) (c : Cut) (own : Nat), own ≤ s.treasury → s.used T slot + own ≤ T.epochCap →
      t = { s with inbox := [], treasury := s.treasury - own, epoch := slot / T.epochSlots, spent := s.used T slot + own, assetVaults := [], cut := some c } →
      (if (oldD mem 1).a ≠ 0#64 then 0#64 else (termD mem 1).a) = w64 own →
      c = ⟨slot, s.inbox, s.due slot, if s.inbox ≠ [] then fees s.inbox else T.bounty, s.treasury - own, T.room - s.dues.length, [], [], T.room⟩ → (s.inbox ≠ [] ∨ s.due slot = true) →
      step (around_ H Q T (cellD mem cMe)) T slot s .cut = some t → ∃ m t, Moved H Q mem T s m t := by
    intro t c own le cap ht hown hcut some_ st
    have cb : c.blocks H = [⟨w64 slot, w64 (s.due slot).toNat, w64 (if s.inbox ≠ [] then fees s.inbox else T.bounty), w64 (s.treasury - own)⟩, ⟨w64 (T.room - s.dues.length), w64 T.room, 0#64, 0#64⟩,
        lettersD H s.inbox, Dg.zero] := by rw [hcut]; rfl
    have cells : [(⟨(cellD mem cAt).b, if (oldD mem 2).a ≠ 0#64 ∧ (oldD mem 2).b.toNat ≤ slot then 1#64 else 0#64, if (oldD mem 1).a ≠ 0#64 then (oldD mem 1).b else (termD mem 1).a,
        (oldD mem 0).a - if (oldD mem 1).a ≠ 0#64 then 0#64 else (termD mem 1).a⟩ : Dg),
        ⟨if (termD mem 1).b.toNat < (oldD mem 1).c.toNat then 0#64 else (termD mem 1).b - (oldD mem 1).c, (termD mem 1).b, 0#64, 0#64⟩, oldD mem 5, Dg.zero] = c.blocks H := by
      rw [cb, hown, placesW, slotW, za, w64_sub le (lt_word fs.treasury), t1b, o.b5]
      congr 2
      · by_cases d : s.due slot = true
        · rw [ite_eq_left (due_.2 d), d]; rfl
        · rw [ite_eq_right (fun h => d (due_.1 h)), Bool.eq_false_iff.2 d]; rfl
      · rw [oa, ob, t1a]
        by_cases p : s.inbox ≠ []
        · rw [ite_eq_left (hasW.2 p), ite_eq_left p]
        · rw [ite_eq_right (fun h => p (hasW.1 h)), ite_eq_right p]
    rw [cells] at qc n6
    have cin : CutIn H Q c := by
      rw [hcut] at qc ⊢
      exact ⟨b.parts.inbox, trivial, trivial, fun h => absurd ⟨rfl, rfl⟩ h, qc⟩
    have rew : (if s.inbox ≠ [] then fees s.inbox else T.bounty) < lim := by unfold lim; split <;> omega
    refine ⟨.cut, t, ⟨by rw [hslot]; exact st, ?_, ?_, ?_, gain, trivial⟩⟩
    · rw [ht]
      refine ⟨n0.trans ?_, n1.trans ?_, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4, n5, n6, (k 7 (by decide)).trans o.b7, (k 8 (by decide)).trans o.b8,
        (k 9 (by decide)).trans (by rw [o.b9, vs])⟩
      · rw [hown, used_, za, w64_sub le (lt_word fs.treasury), w64_add, zd, epochW]; rfl
      · rw [oc, od]; rfl
    · rw [ht]
      exact ⟨b.parts.mind, b.parts.memory, ⟨fun _ h => (nomatch h), trivial⟩, fun x h => by cases h; exact cin, b.parts.dues, b.parts.next, by
        have a := b.parts.assets; rw [vs] at a; exact a⟩
    · rw [ht]
      refine { fs with treasury := by unfold lim; dsimp only; omega, epoch := by have := Nat.div_le_self slot T.epochSlots; dsimp only; omega, fees := (by decide : fees ([] : List Letter) < lim)
                       inbox := fun _ h => (nomatch h), cut := fun x h => ?_ }
      obtain rfl := Option.some.inj h
      rw [hcut]
      exact ⟨l₀, rew, some_, fs.inbox⟩
  -- With letters, and with none.
  by_cases p : s.inbox ≠ []
  · refine after _ _ 0 (Nat.zero_le _) (by omega) rfl (by rw [oa, ite_eq_left (hasW.2 p)]; rfl) rfl (.inl p) ?_
    show s.cutOff T slot = _
    unfold Agent.cutOff
    simp only [none_, Option.isSome_none, Bool.false_eq_true, wb, not_true_eq_false, or_self, ite_false, reset, ds, List.length_nil, Nat.sub_zero, List.map_nil, Nat.add_zero]
    rw [ite_eq_left p, ite_eq_left p]
  · have ow : (oldD mem 1).a = 0#64 := by rw [oa]; exact Classical.byContradiction fun h => p (hasW.1 h)
    obtain ⟨d, some_, g₁, g₂, g₃⟩ := own_ ow
    have d := due_.1 d
    rw [ite_eq_right (not_not_intro ow), t1a] at g₁ g₂ g₃
    rw [t1a, Ne, w64_eq_zero (lt_word ft.bounty)] at some_
    rw [za, w64_toNat (lt_word ft.bounty), w64_toNat (lt_word fs.treasury)] at g₁
    rw [used_, w64_add, t0c, w64_toNat (by omega), w64_toNat (lt_word ft.cap)] at g₂
    rw [za, w64_sub g₁ (lt_word fs.treasury), t0b, w64_toNat (lt_word ft.reserve), w64_toNat (by omega)] at g₃
    refine after _ _ T.bounty g₁ g₂ rfl (by rw [ite_eq_right (not_not_intro ow), t1a]) rfl (.inr d) ?_
    show s.cutOff T slot = _
    unfold Agent.cutOff
    have em : s.inbox = [] := Classical.not_not.1 p
    simp only [none_, Option.isSome_none, Bool.false_eq_true, wb, not_true_eq_false, or_self, ite_false, reset, ds, List.length_nil, Nat.sub_zero, List.map_nil]
    rw [ite_eq_right p, ite_eq_left ⟨d, by omega, g₂, g₁, g₃⟩, ite_eq_right p, em, d]

theorem erase_map {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => congrArg _ (erase_map f l i)

/-- A payment that waits, by its cells, and the payments without it. -/
theorem due_opened (b : Before H Q mem T s) (q : ChainIn H Q Dg.zero (dueCells mem)) (w : Without H Q mem (chain H (dueCells mem))) :
    ∃ i d, s.dues[i]? = some d ∧ DueIn H Q d ∧ FitsDue d ∧ dueCells mem = d.blocks H ∧ newD mem 7 = duesD H (s.dues.eraseIdx i) ∧ DuesIn H Q (s.dues.eraseIdx i) ∧
      newD mem 1 = numD s.inbox.length (fees s.inbox) (s.dues.eraseIdx i).length 0 := by
  obtain ⟨⟨xs, q₁, e₁, q₂, e₂, at_⟩, n1⟩ := w
  rw [b.old.b7] at e₁
  have same := chain_eq b.nb q₁ b.parts.dues.whole e₁
  rw [same, List.getElem?_map] at at_
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 at_
  have m := List.mem_of_getElem? hd
  have din := b.parts.dues.each d m
  rw [same, erase_map] at q₂ e₂
  have lt := (List.getElem?_eq_some_iff.1 hd).1
  refine ⟨_, d, hd, din, b.fits.dues d m, chain_eq b.nb q din.whole e.symm, e₂.symm, ⟨fun x h => b.parts.dues.each x (List.mem_of_mem_eraseIdx h), q₂⟩, n1.trans ?_⟩
  rw [b.old.b1, List.length_eraseIdx_of_lt lt]
  have r := b.good.dues; have r' := b.ft.room
  show (⟨_, _, w64 s.dues.length - w64 1, _⟩ : Dg) = _
  rw [w64_sub (by omega) (by omega)]; rfl

theorem lapse_moves (b : Before H Q mem T s) (h : lapseC H Q mem) : ∃ m t, Moved H Q mem T s m t := by
  obtain ⟨q, w, gain, late, l₁, n0, keep⟩ := h
  obtain ⟨i, d, hd, din, fd, bl, n7, i7, n1⟩ := due_opened b q w
  have o := b.old
  have k : ∀ i ∈ [2, 3, 4, 5, 6, 8, 9], newD mem i = oldD mem i := keep
  simp only [dueCells, Due.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨x0, _⟩ := bl
  have f1 := fd.lamports; have f3 := b.fits.treasury
  unfold lim at f1 f3 l₁
  rw [x0, numD_c fd.last] at late
  rw [x0, o.b0] at l₁ n0
  change (w64 s.treasury + w64 d.lamports).toNat < _ at l₁
  rw [w64_add, w64_toNat (by omega)] at l₁
  have st : step (around_ H Q T (cellD mem cMe)) T (cellD mem cAt).b.toNat s (.lapse i) = some { s with dues := s.dues.eraseIdx i, treasury := s.treasury + d.lamports } := by
    show (s.dues[i]?).bind _ = _
    rw [hd]; exact ite_eq_left late
  refine ⟨.lapse i, _, ⟨st, ?_, ⟨b.parts.mind, b.parts.memory, b.parts.inbox, b.parts.cut, i7, b.parts.next, b.parts.assets⟩, ?_, gain, trivial⟩⟩
  · refine ⟨n0.trans ?_, n1, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4, (k 5 (by decide)).trans o.b5, (k 6 (by decide)).trans o.b6, n7,
      (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
    show (⟨w64 s.treasury + w64 d.lamports, _, _, _⟩ : Dg) = _
    rw [w64_add]; rfl
  · exact { b.fits with treasury := l₁, dues := fun x m => b.fits.dues x (List.mem_of_mem_eraseIdx m) }

theorem collect_moves (b : Before H Q mem T s) (h : collectC H Q mem) : ∃ m t, Moved H Q mem T s m t := by
  obtain ⟨q, w, gain, narrow, kind, here, above, letter, keep⟩ := h
  obtain ⟨i, d, hd, din, fd, bl, n7, i7, n1⟩ := due_opened b q w
  have o := b.old
  have k : ∀ i ∈ [0, 2, 3, 4, 5, 6, 8, 9], newD mem i = oldD mem i := keep
  simp only [dueCells, Due.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨x0, x1, x2, x3⟩ := bl
  have hz : hi d.to = Dg.zero := x2.symm.trans narrow
  rw [x0] at gain kind here above letter
  rw [x1] at here above letter
  rw [x3] at letter
  have noAsk : d.ask.isSome = false := by
    unfold Due.ask
    cases hw : d.way with
    | call a => rw [hw] at kind; exact absurd kind (by decide : ¬ (w64 3).toNat ≤ 2)
    | _ => rfl
  have st : step (around_ H Q T (cellD mem cMe)) T (cellD mem cAt).b.toNat s (.collect i) = some { s with dues := s.dues.eraseIdx i } := by
    show (s.dues[i]?).bind _ = _
    rw [hd]
    show (if d.ask.isSome = true then none else _) = _
    rw [noAsk]; rfl
  refine ⟨.collect i, _, ⟨st, ?_, ⟨b.parts.mind, b.parts.memory, b.parts.inbox, b.parts.cut, i7, b.parts.next, b.parts.assets⟩, ?_, ?_, ?_⟩⟩
  · exact ⟨(k 0 (by decide)).trans o.b0, n1, (k 2 (by decide)).trans o.b2, (k 3 (by decide)).trans o.b3, (k 4 (by decide)).trans o.b4, (k 5 (by decide)).trans o.b5, (k 6 (by decide)).trans o.b6, n7,
      (k 8 (by decide)).trans o.b8, (k 9 (by decide)).trans o.b9⟩
  · exact { b.fits with dues := fun x m => b.fits.dues x (List.mem_of_mem_eraseIdx m) }
  · rw [gain]
    show 0#64 - w64 d.lamports = BitVec.ofInt 64 (-((((s.dues[i]?).map (·.lamports)).getD 0 : Nat) : Int))
    rw [hd]; exact (ofInt_neg _).symm
  · intro d' hd'
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    refine ⟨hz, ?_⟩
    cases hw : d.way with
    | here => rw [hw] at here; exact here rfl
    | above => rw [hw] at above; exact above rfl
    | call a => rw [hw] at kind; exact absurd kind (by decide : ¬ (w64 3).toNat ≤ 2)
    | letter ws =>
      rw [hw] at letter
      refine ⟨(cellD mem cArg).d, (letter rfl).trans ?_⟩
      have bl : Letter.blocks H ⟨wide (cellD mem cMe), ws, d.lamports⟩ = [cellD mem cMe, ⟨0#64, 0#64, 0#64, w64 d.lamports⟩, wordsD H ws] := by
        unfold Letter.blocks hiN
        rw [show nar (wide (cellD mem cMe)) = _ from nar_wide _, show hi (wide (cellD mem cMe)) = _ from hi_wide _]
        rfl
      unfold Letter.dg
      rw [bl]
      rfl

/-- The mind that the rules' lanes read is a reflex. -/
theorem is_reflex (nb : ¬ Book.Broken H Q) {m : Mind Reflex} (im : MindIn H Q m) {A : Around} {t : Thing} {lf lh : Dg} {Is : Deed → Prop} {a b : Dg} {x y : St}
    (h : Rules H Q A t lf lh Is (m.dg H) a b x y) (tag : Q Dg.zero reflexTag) : ∃ r, m = .reflex r := by
  cases m with
  | reflex r => exact ⟨r, rfl⟩
  | vk d =>
    obtain ⟨rs, _, q, e, _⟩ := h
    have := chain_eq nb im (m := reflexTag :: rs.map fun (r : RuleW) => chain H [r.head, r.does]) ⟨tag, q⟩ e.symm
    simp only [List.cons.injEq] at this
    exact absurd this.1 (by decide)

theorem crank_moves (b : Before H Q mem T s) (h : crankC H Q mem (T.dg H)) :
    ∃ c d t, s.cut = some c ∧ T.Draws H Q (c.slot + 1) d ∧ Moved H Q mem T s (.crank none) t := by
  obtain ⟨tag, l₀, t4, t5, o9, q, e, early, late, ⟨rs, xs, ne, qr, er, qx, ex, op⟩, ⟨ls, m₁, m₂, s₁, s₂, n, hn, qL, eL, run, wake, idle, n4, n7, n2, n8, n0, n1⟩, l₂, n6, gain, keep⟩ := h
  obtain ⟨c, hc, ci, fc, bl⟩ := cut_opened b q e
  have o := b.old
  have nb := b.nb
  have ft := b.ft
  have fs := b.fits
  have k : ∀ i ∈ [3, 5, 9], newD mem i = oldD mem i := keep
  simp only [cutCells, Cut.blocks, List.cons.injEq, and_true] at bl
  obtain ⟨c0, c1, c2, c3⟩ := bl
  rw [b.terms.b4] at t4
  rw [b.terms.b5] at t5
  have pl := plain_of nb b.termsIn t4 t5
  rw [o.b9] at o9
  have na := no_assets nb b.parts.assets o9
  have f1 := fc.slot; have f2 := fc.reward; have f3 := fs.treasury; have f4 := fs.episode; have f5 := ft.lapse; have f6 := b.good.cap; have f7 := ft.cap; have f8 := ft.room; have f9 := b.good.dues
  obtain ⟨g1, g2⟩ := b.good.cut c hc
  unfold lim at f1 f2 f3 f4 f7 l₂
  -- The time.
  rw [c0] at early late
  change (w64 c.slot + w64 2).toNat ≤ _ at early
  rw [w64_add, w64_toNat (by omega)] at early
  rw [b.terms.b1] at late
  change _ ≤ (w64 c.slot + w64 T.lapse).toNat at late
  rw [w64_add, w64_toNat (by omega)] at late
  -- The draw.
  have dr : T.Draws H Q (c.slot + 1) (wide (cellD mem cDraw)) := by
    rw [b.terms.b3] at er
    have rr := chain_eq nb qr b.termsIn.roots er
    rw [c0, b.terms.b2, numD_b (by have := ft.depth.2; omega)] at op
    change OpensFrom H Q T.depth (w64 c.slot + w64 1).toNat 0 rs xs at op
    rw [w64_add, w64_toNat (by omega), rr] at op
    refine ⟨fun h => ne (by rw [rr, h]; rfl), xs, op, qx, by rw [ex]⟩
  -- The seed.
  let seed := seedD H (cellD mem cMe) (T.dg H) (s.asks c) (cellD mem cDraw)
  have seed_ : chain H (seedCells mem (T.dg H)) = seed := by
    unfold seedCells
    rw [o.b0, o.b3, o.b4, o.b6, hc]
    rfl
  rw [seed_] at run wake
  have A : aroundM mem = around T s c := by unfold aroundM around; rw [b.terms.b0, b.terms.b1, b.terms.b2, o.b0, c0]
  rw [A, o.b3, o.b4] at run
  rw [A, o.b3] at wake
  -- What it begins with.
  let e₀ := Ep.start s c
  have ok : EpOk H Q e₀ := by
    refine ⟨by show s.spent < lim; unfold lim; omega, by show c.budget < lim; unfold lim; omega, by show c.places < word64; omega, b.parts.dues, fs.dues, fun n h => ?_, b.parts.next⟩
    change (if c.woke then none else s.wakeAt) = some n at h
    split at h
    · cases h
    · exact fs.wake n h
  have first : (⟨⟨(oldD mem 0).c, (cellD mem (cX 0)).d, (cellD mem (cX 1)).a, 0#64⟩, oldD mem 7, if (cellD mem (cX 0)).b ≠ 0#64 then Dg.zero else oldD mem 2, oldD mem 8⟩ : St) = e₀.enc H := by
    rw [o.b0, c0, c1, o.b7, o.b2, o.b8]
    unfold Ep.enc
    refine St.ext rfl rfl ?_ rfl
    show (if w64 c.woke.toNat ≠ 0#64 then _ else _) = wakeD (if c.woke then none else s.wakeAt)
    by_cases w : c.woke = true
    · rw [ite_eq_left (bool_word.2 w), w]; rfl
    · rw [ite_eq_right (fun h => w (bool_word.1 h)), ite_eq_right w]
  rw [first] at run
  have cw : (cellD mem (cX 0)).b = w64 c.woke.toNat := by rw [c0]; rfl
  rw [cw] at wake idle
  rw [c2] at eL
  have same := chain_eq nb ci.letters.whole qL eL.symm
  -- It has a reflex.
  obtain ⟨r, hr⟩ : ∃ r, s.mind = .reflex r := by
    rcases fc.some_ with p | w
    · cases ls with
      | nil => exact absurd (List.map_eq_nil_iff.1 same) p
      | cons x ls => obtain ⟨_, _, _, _, _, h, _⟩ := run; exact is_reflex nb b.parts.mind h tag
    · obtain ⟨_, _, _, h⟩ := wake (bool_word.2 w); exact is_reflex nb b.parts.mind h tag
  have im := b.parts.mind
  rw [hr] at run wake im
  have fr := fs.mind r hr
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := letters_enc nb ft fc.slot fr im (i := 0) (x := (s.memory, e₀)) fc.letters ci.letters.each same ⟨fs.memory, b.parts.memory, ok⟩ run
  generalize hy : meetAll H T c.slot s.episode r (wide seed) ((c.letters.map some).zipIdx 0) (s.memory, e₀) = y at h₁ h₂ h₃ h₄
  -- And the wakeup.
  have len : ls.length = c.letters.length := by have := congrArg List.length same; simpa using this.symm
  have all : ∃ z, meetAll H T c.slot s.episode r (wide seed) c.met (s.memory, e₀) = z ∧ m₂ = wordsD H z.1 ∧ s₂ = z.2.enc H ∧ (∀ m ∈ z.1, m < word64) ∧ WordsIn H Q z.1 ∧ EpOk H Q z.2 ∧ z.1.length = s.memory.length := by
    unfold Cut.met
    rw [List.zipIdx_append, meetAll_append, hy, List.length_map, Nat.zero_add]
    by_cases w : c.woke = true
    · obtain ⟨lf, lh, words, rl⟩ := wake (bool_word.2 w)
      rw [h₁, h₂] at rl
      have it : IsThing ⟨false, 0#64, luckW H seed n⟩ none (draw H (wide seed) c.letters.length) := ⟨rfl, rfl, by rw [hn, len]; exact luck_draw seed _⟩
      obtain ⟨k₁, k₂, k₃, k₄⟩ := rules_enc nb ft fc.slot (l := none) (fun _ h => (nomatch h)) (fun _ h => (nomatch h)) (amounts_enc nb (fun _ h => (nomatch h))) it fr im h₃ rl
      rw [ite_eq_left w]
      exact ⟨_, rfl, k₁, k₂, k₃.fits, k₃.words, k₃.ep, by rw [← h₄]; exact (k₃.len.symm.trans k₄)⟩
    · obtain ⟨rfl, rfl⟩ := idle (Classical.byContradiction fun h => w (bool_word.1 h))
      rw [ite_eq_right w]
      exact ⟨_, rfl, h₁, h₂, h₃.1, h₃.2.1, h₃.2.2, h₄⟩
  obtain ⟨z, hz, zm, zs, z₁, z₂, z₃, z₄⟩ := all
  rw [meetAll_eq] at hz
  -- The agent after it.
  let th := Reflex.think H r (s.asks c) (wide seed)
  have thm : th.memory = z.1 := by rw [← hz]; rfl
  have the : th.acts.foldl (Ep.act T c.slot s.episode) (Ep.start s c) = z.2 := by rw [← hz]; rfl
  obtain ⟨fin, p₁, p₂, p₃, p₄⟩ := finish_eq pl s c th
  simp only [the, thm] at fin p₁ p₂ p₃ p₄
  have short : z.1.take T.words = z.1 := List.take_of_length_le (by rw [z₄]; exact fs.short)
  rw [short] at fin
  have st : step (around_ H Q T (cellD mem cMe)) T (cellD mem cAt).b.toNat s (.crank none) = some (s.finish T c (outcome T (s.asks c) th)) := by
    have cr := crank_never_waits_for_anybody (H := around_ H Q T (cellD mem cMe)) (T := T) hr hc (drawOf_eq nb dr) early late
    rw [cr]
    have : (around_ H Q T (cellD mem cMe)).seed (s.asks c) (wide (cellD mem cDraw)) = wide seed := by
      show wide (seedD H (nar (wide (cellD mem cMe))) (T.dg H) (s.asks c) (nar (wide (cellD mem cDraw)))) = _
      rw [nar_wide, nar_wide]
    rw [this]; rfl
  rw [fin] at st
  have e1 := z₃.spent; have e2 := z₃.places
  unfold lim at e1
  rw [zs] at n0 n1 n2 n7 n8
  refine ⟨c, _, _, hc, dr, ⟨st, ?_, ⟨b.parts.mind, z₂, b.parts.inbox, fun _ h => (nomatch h), z₃.duesIn, z₃.next, b.parts.assets⟩, ?_, ?_, trivial⟩⟩
  · refine ⟨n0.trans ?_, n1.trans ?_, n2, (k 3 (by decide)).trans o.b3, n4.trans zm, (k 5 (by decide)).trans o.b5, n6, n7, n8, (k 9 (by decide)).trans o.b9⟩
    · rw [o.b0]
      show (⟨w64 s.treasury - (w64 z.2.spent - w64 s.spent), w64 s.epoch, w64 z.2.spent, w64 s.episode + w64 1⟩ : Dg) = numD _ _ _ _
      rw [w64_sub p₃ (by omega), w64_sub (by omega) (by omega), w64_add]; rfl
    · rw [o.b1, c1]
      show (⟨w64 s.inbox.length, w64 (fees s.inbox), w64 s.dues.length + (w64 c.places - w64 z.2.places), w64 0⟩ : Dg) = numD _ _ _ _
      rw [w64_sub p₄ (by omega), w64_add, show s.dues.length + (c.places - z.2.places) = z.2.dues.length by omega]; rfl
  · refine { fs with treasury := by unfold lim; dsimp only; omega, episode := ?_, wake := z₃.wake, memory := z₁, short := by dsimp only; rw [z₄]; exact fs.short, cut := fun _ h => (nomatch h), dues := z₃.dues }
    rw [o.b0] at l₂
    change (w64 s.episode + w64 1).toNat < _ at l₂
    rw [w64_add, w64_toNat (by omega)] at l₂
    exact l₂
  · rw [gain, c0]
    show 0#64 - w64 c.reward = BitVec.ofInt 64 (-(((s.cut.map (·.reward)).getD 0 : Nat) : Int))
    rw [hc]; exact (ofInt_neg _).symm

#assert_std_axioms drawOf_eq fund_moves mail_moves pass_moves cut_moves lapse_moves collect_moves crank_moves

end PanZk.Zkvm.SolanaSquared.Sovereign.Book

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Dispatch
import SolanaLift.Vault.Trace
import PanZk.Zkvm.SolanaSquaredBook.Boundary

/-!
# What ends a vault, and what that writes

`Held`: a vault's account is the port of `PanZk.Zkvm.SolanaSquaredBook.Boundary`, whose solvency and liveness are proved there. The port keeps every entry ever made; the account keeps their
number and sums, and each entry is a record of its own (`IsEntry`).

* `freeze_acts`: a freeze that goes through is the model's (`Moves.windOut`): the vault's one byte is written, and nothing else outside the heap.
* `reclaim_acts`: an entry given back is the model's (`Moves.reclaim`): its lamports go from the vault to whom the record names, once.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## The vault's account as a port -/

/-- The word at `o` of the data of the account at `a`. -/
def dw (g : GuestMem) (a o : Nat) : Option UInt64 := wd g (a + (aData + o))

/-- Four words as a digest. -/
def dg4 (x : Nat → UInt64) : Dg := ⟨(x 0).toBitVec, (x 1).toBitVec, (x 2).toBitVec, (x 3).toBitVec⟩

/-- The lamports of the entries given back. -/
def gaveBack (v : Vault) : Nat := gone v.untaken v.inbox v.reclaimed

/-- The account at `a` is the port `P`, with `rent` lamports beside what the port has. -/
structure Held (P : Port) (rent : Nat) (g : GuestMem) (a : Nat) : Prop where
  frozen : g.load .b1 (.ofNat (a + (aData + vFrozen))) = some (if P.v.frozen then 1 else 0)
  made : ∃ x, dw g a vDeposits = some x ∧ x.toNat = P.v.deposits.length
  sum : ∃ x, dw g a vDeposited = some x ∧ x.toNat = amt P.v.deposits
  inbox : ∃ x, dw g a vInbox = some x ∧ x.toNat = P.v.inbox
  taken : ∃ x, dw g a vTaken = some x ∧ x.toNat = P.v.taken
  exited : ∃ x, dw g a vExited = some x ∧ x.toNat = amt P.v.exits
  reclaimed : ∃ x, dw g a vReclaimed = some x ∧ x.toNat = gaveBack P.v
  escaped : ∃ x, dw g a vEscaped = some x ∧ x.toNat = P.v.left
  settled : ∃ x, dw g a vSettled = some x ∧ x.toNat = P.v.settledAt
  lease : ∃ x, dw g a Life.vLease = some x ∧ x.toNat = P.v.lease
  wind : ∃ x, dw g a vWindSlots = some x ∧ x.toNat = P.v.wind
  window : ∃ x, dw g a vWindow = some x ∧ x.toNat = P.window
  gap : ∃ x, dw g a vGap = some x ∧ x.toNat = P.gap
  /-- The first slot that the next entry can be counted from. -/
  next : ∃ x, dw g a vNext = some x ∧ ∀ now, P.counts now = max now x.toNat
  root : ∃ x : Nat → UInt64, (∀ i, i < 4 → dw g a (vState + 8 * i) = some (x i)) ∧ dg4 x = P.v.root
  lamports : ∃ x, wd g (a + aLamports) = some x ∧ x.toNat = rent + P.v.lamports

/-- The account at `a` is the record of the port's entry `i`, that was not given back. -/
structure IsEntry (P : Port) (g : GuestMem) (a i : Nat) : Prop where
  is : ∃ x n, P.v.deposits[i]? = some (dg4 x, n) ∧ (∀ j, j < 4 → dw g a (dBack + 8 * j) = some (x j)) ∧ ∃ y, dw g a dAmount = some y ∧ y.toNat = n
  fresh : i ∉ P.v.reclaimed

/-- The slot that the runtime told. -/
def Clock (S : Runtime) (now : Nat) : Prop := ∃ u u' x, S sysClock [.ofNat clockAt] u = some (0, u') ∧ u'.load .b8 (.ofNat clockAt) = some x ∧ x.toNat = now

/-! ## Reading a run -/

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- The state that a run through a handler comes to, when it is one. -/
theorem ran_one (T : Tidy' S) (B : Began g0 g c A L D l) {who : Nat → Nat} (q : Same c A who) {h : Stm} {stops : List Nat} {n m : Nat} {o : After}
    (e : through (regions c who) statements stops n m ⟨start c who, [], [h]⟩ = some [o]) (r : Runs S statements [h] g g') :
    ∃ ε u, ε.base = baseOf A D l ∧ ε.g0 = g ∧ Holds ε (regions c who) o.sym u ∧ (∀ x ∈ o.log, x.holds S ε (regions c who)) ∧ Runs S statements o.rest u g' := by
  obtain ⟨o', ho, ε, u, e1, -, e3, H, k, r⟩ := through_sound T m e (start_holds B.flat B.walked q) (start_long B.walked) (fun _ h => by cases h) r
  cases List.mem_singleton.1 ho
  exact ⟨ε, u, e1, e3, H, k, r⟩

/-- The number of the accounts, that a handler asks first. -/
theorem count_first (B : Began g0 g c A L D l) {r N n d : Nat} {b : Stm} {k : List Stm} (hN : N < 2 ^ 64) (h : (Stm.all (must r (Kit.eq (at_ countAt) (lit N)) :: b :: k)).eval S statements (n + 1) d g = .ok g') :
    c = N := by
  obtain ⟨m, h1, -⟩ := all_ok h
  obtain ⟨x, e1, e2⟩ := eq_held (must_ok h1).1
  rw [at_val, B.walked.count] at e1; cases e1
  have few := B.walked.few
  have e := congrArg UInt64.toNat (Option.some.inj e2)
  rw [lit_toNat hN, lit_toNat (n := c) (by omega)] at e; exact e.symm

theorem base_acct {i : Nat} (hi : i < 32) : baseOf A D l (i + 1) = A i := by
  unfold baseOf rData rProg; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- The word that says which instruction it is, after a run that does not write it. -/
theorem tag_kept {ε : Env} {U : List Nat} {s : Sym} {u : GuestMem} (K : Holds ε U s u) (h0 : 0 ∈ U) (hl : Sym.look .b8 0 (tagAt - heap) s.cells = some (.old .b8 0 (tagAt - heap))) {t : UInt64}
    (h : wd ε.g0 tagAt = some t) : wd u tagAt = some t := by
  have e : ε.at_ 0 (tagAt - heap) = .ofNat tagAt := by
    show UInt64.ofNat (ε.base 0 + (tagAt - heap)) = _; rw [K.lay.heap]; rfl
  have := K.field (w := .b8) h0 (by decide) hl (y := t) (by rw [e]; exact h)
  rw [e] at this
  refine this.trans ?_
  show some ((ε.g0.load .b8 (ε.at_ 0 (tagAt - heap))).getD 0) = _
  rw [e, show ε.g0.load .b8 (.ofNat tagAt) = some t from h]; rfl

theorem same_self (d : ∀ i j, i < c → j < c → i ≠ j → A i ≠ A j) : Same c A id := ⟨fun _ _ => ⟨Nat.le_refl _, rfl, rfl⟩, fun i j hi hj _ _ ne => d i j hi hj ne⟩
end

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg}

/-! ## The freeze -/

namespace Life

def freezeOut : After := only (through (regions 1 id) statements [] 400 20 ⟨start 1 id, [], [freeze]⟩)
theorem freezeOut_is : through (regions 1 id) statements [] 400 20 ⟨start 1 id, [], [freeze]⟩ = some [freezeOut] := by decide +kernel

/-- What the vault's word at `o` was. -/
def was (r o : Nat) : V := .old .b8 r (aData + o)

/-- The words of a port that are as they were. -/
def keeps (s : Sym) (r : Nat) (l : List Nat) : Bool := l.all fun o => Sym.look .b8 r (aData + o) s.cells = some (was r o) && aData + o + 8 ≤ room r
def fields : List Nat := [vDeposits, vDeposited, vInbox, vTaken, vExited, vReclaimed, vEscaped, vSettled, vLease, vWindSlots, vWindow, vGap, vNext, vState, vState + 8, vState + 16, vState + 24]

theorem kept_word {ε : Env} {U : List Nat} {s : Sym} {u : GuestMem} (K : Holds ε U s u) {r : Nat} (hr : r ∈ U) {l : List Nat} (h : keeps s r l = true) {o : Nat} (ho : o ∈ l) {x : UInt64}
    (e : dw ε.g0 (ε.base r) o = some x) : dw u (ε.base r) o = some x := by
  have := List.all_eq_true.mp h o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have f := K.field (w := .b8) hr this.2 this.1 e
  show u.load .b8 (ε.at_ r (aData + o)) = _
  rw [f]; show some ((ε.g0.load .b8 (ε.at_ r (aData + o))).getD 0) = _
  rw [show ε.g0.load .b8 (ε.at_ r (aData + o)) = some x from e]; rfl

/-- **A freeze is the model's**, in the slot the runtime told, and writes the vault's one byte. -/
theorem freeze_acts {S : Runtime} (T : Tidy' S) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (h : freeze.eval S statements (n + 1) d g = .ok g')
    {P : Port} {rent : Nat} (hV : Held P rent g (A 0)) : c = 1 ∧ ∃ now, Clock S now ∧
      Acts H Q N vault now P [] ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩ ∧ Held ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩ rent g' (A 0) ∧
      (∀ x, ¬ (heap ≤ x.toNat ∧ x.toNat < heap + 32768) → x.toNat ≠ A 0 + (aData + vFrozen) → (memOf g').byte x = (memOf g).byte x) ∧ ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
  have c1 : c = 1 := count_first (N := 1) B (by decide) h
  subst c1
  refine ⟨rfl, ?_⟩
  obtain ⟨ε, u, eb, e0, K, log, r⟩ := ran_one T B (same_self (A := A) fun i j hi hj ne => absurd (show i = j by omega) ne) freezeOut_is (Runs.one h)
  rw [show freezeOut.rest = [] from by decide +kernel] at r
  cases r
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have m1 : 1 ∈ regions 1 id := by decide
  have val : ∀ o x, dw g (A 0) o = some x → (was 1 o).val ε = x := fun o x e => by
    show (ε.g0.load .b8 (.ofNat (ε.base 1 + (aData + o)))).getD 0 = x
    rw [b1, e0, show g.load .b8 _ = some x from e]; rfl
  have kw : ∀ o ∈ fields, ∀ x, dw g (A 0) o = some x → dw g' (A 0) o = some x := fun o ho x e => by
    have := kept_word K m1 (l := fields) (by decide +kernel) ho (x := x) (by rw [b1, e0]; exact e)
    rwa [b1] at this
  -- The clock.
  obtain ⟨t, ht⟩ : ∃ t, ε.gave 0 = t := ⟨_, rfl⟩
  have lg := log ⟨sysClock, [.lit (.ofNat clockAt)], (start 1 id).cells, 0, [(0, clockAt - heap), (0, clockAt + 32 - heap)]⟩ (by decide +kernel)
  obtain ⟨w, w', -, hs, k⟩ := lg
  have k0 := k 0 0 (clockAt - heap) rfl
  have at0 : ε.at_ 0 (clockAt - heap) = .ofNat clockAt := by
    show UInt64.ofNat (ε.base 0 + _) = _; rw [eb]; rfl
  rw [at0] at k0
  -- It is over.
  have f1 := K.fact (f := ⟨.le, was 1 vLease, .bin .sub (.lit 0xffffffffffffffff) (was 1 vSettled), true⟩) (by decide +kernel)
  have f2 := K.fact (f := ⟨.le, was 1 vWindSlots, .bin .sub (.lit 0xffffffffffffffff) (.bin .add (was 1 vSettled) (was 1 vLease)), true⟩) (by decide +kernel)
  have f3 := K.fact (f := ⟨.lt, .bin .add (.bin .add (was 1 vSettled) (was 1 vLease)) (was 1 vWindSlots), .new 0, true⟩) (by decide +kernel)
  have f4 := K.fact (f := ⟨.eq, .old .b1 1 (aData + vFrozen), .lit 0, true⟩) (by decide +kernel)
  obtain ⟨s, s1, s2⟩ := hV.settled
  obtain ⟨le', l1, l2⟩ := hV.lease
  obtain ⟨wi, w1, w2⟩ := hV.wind
  simp only [Fact.holds, V.val, val _ _ s1, val _ _ l1, val _ _ w1, evalJcc64, Bop.val, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at f1 f2 f3
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := s.toNat_lt; have := le'.toNat_lt; have := wi.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at f1
  have a1 : (s + le').toNat = s.toNat + le'.toNat := by rw [UInt64.toNat_add]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big, a1] at f2
  have a2 : (s + le' + wi).toNat = s.toNat + le'.toNat + wi.toNat := by rw [UInt64.toNat_add, a1]; omega
  rw [a2] at f3
  have live : P.v.frozen = false := by
    have := hV.frozen
    simp only [Fact.holds, V.val, evalJcc64] at f4
    rw [show ε.at_ 1 (aData + vFrozen) = .ofNat (A 0 + (aData + vFrozen)) by show UInt64.ofNat (ε.base 1 + _) = _; rw [b1], e0, this] at f4
    cases z : P.v.frozen with
    | false => rfl
    | true => rw [z] at f4; exact absurd f4 (by decide)
  have told : ∃ x, w'.load .b8 (.ofNat clockAt) = some x ∧ x = ε.gave 0 := by
    cases z : w'.load .b8 (.ofNat clockAt) with
    | some x => rw [z] at k0; exact ⟨x, rfl, k0.symm⟩
    | none => rw [z] at k0; rw [show ε.gave 0 = 0 from k0] at f3; exact absurd f3 (by show ¬ _ < 0; omega)
  obtain ⟨x, z, rfl⟩ := told
  refine ⟨(ε.gave 0).toNat, ⟨w, w', _, hs, z, rfl⟩, ?_, ?_, ?_, fun t h => tag_kept K (by decide) (by decide +kernel) (by rw [e0]; exact h)⟩
  · exact .rest P [] _ (.windOut P.v live (by omega)) rfl rfl rfl
  · have go : ∀ {o : Nat}, o ∈ fields → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 0) o = some x ∧ p x) → ∃ x, dw g' (A 0) o = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
    refine ⟨?_, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, go (by decide) hV.reclaimed, go (by decide) hV.escaped,
      go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_, ?_⟩
    · have := K.field (w := .b1) (r := 1) (o := aData + vFrozen) (v := .low .b1 (.lit 1)) m1 (by decide) (by decide +kernel) (y := _) (by rw [e0, show ε.at_ 1 (aData + vFrozen) = .ofNat (A 0 + (aData + vFrozen)) by show UInt64.ofNat (ε.base 1 + _) = _; rw [b1]]; exact hV.frozen)
      rw [show ε.at_ 1 (aData + vFrozen) = .ofNat (A 0 + (aData + vFrozen)) by show UInt64.ofNat (ε.base 1 + _) = _; rw [b1]] at this
      rw [this]; show some (lowOf .b1 1) = some 1; exact congrArg some (by decide +kernel)
    · obtain ⟨x, hx, e⟩ := hV.root
      refine ⟨x, fun i hi => kw _ ?_ _ (hx i hi), e⟩
      have : ∀ i, i < 4 → vState + 8 * i ∈ fields := by decide
      exact this i hi
    · obtain ⟨x, hx, e⟩ := hV.lamports
      have := K.field (w := .b8) (r := 1) (o := aLamports) (v := .old .b8 1 aLamports) m1 (by decide) (by decide +kernel) (y := x) (by rw [e0]; show g.load .b8 (.ofNat (ε.base 1 + _)) = _; rw [b1]; exact hx)
      refine ⟨x, ?_, e⟩
      show g'.load .b8 (.ofNat (A 0 + aLamports)) = _
      rw [← b1]; refine this.trans ?_
      show some ((ε.g0.load .b8 (.ofNat (ε.base 1 + aLamports))).getD 0) = _
      rw [b1, e0, show g.load .b8 (.ofNat (A 0 + aLamports)) = some x from hx]; rfl
  · intro x h1 h2
    have fr := K.frame.byte x
    rw [e0] at fr
    refine fr fun ⟨w, hw, a1, a2⟩ => ?_
    obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
    have ok : freezeOut.sym.cells.all (fun c => match c with | .word w r o _ => (r == 0 && o + size w ≤ 32768) || (r == 1 && size w == 1 && o == aData + vFrozen) | .gone r o n => r == 0 && o + n ≤ 32768 | .tail .. => false) = true := by decide +kernel
    have := List.all_eq_true.mp ok cl hc
    have hb : ε.base 0 = heap := K.lay.heap
    cases cl with
    | word w r o v =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      simp only [Cell.range] at a1 a2
      rcases this with ⟨rfl, q⟩ | ⟨⟨rfl, sz⟩, rfl⟩
      · rw [hb] at a1 a2; omega
      · rw [b1] at a1 a2; omega
    | gone r o n =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      simp only [Cell.range] at a1 a2
      obtain ⟨rfl, q⟩ := this; rw [hb] at a1 a2; omega
    | tail => cases this

/-! ## An entry given back -/

/-- Who has it back may be who paid for the record. -/
def payerToo (i : Nat) : Nat := if i = 3 then 2 else i

def reclaimOut (who : Nat → Nat) : After := only (through (regions 4 who) statements [] 400 20 ⟨start 4 who, [], [reclaim]⟩)
theorem reclaimOut_id : through (regions 4 id) statements [] 400 20 ⟨start 4 id, [], [reclaim]⟩ = some [reclaimOut id] := by decide +kernel
theorem reclaimOut_too : through (regions 4 payerToo) statements [] 400 20 ⟨start 4 payerToo, [], [reclaim]⟩ = some [reclaimOut payerToo] := by decide +kernel

def lam (r : Nat) : V := .old .b8 r aLamports
def most : V := .lit 0xffffffffffffffff

/-- What `reclaim_acts` reads of the run, whoever paid for the record. -/
def reclaimSays (o : After) (toHas : V) : Bool :=
  keeps o.sym 1 (fields.erase vReclaimed) && o.rest = [] &&
  Sym.look .b8 1 (aData + vReclaimed) o.sym.cells = some (.bin .add (was 1 vReclaimed) (was 2 dAmount)) && Sym.look .b8 1 aLamports o.sym.cells = some (.bin .sub (lam 1) (was 2 dAmount)) &&
  Sym.look .b1 1 (aData + vFrozen) o.sym.cells = some (.old .b1 1 (aData + vFrozen)) && Sym.look .b8 3 aLamports o.sym.cells = some toHas && Sym.look .b8 2 aLamports o.sym.cells = some (.lit 0) &&
  [⟨.eq, .old .b1 1 (aData + vFrozen), .lit 1, true⟩, ⟨.le, was 1 vInbox, was 2 dIndex, true⟩, ⟨.le, was 2 dAmount, .bin .sub most (was 1 vReclaimed), true⟩, ⟨.le, was 2 dAmount, lam 1, true⟩,
    ⟨.le, was 2 dAmount, .bin .sub most (lam 3), true⟩].all (fun f : Fact => [f] ∈ o.sym.facts) &&
  (List.range 4).all (fun j => [⟨.eq, .old .b8 3 (aKey + 8 * j), was 2 (dBack + 8 * j), true⟩] ∈ o.sym.facts && [⟨.eq, .old .b8 2 (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩] ∈ o.sym.facts)

theorem gave_back {v : Vault} {i n : Nat} {to : Dg} (is : v.deposits[i]? = some (to, n)) (lo : v.inbox ≤ i) (fresh : i ∉ v.reclaimed) :
    gaveBack { v with reclaimed := i :: v.reclaimed } = gaveBack v + n ∧ gaveBack v + n ≤ amt v.untaken := by
  have at_ : (v.deposits.drop v.inbox)[i - v.inbox]? = some (to, n) := by rw [List.getElem?_drop, show v.inbox + (i - v.inbox) = i by omega]; exact is
  have e : gone v.untaken v.inbox (i :: v.reclaimed) = gone v.untaken v.inbox v.reclaimed + n := gone_cons fresh _ _ lo at_
  have := gone_still v.untaken v.inbox (i :: v.reclaimed)
  exact ⟨e, by unfold gaveBack; omega⟩

/-- The vault has the lamports of every entry that waits. -/
theorem rich {v : Vault} (k : Kept' v) {i n : Nat} {to : Dg} (is : v.deposits[i]? = some (to, n)) (lo : v.inbox ≤ i) (fresh : i ∉ v.reclaimed) : n ≤ v.lamports := by
  have h1 : gone v.untaken v.inbox v.reclaimed + n ≤ amt (v.deposits.drop v.inbox) := (gave_back is lo fresh).2
  have h2 := k.sum
  have h3 : amt v.exits + v.left ≤ amt (v.deposits.take v.inbox) := k.covered
  have h4 := gone_still v.exits 0 v.claimed
  have h5 := amt_take_drop v.deposits v.inbox
  omega

theorem dg4_congr {x y : Nat → UInt64} (h : ∀ i, i < 4 → x i = y i) : dg4 x = dg4 y := by
  unfold dg4; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- **An entry given back is the model's**: the record is of this program and of an entry that no batch took, its lamports go from the vault to the account that it names, and the entry is given back
once. `rec` says what a record of this program is: the port's entry of its number. The accounts are different, but that who has it back may have paid for the record. -/
theorem reclaim_acts {S : Runtime} (T : Tidy' S) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (h : reclaim.eval S statements (n + 1) d g = .ok g')
    {who : Nat → Nat} (hw : who = id ∨ who = payerToo) (q : Same 4 A who) {P : Port} {rent now : Nat} (hV : Held P rent g (A 0)) (k : Kept' P.v)
    (hrec : (∀ j, j < 4 → ∀ x, wd g (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 1) dIndex = some i → IsEntry P g (A 1) i.toNat)
    (there : ∃ i, dw g (A 1) dIndex = some i) (key : ∃ x : Nat → UInt64, ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some (x j)) (pay : ∃ y, wd g (A 2 + aLamports) = some y) :
    c = 4 ∧ ∃ i to m, Acts H Q N vault now P [(to, m)] ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ ∧
      Held ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - m }, P.sent, P.window, P.gap⟩ rent g' (A 0) ∧
      (∃ x : Nat → UInt64, (∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some (x j)) ∧ dg4 x = to) ∧
      ∃ y y', wd g (A 2 + aLamports) = some y ∧ wd g' (A 2 + aLamports) = some y' ∧ y.toNat + m ≤ y'.toNat ∧ ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
  have c4 : c = 4 := count_first (N := 4) B (by decide) h
  subst c4
  refine ⟨rfl, ?_⟩
  obtain ⟨toHas, says, eq, more⟩ : ∃ t, reclaimSays (reclaimOut who) t = true ∧ through (regions 4 who) statements [] 400 20 ⟨start 4 who, [], [reclaim]⟩ = some [reclaimOut who] ∧
      (t = .bin .add (lam 3) (was 2 dAmount) ∨ (t = .bin .add (.bin .add (lam 3) (was 2 dAmount)) (lam 2) ∧ [⟨.le, lam 2, .bin .sub most (.bin .add (lam 3) (was 2 dAmount)), true⟩] ∈ (reclaimOut who).sym.facts)) := by
    rcases hw with rfl | rfl
    · exact ⟨_, (by decide +kernel : reclaimSays (reclaimOut id) (.bin .add (lam 3) (was 2 dAmount)) = true), reclaimOut_id, .inl rfl⟩
    · exact ⟨_, (by decide +kernel : reclaimSays (reclaimOut payerToo) (.bin .add (.bin .add (lam 3) (was 2 dAmount)) (lam 2)) = true), reclaimOut_too, .inr ⟨rfl, by decide +kernel⟩⟩
  simp only [reclaimSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.mem_range] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨kf, rest⟩, lr⟩, ll⟩, lf⟩, lt⟩, l2⟩, f1, f2, f3, f4, f5⟩, fk⟩ := says
  obtain ⟨ε, u, eb, e0, K, -, r⟩ := ran_one T B q eq (Runs.one h)
  rw [rest] at r
  cases r
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have mem : 1 ∈ regions 4 who ∧ 3 ∈ regions 4 who := by rcases hw with rfl | rfl <;> decide
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have after : ∀ {w : MemWidth} {r o a : Nat} {v : V} {y : UInt64}, r ∈ regions 4 who → ε.base r = a → o + size w ≤ room r → Sym.look w r o (reclaimOut who).sym.cells = some v → g.load w (.ofNat (a + o)) = some y →
      g'.load w (.ofNat (a + o)) = some (v.val ε) := fun hr hb ho hl e => by
    have := K.field hr ho hl (y := _) (by rw [e0]; show g.load _ (.ofNat (ε.base _ + _)) = _; rw [hb]; exact e)
    rwa [show ε.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) hb] at this
  -- The record.
  obtain ⟨i, hi⟩ := there
  have E := hrec (fun j hj x hx y hy => by
    have := K.fact (fk j hj).2
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old b2 hx, old bp hy] at this) i hi
  obtain ⟨xb, m, is, back, ya, ha, na⟩ := E.is
  have vi : (was 2 dIndex).val ε = i := old b2 hi
  have va : (was 2 dAmount).val ε = ya := old b2 ha
  obtain ⟨ib, i1, i2⟩ := hV.inbox
  obtain ⟨rc, r1, r2⟩ := hV.reclaimed
  obtain ⟨lv, v1, v2⟩ := hV.lamports
  obtain ⟨yk, hk⟩ := key
  obtain ⟨yp, hp⟩ := pay
  have g1 := K.fact f1; have g2 := K.fact f2; have g3 := K.fact f3; have g5 := K.fact f5
  have vl : (was 1 vInbox).val ε = ib := old b1 i1
  have vr : (was 1 vReclaimed).val ε = rc := old b1 r1
  have vp : (lam 3).val ε = yp := old b3 hp
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := rc.toNat_lt; have := yp.toNat_lt; have := ya.toNat_lt
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g2 g3 g5
  rw [vl, vi] at g2
  rw [va, show (V.bin .sub most (was 1 vReclaimed)).val ε = 0xffffffffffffffff - rc by show _ - V.val ε _ = _; rw [vr]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g3
  rw [va, show (V.bin .sub most (lam 3)).val ε = 0xffffffffffffffff - yp by show _ - V.val ε _ = _; rw [vp]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g5
  have froz : P.v.frozen = true := by
    have z := hV.frozen
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at g1
    rw [old b1 z] at g1
    cases y : P.v.frozen with
    | true => rfl
    | false => rw [y] at g1; exact absurd (show (0 : UInt64) = 1 from g1) (by decide)
  have lo : P.v.inbox ≤ i.toNat := by omega
  have ric := rich k is lo E.fresh
  have gb := (gave_back is lo E.fresh).1
  have who_ : dg4 yk = dg4 xb := dg4_congr fun j hj => by
    have := K.fact (fk j hj).1
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at this
    rwa [old b3 (hk j hj), show (was 2 (dBack + 8 * j)).val ε = xb j from old b2 (back j hj)] at this
  refine ⟨i.toNat, dg4 xb, m, .rest P _ _ (.reclaim P.v i.toNat _ m froz lo is E.fresh ric) rfl rfl rfl, ?_, ⟨yk, hk, who_⟩, yp, _, hp, after mem.2 b3 (by decide) lt hp, ?_, fun t h => tag_kept K (by rcases hw with rfl | rfl <;> decide) (by rcases hw with rfl | rfl <;> decide +kernel) (by rw [e0]; exact h)⟩
  · have kw : ∀ o ∈ fields.erase vReclaimed, ∀ x, dw g (A 0) o = some x → dw g' (A 0) o = some x := fun o ho x e => by
      have := kept_word K mem.1 kf ho (x := x) (by rw [b1, e0]; exact e)
      rwa [b1] at this
    have go : ∀ {o : Nat}, o ∈ fields.erase vReclaimed → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 0) o = some x ∧ p x) → ∃ x, dw g' (A 0) o = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
    refine ⟨?_, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, ⟨_, after mem.1 b1 (by decide) lr r1, ?_⟩,
      go (by decide) hV.escaped, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_, ⟨_, after mem.1 b1 (by decide) ll v1, ?_⟩⟩
    · have z := hV.frozen
      exact (after mem.1 b1 (by decide) lf z).trans (congrArg some (old b1 z))
    · show ((was 1 vReclaimed).val ε + (was 2 dAmount).val ε).toNat = _
      rw [vr, va, UInt64.toNat_add]
      show _ = gaveBack { P.v with reclaimed := i.toNat :: P.v.reclaimed }
      rw [gb]; omega
    · obtain ⟨x, hx, e⟩ := hV.root
      have : ∀ i, i < 4 → vState + 8 * i ∈ fields.erase vReclaimed := by decide
      exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
    · show ((lam 1).val ε - (was 2 dAmount).val ε).toNat = rent + (P.v.lamports - m)
      rw [show (lam 1).val ε = lv from old b1 v1, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  · have a1 : (yp + ya).toNat = yp.toNat + ya.toNat := by rw [UInt64.toNat_add]; omega
    rcases more with rfl | ⟨rfl, f6⟩
    · show _ ≤ ((lam 3).val ε + (was 2 dAmount).val ε).toNat
      rw [vp, va, a1]; omega
    · have g6 := K.fact f6
      have := ((lam 2).val ε).toNat_lt
      simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g6
      rw [show (V.bin .sub most (.bin .add (lam 3) (was 2 dAmount))).val ε = 0xffffffffffffffff - (yp + ya) by show _ - (V.val ε _ + V.val ε _) = _; rw [vp, va]; rfl,
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g6
      show _ ≤ ((lam 3).val ε + (was 2 dAmount).val ε + (lam 2).val ε).toNat
      rw [vp, va, UInt64.toNat_add]; omega

/-! ## Of the deployed file -/

/-- **A `WIND_OUT` that the deployed program takes is the model's freeze**, and the vault's account in the memory that the machine ends with is the frozen port. -/
theorem vault_freezes {S : Runtime} (T : Tidy' S) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {k : Nat}
    (e : Accepts out.prog h k vm v) : ∃ m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat opFreeze) → ∀ {P : Port} {rent : Nat}, Held P rent m (A 0) →
      ∃ now, Clock S now ∧ Acts H Q N vault now P [] ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩ ∧ Held ⟨{ P.v with frozen := true }, P.sent, P.window, P.gap⟩ rent v.mem (A 0)) := by
  obtain ⟨m, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
  refine ⟨m, c, A, L, D, l, B, opIn, fun t P rent hV => ?_⟩
  obtain ⟨n, m', r, fin⟩ := r _ freeze (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨-, now, clk, acts, held, -, kept⟩ := freeze_acts (H := H) (Q := Q) (N := N) (vault := vault) T B r hV
  rw [← opIn.tag, at_val] at t
  rw [fin (by rw [at_val]; exact kept _ t)]
  exact ⟨now, clk, acts, held⟩

/-- **A `RECLAIM` that the deployed program takes is the model's**, with the vault's account and the lamports that arrived in the memory that the machine ends with. The premises on the accounts are
those of `reclaim_acts`. -/
theorem vault_reclaims {S : Runtime} (T : Tidy' S) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {k : Nat}
    (e : Accepts out.prog h k vm v) : ∃ m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat opReclaim) → ∀ {who : Nat → Nat}, who = id ∨ who = payerToo → Same 4 A who →
      ∀ {P : Port} {rent now : Nat}, Held P rent m (A 0) → Kept' P.v →
      ((∀ j, j < 4 → ∀ x, wd m (A 1 + (aOwner + 8 * j)) = some x → ∀ y, wd m (D + l + 8 * j) = some y → x = y) → ∀ i, dw m (A 1) dIndex = some i → IsEntry P m (A 1) i.toNat) →
      (∃ i, dw m (A 1) dIndex = some i) → (∃ x : Nat → UInt64, ∀ j, j < 4 → wd m (A 2 + (aKey + 8 * j)) = some (x j)) → (∃ y, wd m (A 2 + aLamports) = some y) →
      ∃ i to n, Acts H Q N vault now P [(to, n)] ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - n }, P.sent, P.window, P.gap⟩ ∧
        Held ⟨{ P.v with reclaimed := i :: P.v.reclaimed, lamports := P.v.lamports - n }, P.sent, P.window, P.gap⟩ rent v.mem (A 0) ∧
        ∃ y y', wd m (A 2 + aLamports) = some y ∧ wd v.mem (A 2 + aLamports) = some y' ∧ y.toNat + n ≤ y'.toNat) := by
  obtain ⟨m, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
  refine ⟨m, c, A, L, D, l, B, opIn, fun t who hw q P rent now hV k hrec there key pay => ?_⟩
  obtain ⟨n, m', r, fin⟩ := r _ reclaim (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨-, i, to, n, acts, held, -, y, y', h1, h2, h3, kept⟩ := reclaim_acts (H := H) (Q := Q) (N := N) (vault := vault) (now := now) T B r hw q hV k hrec there key pay
  rw [← opIn.tag, at_val] at t
  rw [fin (by rw [at_val]; exact kept _ t)]
  exact ⟨i, to, n, acts, held, y, y', h1, h2, h3⟩

#assert_std_axioms freeze_acts reclaim_acts vault_freezes vault_reclaims
end Life
end SolanaLift.Vault

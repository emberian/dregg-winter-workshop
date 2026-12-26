-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Claims
import SolanaLift.Vault.Shapes
import Lean.Elab.Term

/-!
# A handler run in stages

A state on symbols has every write and every test since the handler began, and a branch doubles the states. So a long handler is run in stages (`stages`): after each, a state is cut down (`Cut`) to the values of the
few places that the next stages need, the facts that are still of use, and which bytes may have been written. What is cut away was true and is only not known any more (`cut_ok`), and states that are the same then are
one. A stage that needs little of all that was done is run once by itself, from the words that it needs (`Cut.alone`), and what it may write is forgotten in each state. `endsAs_stages` is `endsAs_but` for a handler that is run so.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- What is left of a state: all bytes that may have been written, the places whose values are kept where they are known, the facts that are kept, how many values may have been
given, and the words of the heap whose values are no longer said but have names. -/
structure Cut where
  spans : List Span
  keep : List (Nat × Nat)
  facts : List Fact → Bool
  given : Nat
  named : List Nat := []
  /-- Spans that are said to have been written whether or not they were, so that a state in which they were not is the same. -/
  always : Span → Bool := fun _ => false
  /-- The words of the heap that the stage needs, when it is run by itself, and all that it may write. -/
  alone : List (Nat × V) := []
  writes : List Span := []

/-- These words of the heap have new names. -/
def Sym.naming : List Nat → Sym → Sym
  | [], s => s
  | o :: l, s => Sym.naming l (s.give 0 o)

/-- The places whose values are kept, where the state knows them and they are not what they were. -/
def Cut.kept (U : List Nat) (c : Cut) (cs : List Cell) : List Cell :=
  c.keep.filterMap fun x => if U.contains x.1 && decide (x.2 + 8 ≤ room x.1) then ((Sym.look .b8 x.1 x.2 cs).filter fun v => decide (v ≠ .old .b8 x.1 x.2)).map (Cell.word .b8 x.1 x.2) else none
/-- Of which spans some cell is, each cell counted to the first that has it: as a number, for the kernel works numbers out at once. -/
def Cut.mask (c : Cut) : List Cell → Nat
  | [] => 0
  | y :: cs => 1 <<< c.spans.findIdx (·.has y) ||| c.mask cs
/-- Those bytes of which some were written. -/
def Cut.hit (c : Cut) (cs : List Cell) : List Span := (c.spans.zipIdx.filter fun x => c.always x.1 || (c.mask cs).testBit x.2).map (·.1)
/-- The state without what is cut away. -/
def Cut.left (U : List Nat) (c : Cut) (s : Sym) : Sym := ⟨c.kept U s.cells ++ (c.hit s.cells).map Span.cell, s.facts.filter c.facts, c.given⟩

def Cell.isWord : Cell → Bool
  | .word .. => true
  | _ => false
/-- An account that was made, with no more of the state that it was made in than which bytes had been written. -/
def Cut.ev (c : Cut) (e : Ev) : Ev := if e.cells.any Cell.isWord then { e with cells := (c.hit e.cells).map Span.cell } else e
def Cut.covers (c : Cut) (cs : List Cell) : Bool := cs.all fun x => c.spans.any (·.has x)

def Cut.of (U : List Nat) (c : Cut) (a : Trail) : Option Trail :=
  if (c.covers a.at_.sym.cells && (a.evs.all (fun e => !e.cells.any Cell.isWord || c.covers e.cells) && decide (a.at_.sym.given ≤ c.given))) && (Trail.tight ⟨⟨c.left U a.at_.sym, [], []⟩, a.evs.map c.ev⟩ && c.named.all fun o => decide (o + 8 ≤ 32768)) then
    some ⟨⟨Sym.naming c.named (c.left U a.at_.sym), [], []⟩, a.evs.map c.ev⟩
  else none

/-- Words of the heap, by their offsets. -/
def wordsAt (ws : List (Nat × V)) : Sym := ⟨ws.map fun x => .word .b8 0 x.1 x.2, [], 0⟩

/-- A pointer or a constant: what it is does not depend on when it is read. -/
def V.fixed : V → Bool
  | .ptr .. | .lit _ => true
  | _ => false

/-- All that these statements write, when the words `ws` are what they begin with, is in `spans`, and those words are there afterwards. -/
def aloneOk (U : List Nat) (J : List Join) (n : Nat) (ws : List (Nat × V)) (p : List Stm) (spans : List Span) : Bool :=
  Trail.tight ⟨⟨wordsAt ws, [], p⟩, []⟩ && ws.all (fun x => x.2.fixed && decide (x.1 + 8 ≤ 32768)) && spans.all (·.fits U) &&
  match sweep U J n ⟨⟨wordsAt ws, [], p⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || (o.at_.sym.cells.all (fun c => spans.any (·.has c)) && ws.all fun x => decide (Sym.look .b8 0 x.1 o.at_.sym.cells = some x.2))
  | none => false

/-- The state has those words, and each account is as long as it was or not longer than what there is room for. -/
def readyFor (U : List Nat) (ws : List (Nat × V)) (s : Sym) : Bool :=
  ws.all (fun x => decide (Sym.look .b8 0 x.1 s.cells = some x.2)) &&
  U.all fun r => r == 0 || decide (32 < r) || match Sym.look .b8 r aLen s.cells with
    | some v => decide (v = .old .b8 r aLen) || (v.most s.facts 6).any (· ≤ growth)
    | none => false

/-- After such a part. -/
def Sym.past (s : Sym) (ws : List (Nat × V)) (spans : List Span) : Sym := { s with cells := (ws.map fun x => .word .b8 0 x.1 x.2) ++ (s.lose spans).cells }

/-- One stage after another, from each of these states. -/
def stages (U : List Nat) (J : List Join) (n : Nat) : List (List Stm × Cut) → List Trail → Option (List Trail)
  | [], l => some l
  | (p, c) :: ps, l => if c.alone ≠ [] then
      if aloneOk U J n c.alone p c.writes && l.all (fun a => readyFor U c.alone a.at_.sym) then (l.mapM fun a => c.of U ⟨⟨a.at_.sym.past c.alone c.writes, [], []⟩, a.evs⟩).bind fun l' => stages U J n ps l'.eraseDups else none
    else (l.mapM fun a => if Trail.tight ⟨⟨a.at_.sym, [], p⟩, a.evs⟩ then sweep U J n ⟨⟨a.at_.sym, [], p⟩, a.evs⟩ else none).bind fun outs =>
    (outs.flatten.mapM (c.of U)).bind fun l' => stages U J n ps l'.eraseDups

section
variable {S : Runtime} {ε : Env} {U : List Nat} {s : Sym} {g m g' : GuestMem}

theorem has_range {x : Span} {c : Cell} (h : x.has c = true) {base ext : Nat → Nat} (wide : room x.r ≤ ext x.r) :
    (x.range base ext).1 ≤ (c.range base ext).1 ∧ (c.range base ext).1 + (c.range base ext).2 ≤ (x.range base ext).1 + (x.range base ext).2 := by
  obtain ⟨q, p, k⟩ := x
  dsimp only at wide
  cases c <;> cases k <;> simp only [Span.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, and_false, false_and, and_true] at h <;>
    (try exact h.elim) <;> simp only [Span.range, Span.cell, Cell.range]
  all_goals first
    | (obtain ⟨⟨rfl, h1⟩, h2⟩ := h; omega)
    | (obtain ⟨rfl, h1⟩ := h; omega)

theorem known_too : ∀ {l : List Cell} {s : Sym} {g : GuestMem}, (∀ x ∈ l, ∃ r o v, x = .word .b8 r o v ∧ ∀ y, g.load .b8 (ε.at_ r o) = some y → y = v.val ε) → Holds ε U s g → Holds ε U { s with cells := l ++ s.cells } g
  | [], _, _, _, H => H
  | x :: l, _, _, k, H => by
    obtain ⟨r, o, v, rfl, h⟩ := k x List.mem_cons_self
    exact (known_too (l := l) (fun y hy => k y (List.mem_cons_of_mem _ hy)) H).know h

theorem naming_ok (h0 : 0 ∈ U) : ∀ {l : List Nat} {s : Sym} {ε : Env} {evs : List Ev}, l.all (fun o => decide (o + 8 ≤ 32768)) = true → s.scoped = true → evs.all (·.scoped s.given) = true → Holds ε U s g → (∀ e ∈ evs, e.holds S ε U) →
    ∃ ε', ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U (Sym.naming l s) g ∧ ∀ e ∈ evs, e.holds S ε' U
  | [], _, ε, _, _, _, _, H, v => ⟨ε, rfl, rfl, rfl, H, v⟩
  | o :: l, s, ε, evs, fit, sc, se, H, v => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at fit
    have H1 := H.give sc (r := 0) (o := o) h0 (by show o + 8 ≤ 32768; exact fit.1)
    have G : ε.Grows (ε.with s.given ((g.load .b8 (ε.at_ 0 o)).getD 0)) s.given := ⟨rfl, rfl, rfl, fun j hj => by show (if j = s.given then _ else _) = _; rw [ite_eq_right (by omega)]⟩
    have k := noted_grow G (lg := []) rfl se (fun _ h => nomatch h) v
    obtain ⟨ε2, b1, b2, b3, H2, v2⟩ := naming_ok h0 (l := l) fit.2 (give_scoped sc) (noted_mono (lg := []) (Nat.le_succ _) rfl se).2 H1 k.2
    exact ⟨ε2, b1, b2, b3, H2, v2⟩

theorem mask_has {c : Cut} : ∀ {cs : List Cell} {y : Cell}, y ∈ cs → (c.mask cs).testBit (c.spans.findIdx (·.has y)) = true
  | x :: cs, y, h => by
    unfold Cut.mask
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (by simp [Nat.testBit_shiftLeft])
    · exact .inr (mask_has h)

theorem hit_sub {c : Cut} {cs : List Cell} {x : Span} (h : x ∈ c.hit cs) : x ∈ c.spans := by
  obtain ⟨⟨z, i⟩, k, rfl⟩ := List.mem_map.1 h
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 k).1)

theorem hit_has {c : Cut} {cs : List Cell} {y : Cell} (hy : y ∈ cs) (q : c.spans.any (·.has y) = true) : ∃ z ∈ c.hit cs, z.has y = true := by
  have lt : c.spans.findIdx (·.has y) < c.spans.length := List.findIdx_lt_length.2 (List.any_eq_true.1 q)
  refine ⟨c.spans[c.spans.findIdx (·.has y)], List.mem_map.2 ⟨(_, c.spans.findIdx (·.has y)), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt), ?_⟩, rfl⟩, List.findIdx_getElem (w := lt)⟩
  dsimp only
  rw [mask_has hy, Bool.or_true]

/-- Of a state no more is said than which bytes may have been written, and some of its facts. -/
theorem hit_ok {c : Cut} {cs : List Cell} {fs fs' : List (List Fact)} {n n' : Nat} (fit : c.spans.all (·.fits U) = true) (q : c.covers cs = true) (sub : ∀ l ∈ fs', l ∈ fs) (H : Holds ε U ⟨cs, fs, n⟩ g) :
    Holds ε U ⟨(c.hit cs).map Span.cell, fs', n'⟩ g := by
  have K : Keeps ((c.hit cs).map (·.range ε.base ε.ext)) ε.g0 g := H.frame.widen fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, hz, q⟩ := hit_has hy (List.all_eq_true.mp q y hy)
    have ft := List.all_eq_true.mp fit z (hit_sub hz)
    simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem] at ft
    exact ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, has_range q (H.lay.wide _ ft.1.1)⟩
  have start : Holds ε U ⟨[], [], 0⟩ ε.g0 := ⟨H.flat0, H.flat0, H.lay, fun w r o v _ _ hl x hx => by
    cases hl; show x = (ε.g0.load w _).getD 0; rw [hx]; rfl, .refl H.flat0, fun _ h => by cases h⟩
  have lost := start.lose (l := c.hit cs) (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp fit x (hit_sub hx)) K
  exact ⟨lost.flat, lost.flat0, lost.lay, fun w r o v hr ho hl => lost.reads w r o v hr ho (by simpa [Sym.lose] using hl), by simpa [Sym.lose] using lost.frame, fun l hl => H.facts l (sub l hl)⟩

/-- **What is cut away is only not known any more.** -/
theorem cut_ok {c : Cut} {a b : Trail} (h0 : 0 ∈ U) (fit : c.spans.all (·.fits U) = true) (h : c.of U a = some b) (H : Holds ε U a.at_.sym g) (evs : ∀ e ∈ a.evs, e.holds S ε U) :
    ∃ ε', ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U b.at_.sym g ∧ b.at_.log = [] ∧ ∀ e ∈ b.evs, e.holds S ε' U := by
  unfold Cut.of at h
  split at h
  · rename_i q
    · cases h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at q
      obtain ⟨⟨q, qe, -⟩, t⟩ := q
      have t1 := t.1
      simp only [Trail.tight, Bool.and_eq_true] at t1
      have all : Holds ε U ⟨(c.hit a.at_.sym.cells).map Span.cell, a.at_.sym.facts.filter c.facts, c.given⟩ g := hit_ok fit q (fun l hl => (List.mem_filter.1 hl).1) H
      have evs : ∀ e ∈ a.evs.map c.ev, e.holds S ε U := fun e he => by
        obtain ⟨e, h1, rfl⟩ := List.mem_map.1 he
        obtain ⟨g1, m1, H1, a1, k1⟩ := evs e h1
        unfold Cut.ev
        split
        · rename_i w
          have q := List.all_eq_true.mp qe e h1
          rw [w] at q
          exact ⟨g1, m1, hit_ok fit (by simpa using q) (fun _ h => h) H1, a1, k1⟩
        · exact ⟨g1, m1, H1, a1, k1⟩
      have kn : ∀ x ∈ c.kept U a.at_.sym.cells,
          ∃ r o v, x = .word .b8 r o v ∧ ∀ y, g.load .b8 (ε.at_ r o) = some y → y = v.val ε := by
        intro x hx
        obtain ⟨⟨r, o⟩, -, e⟩ := List.mem_filterMap.1 hx
        dsimp only at e
        split at e
        · rename_i u
          simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at u
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
          exact ⟨r, o, v, rfl, H.reads .b8 r o v u.1 u.2 (Option.eq_some_of_filter_eq_some hv)⟩
        · cases e
      obtain ⟨ε', b1, b2, b3, H2, v2⟩ := naming_ok h0 t.2 t1.1.1 t1.2 (known_too kn all) evs
      exact ⟨ε', b1, b2, b3, H2, rfl, v2⟩
  · cases h

theorem again_known : ∀ {ws : List (Nat × V)} {s : Sym} {g : GuestMem}, (∀ x ∈ ws, ∀ y, g.load .b8 (ε.at_ 0 x.1) = some y → y = x.2.val ε) → Holds ε U s g → Holds ε U { s with cells := (ws.map fun x => .word .b8 0 x.1 x.2) ++ s.cells } g
  | [], _, _, _, H => H
  | x :: ws, _, _, k, H => (again_known (ws := ws) (fun y hy => k y (List.mem_cons_of_mem _ hy)) H).know (k x List.mem_cons_self)

/-- **What a part that is run by itself writes is forgotten**, and the rest of the state is as it was. -/
theorem alone_ok (T : Tidy' S) (Y : SystemDoes S) {J : List Join} {n : Nat} {ws : List (Nat × V)} {p : List Stm} {spans : List Span} (h0 : 0 ∈ U) (h : aloneOk U J n ws p spans = true) (k : readyFor U ws s = true)
    (H : Holds ε U s m) (gd : Ground ε U) (r : Runs S statements p m g') : Holds ε U (s.past ws spans) g' := by
  simp only [aloneOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨tt, fx⟩, fit⟩, h⟩ := h
  simp only [readyFor, Bool.and_eq_true] at k
  split at h
  · rename_i outs ho
    have H1 : Holds ⟨ε.base, ε.ext, fun _ => 0, m⟩ U (wordsAt ws) m := fresh (ε := ε) H.flat H.lay fun x hx y hy => by
      have a := List.all_eq_true.mp fx x hx
      have b := of_decide_eq_true (List.all_eq_true.mp k.1 x hx)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a
      have e := H.reads .b8 0 x.1 x.2 h0 a.2 b y (by show m.load .b8 (.ofNat (ε.base 0 + x.1)) = _; rw [H.lay.heap]; exact hy)
      rw [e]
      obtain ⟨o, v⟩ := x
      cases v with
      | ptr | lit => rfl
      | old | new | low | bin => exact absurd a.1 (by simp [V.fixed])
    have G1 : Ground ⟨ε.base, ε.ext, fun _ => 0, m⟩ U := by
      refine ⟨fun r hr h1 h2 => ?_, gd.low⟩
      have q := List.all_eq_true.mp k.2 r hr
      rw [Bool.or_eq_true] at q
      have q := q.resolve_left (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
      have old := gd.long r hr h1 h2
      show aData + ((m.load .b8 (.ofNat (ε.base r + aLen))).getD 0).toNat ≤ ε.ext r
      have rm : room r = aData + growth := by unfold room; rw [ite_eq_right (by omega), ite_eq_left h2]
      have wide := H.lay.wide r hr
      cases e : m.load .b8 (.ofNat (ε.base r + aLen)) with
      | none => show aData + 0 ≤ _; omega
      | some x =>
        split at q
        · rename_i v hv
          have hx := H.reads .b8 r aLen _ hr (by rw [rm]; decide) hv x e
          rw [Bool.or_eq_true, decide_eq_true_eq] at q
          show aData + x.toNat ≤ _
          rcases q with q | q
          · rw [hx, q]; exact old
          · cases w : v.most s.facts 6 with
            | none => rw [w] at q; cases q
            | some k =>
              rw [w] at q
              have a := V.most_ok H.flat0 H.facts _ _ _ w
              have b : k ≤ growth := by simpa using q
              rw [hx]; omega
        · cases q
    obtain ⟨o, hm, ε', G, H2, -⟩ := sweep_sound T Y n ho tt H1 G1 (fun _ h => by cases h) (fun _ h => by cases h) r
    have c := List.all_eq_true.mp h o hm
    rw [not_absurd H2, Bool.false_or, Bool.and_eq_true] at c
    have K := H2.frame
    rw [G.g0, G.base, G.ext] at K
    refine again_known (fun x hx y hy => ?_) (H.lose fit (K.widen fun x hx => ?_))
    · have a := List.all_eq_true.mp fx x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a
      have e := H2.reads .b8 0 x.1 x.2 h0 a.2 (of_decide_eq_true (List.all_eq_true.mp c.2 x hx)) y (by show g'.load .b8 (.ofNat (ε'.base 0 + x.1)) = _; rw [G.base]; exact hy)
      rw [e]
      obtain ⟨o', v⟩ := x
      cases v with
      | ptr r o' => show UInt64.ofNat (ε'.base r + o') = UInt64.ofNat (ε.base r + o'); rw [G.base]
      | lit => rfl
      | old | new | low | bin => exact absurd a.1 (by simp [V.fixed])
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, hz, q⟩ := List.any_eq_true.1 (List.all_eq_true.mp c.1 y hy)
    have ft := List.all_eq_true.mp fit z hz
    simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem] at ft
    exact ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, has_range q (H.lay.wide _ ft.1.1)⟩
  · cases h

theorem stages_ok (T : Tidy' S) (Y : SystemDoes S) {J : List Join} {n : Nat} : ∀ (ps : List (List Stm × Cut)) {l outs : List Trail} {a : Trail} {ε : Env} {g : GuestMem}, 0 ∈ U → (ps.all fun p => p.2.spans.all (·.fits U)) = true →
    stages U J n ps l = some outs → a ∈ l → a.at_.log = [] → Holds ε U a.at_.sym g → Ground ε U → (∀ e ∈ a.evs, e.holds S ε U) → Runs S statements (ps.map (·.1)).flatten g g' →
      ∃ o ∈ outs, ∃ ε', ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U o.at_.sym g' ∧ o.at_.log = [] ∧ ∀ e ∈ o.evs, e.holds S ε' U
  | [], l, outs, a, ε, g, _, _, h, ha, lg, H, _, v, r => by cases h; cases r; exact ⟨a, ha, ε, rfl, rfl, rfl, H, lg, v⟩
  | (p, c) :: ps, l, outs, a, ε, g, z, fit, h, ha, _, H, gd, v, r => by
    rw [List.all_cons, Bool.and_eq_true] at fit
    obtain ⟨m, r1, r2⟩ := Runs.cut (a := p) (b := (ps.map (·.1)).flatten) r
    unfold stages at h
    split at h
    · split at h
      · rename_i q
        rw [Bool.and_eq_true] at q
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨l', hl, h⟩ := h
        obtain ⟨b, hb, eb⟩ := mapM_each hl a ha
        obtain ⟨ε3, c1, c2, c3, H2, l2, v2⟩ := cut_ok z fit.1 eb (alone_ok T Y z q.1 (List.all_eq_true.mp q.2 a ha) H gd r1) v
        have gd3 : Ground ε3 U := ⟨by have := gd.long; unfold Env.Long Env.at_ at *; rw [c1, c2, c3]; exact this, by rw [c1]; exact gd.low⟩
        obtain ⟨o', ho', ε2, b1, b2, b3, rest⟩ := stages_ok T Y ps z fit.2 h (List.mem_eraseDups.2 hb) l2 H2 gd3 v2 r2
        exact ⟨o', ho', ε2, b1.trans c1, b2.trans c2, b3.trans c3, rest⟩
      · cases h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨os, ho, l', hl, h⟩ := h
    obtain ⟨x, hx, e⟩ := mapM_each ho a ha
    split at e
    · rename_i tt
      obtain ⟨o, hm, ε1, G, H1, -, v1⟩ := sweep_sound T Y n e tt H gd (fun _ h => by cases h) v r1
      have hf : o ∈ os.flatten := List.mem_flatten.2 ⟨x, hx, hm⟩
      obtain ⟨b, hb, eb⟩ := mapM_each hl o hf
      obtain ⟨ε3, c1, c2, c3, H2, l2, v2⟩ := cut_ok z fit.1 eb H1 v1
      have gd1 := gd.grows G
      have gd3 : Ground ε3 U := ⟨by have := gd1.long; unfold Env.Long Env.at_ at *; rw [c1, c2, c3]; exact this, by rw [c1]; exact gd1.low⟩
      obtain ⟨o', ho', ε2, b1, b2, b3, rest⟩ := stages_ok T Y ps z fit.2 h (List.mem_eraseDups.2 hb) l2 H2 gd3 v2 r2
      exact ⟨o', ho', ε2, b1.trans (c1.trans G.base), b2.trans (c2.trans G.ext), b3.trans (c3.trans G.g0), rest⟩
    · cases e

variable {g0 : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- A text with its stages, by which account is which. -/
structure Staged where
  text : List Stm
  stages : (Nat → Nat) → List (List Stm × Cut)

/-- The run of that text, in the shape `l` of the accounts. -/
def stagesOk (K : List Nat) (J : (Nat → Nat) → List Join) (n : Nat) (y : Staged) (good : (Nat → Nat) → Trail → Bool) (l : List Nat) : Bool :=
  let who := whoAt K l
  let U := regionsOf K who
  decide (((y.stages who).map (·.1)).flatten = y.text) && (y.stages who).all (fun p => p.2.spans.all (·.fits U)) &&
  match stages U (J who) n (y.stages who) [⟨⟨begins K who, [], []⟩, []⟩] with
  | some outs => outs.all fun o => good who o || absurd_ o.at_.sym
  | none => false

/-- The first `k` stages of a way come to these states. -/
def comesTo (K : List Nat) (J : (Nat → Nat) → List Join) (n : Nat) (y : Staged) (l : List Nat) (k : Nat) (mid : List Trail) : Prop :=
  stages (regionsOf K (whoAt K l)) (J (whoAt K l)) n ((y.stages (whoAt K l)).take k) [⟨⟨begins K (whoAt K l), [], []⟩, []⟩] = some mid

theorem stages_append {J : List Join} {n : Nat} : ∀ {a b : List (List Stm × Cut)} {l : List Trail}, stages U J n (a ++ b) l = (stages U J n a l).bind (stages U J n b)
  | [], _, _ => rfl
  | (p, c) :: a, b, l => by
    simp only [List.cons_append, stages]
    split
    · split
      · rw [Option.bind_assoc]; exact congrArg _ (funext fun _ => stages_append)
      · rfl
    · rw [Option.bind_assoc]; refine congrArg _ (funext fun _ => ?_)
      rw [Option.bind_assoc]; exact congrArg _ (funext fun _ => stages_append)

/-- **A run in stages, checked in parts**: `j` stages more, from the states that the first `k` come to. -/
theorem comesTo.more {K : List Nat} {J : (Nat → Nat) → List Join} {n : Nat} {y : Staged} {l : List Nat} {k : Nat} {mid mid' : List Trail} (h : comesTo K J n y l k mid) (j : Nat)
    (e : stages (regionsOf K (whoAt K l)) (J (whoAt K l)) n (((y.stages (whoAt K l)).drop k).take j) mid = some mid') : comesTo K J n y l (k + j) mid' := by
  unfold comesTo at *
  rw [List.take_add, stages_append, h]; exact e
theorem comesTo.ok {K : List Nat} {J : (Nat → Nat) → List Join} {n : Nat} {y : Staged} {l : List Nat} {k : Nat} {mid : List Trail} {good : (Nat → Nat) → Trail → Bool} (h : comesTo K J n y l k mid)
    (all : (y.stages (whoAt K l)).length ≤ k) (text : ((y.stages (whoAt K l)).map (·.1)).flatten = y.text) (fit : (y.stages (whoAt K l)).all (fun p => p.2.spans.all (·.fits (regionsOf K (whoAt K l)))) = true)
    (e : mid.all (fun o => good (whoAt K l) o || absurd_ o.at_.sym) = true) : stagesOk K J n y good l = true := by
  unfold comesTo at h
  rw [List.take_of_length_le all] at h
  simp only [stagesOk, h, e, text, fit, decide_true, Bool.and_self]

section WrittenToExpr
open Lean Elab Term

private def boolToExpr (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private def uint8ToExpr (v : UInt8) : Expr :=
  mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit v.toNat)

private def uint32ToExpr (v : UInt32) : Expr :=
  mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit v.toNat)

private def uint64ToExpr (v : UInt64) : Expr :=
  mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit v.toNat)

private def int16ToExpr (v : Int16) : Expr :=
  mkApp (mkConst ``Int16.ofNat) (mkRawNatLit v.toUInt16.toNat)

private def int32ToExpr (v : Int32) : Expr :=
  mkApp (mkConst ``Int32.ofNat) (mkRawNatLit v.toUInt32.toNat)

private def listToExpr {α : Type} (ty : Expr) (f : α → Expr) (l : List α) : Expr :=
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) ty
  let consE := mkApp (mkConst ``List.cons [Level.zero]) ty
  l.reverse.foldl (fun acc x => mkApp2 consE (f x) acc) nilE

private def natPairTyExpr : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)

private def natPairMkExpr : Expr :=
  mkApp2 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)

private def natPairToExpr (p : Nat × Nat) : Expr :=
  mkApp2 natPairMkExpr (mkRawNatLit p.1) (mkRawNatLit p.2)

private def memWidthToExpr : MemWidth → Expr
  | .b1 => mkConst ``MemWidth.b1
  | .b2 => mkConst ``MemWidth.b2
  | .b4 => mkConst ``MemWidth.b4
  | .b8 => mkConst ``MemWidth.b8

private def aluOpToExpr : AluOp → Expr
  | .add => mkConst ``AluOp.add
  | .sub => mkConst ``AluOp.sub
  | .mul => mkConst ``AluOp.mul
  | .div => mkConst ``AluOp.div
  | .or => mkConst ``AluOp.or
  | .and => mkConst ``AluOp.and
  | .lsh => mkConst ``AluOp.lsh
  | .rsh => mkConst ``AluOp.rsh
  | .neg => mkConst ``AluOp.neg
  | .mod => mkConst ``AluOp.mod
  | .xor => mkConst ``AluOp.xor
  | .mov => mkConst ``AluOp.mov
  | .arsh => mkConst ``AluOp.arsh
  | .sdiv => mkConst ``AluOp.sdiv
  | .smod => mkConst ``AluOp.smod
  | .uhmul => mkConst ``AluOp.uhmul
  | .shmul => mkConst ``AluOp.shmul
  | .hor64 => mkConst ``AluOp.hor64

private def endianKindToExpr : EndianKind → Expr
  | .le16 => mkConst ``EndianKind.le16
  | .le32 => mkConst ``EndianKind.le32
  | .le64 => mkConst ``EndianKind.le64
  | .be16 => mkConst ``EndianKind.be16
  | .be32 => mkConst ``EndianKind.be32
  | .be64 => mkConst ``EndianKind.be64

private def jmpCondToExpr : JmpCond → Expr
  | .eq => mkConst ``JmpCond.eq
  | .gt => mkConst ``JmpCond.gt
  | .ge => mkConst ``JmpCond.ge
  | .set => mkConst ``JmpCond.set
  | .ne => mkConst ``JmpCond.ne
  | .sgt => mkConst ``JmpCond.sgt
  | .sge => mkConst ``JmpCond.sge
  | .lt => mkConst ``JmpCond.lt
  | .le => mkConst ``JmpCond.le
  | .slt => mkConst ``JmpCond.slt
  | .sle => mkConst ``JmpCond.sle

private def insnToExpr : Insn → Expr
  | .alu64Imm op dst imm => mkApp3 (mkConst ``Insn.alu64Imm) (aluOpToExpr op) (uint8ToExpr dst) (int32ToExpr imm)
  | .alu64Reg op dst src => mkApp3 (mkConst ``Insn.alu64Reg) (aluOpToExpr op) (uint8ToExpr dst) (uint8ToExpr src)
  | .alu32Imm op dst imm => mkApp3 (mkConst ``Insn.alu32Imm) (aluOpToExpr op) (uint8ToExpr dst) (int32ToExpr imm)
  | .alu32Reg op dst src => mkApp3 (mkConst ``Insn.alu32Reg) (aluOpToExpr op) (uint8ToExpr dst) (uint8ToExpr src)
  | .endian kind dst => mkApp2 (mkConst ``Insn.endian) (endianKindToExpr kind) (uint8ToExpr dst)
  | .lddw dst imm => mkApp2 (mkConst ``Insn.lddw) (uint8ToExpr dst) (uint64ToExpr imm)
  | .ldx w dst src off => mkApp4 (mkConst ``Insn.ldx) (memWidthToExpr w) (uint8ToExpr dst) (uint8ToExpr src) (int16ToExpr off)
  | .stx w dst src off => mkApp4 (mkConst ``Insn.stx) (memWidthToExpr w) (uint8ToExpr dst) (uint8ToExpr src) (int16ToExpr off)
  | .stImm w dst off imm => mkApp4 (mkConst ``Insn.stImm) (memWidthToExpr w) (uint8ToExpr dst) (int16ToExpr off) (int32ToExpr imm)
  | .ja off => mkApp (mkConst ``Insn.ja) (int16ToExpr off)
  | .jcc64Imm cond dst off imm => mkApp4 (mkConst ``Insn.jcc64Imm) (jmpCondToExpr cond) (uint8ToExpr dst) (int16ToExpr off) (int32ToExpr imm)
  | .jcc64Reg cond dst src off => mkApp4 (mkConst ``Insn.jcc64Reg) (jmpCondToExpr cond) (uint8ToExpr dst) (uint8ToExpr src) (int16ToExpr off)
  | .jcc32Imm cond dst off imm => mkApp4 (mkConst ``Insn.jcc32Imm) (jmpCondToExpr cond) (uint8ToExpr dst) (int16ToExpr off) (int32ToExpr imm)
  | .jcc32Reg cond dst src off => mkApp4 (mkConst ``Insn.jcc32Reg) (jmpCondToExpr cond) (uint8ToExpr dst) (uint8ToExpr src) (int16ToExpr off)
  | .callImm targetPc => mkApp (mkConst ``Insn.callImm) (mkRawNatLit targetPc)
  | .callSyscall hash => mkApp (mkConst ``Insn.callSyscall) (uint32ToExpr hash)
  | .callReg reg => mkApp (mkConst ``Insn.callReg) (uint8ToExpr reg)
  | .exit => mkConst ``Insn.exit

private def bopToExpr : Bop → Expr
  | .add => mkConst ``Bop.add
  | .sub => mkConst ``Bop.sub
  | .mul => mkConst ``Bop.mul
  | .and => mkConst ``Bop.and
  | .or => mkConst ``Bop.or
  | .xor => mkConst ``Bop.xor
  | .lsh => mkConst ``Bop.lsh
  | .rsh => mkConst ``Bop.rsh
  | .arsh => mkConst ``Bop.arsh
  | .div => mkConst ``Bop.div
  | .mod => mkConst ``Bop.mod

private def eToExpr : E → Expr
  | .lit v => mkApp (mkConst ``E.lit) (uint64ToExpr v)
  | .ld w a o => mkApp3 (mkConst ``E.ld) (memWidthToExpr w) (eToExpr a) (mkRawNatLit o)
  | .bin op a b => mkApp3 (mkConst ``E.bin) (bopToExpr op) (eToExpr a) (eToExpr b)

private def testToExpr (t : Test) : Expr :=
  mkApp3 (mkConst ``Test.mk) (jmpCondToExpr t.op) (eToExpr t.a) (eToExpr t.b)

private def stmToExpr : Stm → Expr
  | .skip => mkConst ``Stm.skip
  | .st w a o v => mkApp4 (mkConst ``Stm.st) (memWidthToExpr w) (eToExpr a) (mkRawNatLit o) (eToExpr v)
  | .sys name args => mkApp2 (mkConst ``Stm.sys) (uint32ToExpr name) (listToExpr (mkConst ``E) eToExpr args)
  | .ask name args out => mkApp3 (mkConst ``Stm.ask) (uint32ToExpr name) (listToExpr (mkConst ``E) eToExpr args) (mkRawNatLit out)
  | .refuse n => mkApp (mkConst ``Stm.refuse) (mkRawNatLit n)
  | .seq a b => mkApp2 (mkConst ``Stm.seq) (stmToExpr a) (stmToExpr b)
  | .unless t s => mkApp2 (mkConst ``Stm.unless) (testToExpr t) (stmToExpr s)
  | .loop s t => mkApp2 (mkConst ``Stm.loop) (stmToExpr s) (testToExpr t)
  | .ite t a b => mkApp3 (mkConst ``Stm.ite) (testToExpr t) (stmToExpr a) (stmToExpr b)
  | .call f => mkApp (mkConst ``Stm.call) (mkRawNatLit f)
  | .raw is => mkApp (mkConst ``Stm.raw) (listToExpr (mkConst ``Insn) insnToExpr is)

private def vToExpr : V → Expr
  | .lit v => mkApp (mkConst ``V.lit) (uint64ToExpr v)
  | .ptr r o => mkApp2 (mkConst ``V.ptr) (mkRawNatLit r) (mkRawNatLit o)
  | .old w r o => mkApp3 (mkConst ``V.old) (memWidthToExpr w) (mkRawNatLit r) (mkRawNatLit o)
  | .new k => mkApp (mkConst ``V.new) (mkRawNatLit k)
  | .low w a => mkApp2 (mkConst ``V.low) (memWidthToExpr w) (vToExpr a)
  | .bin op a b => mkApp3 (mkConst ``V.bin) (bopToExpr op) (vToExpr a) (vToExpr b)

private def cellToExpr : Cell → Expr
  | .word w r o v => mkApp4 (mkConst ``Cell.word) (memWidthToExpr w) (mkRawNatLit r) (mkRawNatLit o) (vToExpr v)
  | .gone r o n => mkApp3 (mkConst ``Cell.gone) (mkRawNatLit r) (mkRawNatLit o) (mkRawNatLit n)
  | .tail r o => mkApp2 (mkConst ``Cell.tail) (mkRawNatLit r) (mkRawNatLit o)

private def factToExpr (f : Fact) : Expr :=
  mkApp4 (mkConst ``Fact.mk) (jmpCondToExpr f.op) (vToExpr f.a) (vToExpr f.b) (boolToExpr f.is)

private def listFactTyExpr : Expr :=
  mkApp (mkConst ``List [Level.zero]) (mkConst ``Fact)

private def symToExpr (s : Sym) : Expr :=
  mkApp3 (mkConst ``Sym.mk)
    (listToExpr (mkConst ``Cell) cellToExpr s.cells)
    (listToExpr listFactTyExpr (listToExpr (mkConst ``Fact) factToExpr) s.facts)
    (mkRawNatLit s.given)

private def callToExpr (c : Call) : Expr :=
  mkApp5 (mkConst ``Call.mk)
    (uint32ToExpr c.name)
    (listToExpr (mkConst ``V) vToExpr c.args)
    (listToExpr (mkConst ``Cell) cellToExpr c.cells)
    (mkRawNatLit c.given)
    (listToExpr natPairTyExpr natPairToExpr c.notes)

private def afterToExpr (a : After) : Expr :=
  mkApp3 (mkConst ``After.mk)
    (symToExpr a.sym)
    (listToExpr (mkConst ``Call) callToExpr a.log)
    (listToExpr (mkConst ``Stm) stmToExpr a.rest)

private def actToExpr : Act → Expr
  | .permute => mkConst ``Act.permute
  | .count v => mkApp (mkConst ``Act.count) (mkRawNatLit v)
  | .create p t k len => mkApp4 (mkConst ``Act.create) (mkRawNatLit p) (mkRawNatLit t) (mkRawNatLit k) (mkRawNatLit len)
  | .grow p t k most => mkApp4 (mkConst ``Act.grow) (mkRawNatLit p) (mkRawNatLit t) (mkRawNatLit k) (mkRawNatLit most)
  | .piece b => mkApp (mkConst ``Act.piece) (stmToExpr b)

private def evToExpr (e : Ev) : Expr :=
  mkApp4 (mkConst ``Ev.mk)
    (actToExpr e.act)
    (listToExpr (mkConst ``Cell) cellToExpr e.cells)
    (mkRawNatLit e.given)
    (listToExpr natPairTyExpr natPairToExpr e.notes)

private def trailToExpr (t : Trail) : Expr :=
  mkApp2 (mkConst ``Trail.mk)
    (afterToExpr t.at_)
    (listToExpr (mkConst ``Ev) evToExpr t.evs)

instance : ToExpr Bop where toExpr := bopToExpr; toTypeExpr := mkConst ``Bop
instance : ToExpr E where toExpr := eToExpr; toTypeExpr := mkConst ``E
instance : ToExpr Test where toExpr := testToExpr; toTypeExpr := mkConst ``Test
instance : ToExpr Stm where toExpr := stmToExpr; toTypeExpr := mkConst ``Stm
instance : ToExpr V where toExpr := vToExpr; toTypeExpr := mkConst ``V
instance : ToExpr Cell where toExpr := cellToExpr; toTypeExpr := mkConst ``Cell
instance : ToExpr Fact where toExpr := factToExpr; toTypeExpr := mkConst ``Fact
instance : ToExpr Sym where toExpr := symToExpr; toTypeExpr := mkConst ``Sym
instance : ToExpr Call where toExpr := callToExpr; toTypeExpr := mkConst ``Call
instance : ToExpr After where toExpr := afterToExpr; toTypeExpr := mkConst ``After
instance : ToExpr Act where toExpr := actToExpr; toTypeExpr := mkConst ``Act
instance : ToExpr Ev where toExpr := evToExpr; toTypeExpr := mkConst ``Ev
instance : ToExpr Trail where toExpr := trailToExpr; toTypeExpr := mkConst ``Trail

private def internLeaf (e : Expr) : StateM (Std.HashMap Expr Expr) Expr :=
  modifyGet fun m =>
    match m[e]? with
    | some prev => (prev, m)
    | none => (e, m.insert e e)

private partial def internExprGo (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .app f a =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | n@(.lit (.natVal _)) =>
        let ty := e.getArg! 0
        if ty.isConstOf ``Nat then
          return ← internLeaf n
        else if ty.isConstOf ``UInt64 then
          let fn ← internLeaf (mkConst ``UInt64.ofNat)
          let n' ← internLeaf n
          return ← internLeaf (mkApp fn n')
        else if ty.isConstOf ``UInt32 then
          let fn ← internLeaf (mkConst ``UInt32.ofNat)
          let n' ← internLeaf n
          return ← internLeaf (mkApp fn n')
        else if ty.isConstOf ``UInt16 then
          let fn ← internLeaf (mkConst ``UInt16.ofNat)
          let n' ← internLeaf n
          return ← internLeaf (mkApp fn n')
        else if ty.isConstOf ``UInt8 then
          let fn ← internLeaf (mkConst ``UInt8.ofNat)
          let n' ← internLeaf n
          return ← internLeaf (mkApp fn n')
      | _ => pure ()
    let f' ← internExprGo f
    let a' ← internExprGo a
    internLeaf (mkApp f' a')
  | _ => internLeaf e

/-- The value of a term, evaluated and written out as a kernel `Expr` via `Lean.ToExpr`. Nothing takes it for the value but a proof that says so. -/
elab "written% " t:term : term <= ty => do
  let val ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let val ← instantiateMVars val
  let e ← Meta.mkAppM ``Lean.toExpr #[val]
  synthesizeSyntheticMVarsNoPostponing
  let r ← unsafe Meta.evalExpr Expr (mkConst ``Expr) (← instantiateMVars e)
  return (internExprGo r).run' {}

end WrittenToExpr

variable {who : Nat → Nat}

/-- What a handler may take for granted of the memory that it begins with. -/
theorem ground (B : Began g0 g c A L D l) {K : List Nat} (lt : ∀ i ∈ K, i < c) : Ground ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regionsOf K who) := by
  have few := B.walked.few
  refine ⟨fun r hr h1 h2 => ?_, fun r hr h1 h2 => ?_⟩
  · rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · have := lt i hi
      show aData + ((g.load .b8 (.ofNat (baseOf A D l (i + 1) + aLen))).getD 0).toNat ≤ extOf L (i + 1)
      rw [base_acct (by omega), show g.load .b8 (.ofNat (A i + aLen)) = some (.ofNat (L i)) from B.walked.walk.len i (by omega)]
      have := B.walked.walk.most i (by omega); simp only [maxLen] at this
      rw [Option.getD_some, lit_toNat (by omega)]
      unfold extOf rData rProg; rw [ite_eq_right (by omega)]
      show aData + L i ≤ aData + L i + growth; omega
  · rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · have := lt i hi
      show input ≤ baseOf A D l (i + 1)
      rw [base_acct (by omega)]; have := B.walked.walk.low i (by omega); omega

/-- The shape that the accounts have is one of those that the first tests leave. -/
theorem shapesBut_there (B : Began g0 g c A L D l) {K : List Nat} (nd : K.Nodup) (lt : ∀ i ∈ K, i < c) {ps : List (Nat × Nat)} (mem : ∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K) {h : Stm} {k d r : Nat}
    (first : ∃ r' q t, h = .seq (must r' q) (.seq (Crossing.apart r ps) t)) (x : h.eval S statements (k + 1) d g = .ok g') :
    ∃ w ∈ shapesBut (ps.map fun p => (K.idxOf p.1, K.idxOf p.2)) K.length, SameOf K A (whoAt K w) := by
  obtain ⟨r', q', t, rfl⟩ := first
  obtain ⟨u, e0, e1⟩ := Res.bind_ok x
  obtain ⟨-, rfl⟩ := must_ok e0
  obtain ⟨u, e1, -⟩ := Res.bind_ok e1
  have no := (apart_first B (fun p hp => ⟨lt _ (mem p hp).1, lt _ (mem p hp).2⟩) e1).2
  exact shapedIn (shapesBut (ps.map fun p => (K.idxOf p.1, K.idxOf p.2)) K.length) A nd (shapedBut (fun n => A (K.getD n 0)) K.length fun p hp _ _ => by
    obtain ⟨p, hq, rfl⟩ := List.mem_map.1 hp
    have at_ : ∀ {i}, i ∈ K → K.getD (K.idxOf i) 0 = i := fun {i} h => by
      have lt := List.idxOf_lt_length_iff.2 h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_idxOf lt]
    show A (K.getD (K.idxOf p.1) 0) ≠ A (K.getD (K.idxOf p.2) 0)
    rw [at_ (mem p hq).1, at_ (mem p hq).2]; exact no p hq)

theorem Test.not_val {t : Test} {m : GuestMem} (is : t.op = .eq ∨ t.op = .ne) (h : t.val m = some false) : t.not.val m = some true := by
  obtain ⟨op, x, y⟩ := t
  simp only [Test.val, Test.not, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨u, hu, v, hv, e⟩ := h
  refine ⟨u, hu, v, hv, ?_⟩
  rcases is with rfl | rfl <;> simp_all [evalJcc64]

/-- The text past the branch that is number `i` of `l`, for what it tests holds, and the text through it. -/
def pastBranch (i : Nat) (l : List Stm) : List Stm := match l[i]? with
  | some (.unless t _) => l.take i ++ must 0 t :: l.drop (i + 1)
  | _ => []
def throughBranch (i : Nat) (l : List Stm) : List Stm := match l[i]? with
  | some (.unless t b) => l.take i ++ must 0 t.not :: (b.list ++ l.drop (i + 1))
  | _ => []
def isBranch (i : Nat) (l : List Stm) : Bool := match l[i]? with
  | some (.unless t _) => decide (t.op = .eq) || decide (t.op = .ne)
  | _ => false

/-- A branch is passed by, or gone through. -/
theorem Runs.either {fs : List Stm} {i : Nat} {l : List Stm} (is : isBranch i l = true) (h : Runs S fs l g g') : Runs S fs (pastBranch i l) g g' ∨ Runs S fs (throughBranch i l) g g' := by
  unfold isBranch at is
  split at is
  · rename_i t b e
    unfold pastBranch throughBranch
    rw [e]
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    have cut : l = l.take i ++ .unless t b :: l.drop (i + 1) := by rw [← e, List.getElem_cons_drop, List.take_append_drop]
    rw [cut] at h
    obtain ⟨m, r1, r2⟩ := Runs.cut h
    obtain ⟨n, d, u, e, r3⟩ := Runs.cons r2
    rcases unless_ok e with ⟨t1, eu⟩ | ⟨t1, e1⟩
    · rw [eu] at r3
      exact .inl (r1.join ⟨n + 1, d, m, by
        show (match t.val m with | none => Res.no | some true => .ok m | some false => .no) = _
        rw [t1], r3⟩)
    · refine .inr (r1.join ⟨n + 1, d, m, ?_, (Runs.list ⟨n + 1, d, u, e1, rfl⟩).join r3⟩)
      show (match t.not.val m with | none => Res.no | some true => .ok m | some false => .no) = _
      rw [Test.not_val (by simpa [beq_iff_eq] using is) t1]
  · cases is

/-- The text with every sequence in it taken apart, those that are parts of others too. -/
def Stm.flat : Stm → List Stm
  | .seq a b => a.flat ++ b.flat
  | s => [s]
theorem Runs.flat {fs : List Stm} : ∀ {l : List Stm} {g g' : GuestMem}, Runs S fs l g g' → Runs S fs (l.flatMap Stm.flat) g g'
  | [], _, _, h => h
  | s :: l, _, _, h => by
    obtain ⟨m, a, b⟩ := Runs.cut (a := [s]) (b := l) h
    exact (one a).join (Runs.flat b)
where one : ∀ {s : Stm} {g g' : GuestMem}, Runs S fs [s] g g' → Runs S fs s.flat g g'
  | .seq _ _, _, _, h => by
    obtain ⟨m, a, b⟩ := Runs.cut (a := [_]) (b := [_]) h.seq
    exact (one a).join (one b)
  | .skip, _, _, h | .st .., _, _, h | .sys .., _, _, h | .ask .., _, _, h | .refuse _, _, _, h | .unless .., _, _, h | .loop .., _, _, h | .ite .., _, _, h | .call _, _, _, h | .raw _, _, _, h => h

/-- **A handler that is run in stages**, in each of the ways through it. -/
theorem endsAs_stages (T : Tidy' S) (Y : SystemDoes S) {K : List Nat} (nd : K.Nodup) {ps : List (Nat × Nat)} (mem : ∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K) {J : (Nat → Nat) → List Join} {h : Stm} {n r : Nat}
    {good : (Nat → Nat) → Trail → Bool} (first : ∃ r' q t, h = .seq (must r' q) (.seq (Crossing.apart r ps) t)) (ways : List Staged)
    (all : ∀ {g g' : GuestMem}, Runs S statements h.list g g' → ∃ y ∈ ways, Runs S statements y.text g g')
    (e : ∀ y ∈ ways, ∀ w ∈ shapesBut (ps.map fun p => (K.idxOf p.1, K.idxOf p.2)) K.length, stagesOk K J n y good w = true) : EndsAs S K h good := by
  intro g0 g g' c D l N A L B lt x
  obtain ⟨w, hw, q⟩ := shapesBut_there B nd lt mem first x
  obtain ⟨y, hy, x⟩ := all (Runs.list (Runs.one x))
  have e := e y hy w hw
  simp only [stagesOk, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨text, fit⟩, e⟩ := e
  split at e
  · rename_i outs ho
    -- The state that it begins with.
    obtain ⟨o0, h0, ε, eb, ex, e0, H, -⟩ := sweepOf_ran T Y B lt q (J := []) (n := 1) (ss := []) rfl (rfl : Runs S statements [] g g)
    cases List.mem_singleton.1 h0
    have gd : Ground ε (regionsOf K (whoAt K w)) := by
      have := ground (who := whoAt K w) B lt
      exact ⟨by have := this.long; unfold Env.Long Env.at_ at *; rw [eb, ex, e0]; exact this, by rw [eb]; exact this.low⟩
    obtain ⟨o, hm, ε2, b1, b2, b3, H2, lg, v2⟩ := stages_ok T Y _ (mem_regionsOf.2 (.inl rfl)) fit ho (List.mem_singleton_self _) rfl H gd (fun _ h => by cases h) (by rw [text]; exact x)
    have a := List.all_eq_true.mp e o hm
    rw [not_absurd H2, Bool.or_false] at a
    exact ⟨_, o, ε2, q, a, b1.trans eb, b2.trans ex, b3.trans e0, H2, (by rw [lg]; exact fun _ h => nomatch h), v2⟩
  · cases e
end
#assert_std_axioms comesTo.more comesTo.ok Runs.either cut_ok stages_ok endsAs_stages
end SolanaLift.Vault

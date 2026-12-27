-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.TokenCalls

/-!
# Running a handler through its loops

`goes` of `System` stops at a loop, at a write whose address is no constant, and at a word that was read from such an address. `sweep` does not:

* a loop, a branch whose two ways come together again, or a piece of the text whose words are not needed after it, is run once from a state that forgets what it may write (`Join`), and must write no more than that;
* a write at an index is one somewhere in the bytes that the index can reach (`wide`);
* a word that is not known gets a name when it is stored, and after that it is one word (`Sym.give`);
* a transfer, a call of a token program, and the hash of long data, are gone through as the other calls are.

`sweep_sound`: the memory that a handler ends with is one of the states that the run comes to.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- A loop, a branch or a sequence, the bytes it may write, the words that are named after a sequence and where a loop begins again, and whether its test was asked right before it: then it holds at the head of every round. `told`: a sequence is noted
among what the run did (`Act.piece`), for who has a theorem about it. -/
structure Join where
  stm : Stm
  outs : List Span
  names : List (Nat × Nat) := []
  kept : Bool := false
  told : Bool := false

/-- The cell is of these bytes. -/
def Span.has (x : Span) : Cell → Bool
  | .word w r o _ => x.r == r && decide (x.o ≤ o) && decide (o + size w ≤ match x.n with | some n => x.o + n | none => room r)
  | .gone r o n => x.r == r && decide (x.o ≤ o) && decide (o + n ≤ match x.n with | some n => x.o + n | none => room r)
  | .tail r o => x.r == r && decide (x.o ≤ o) && x.n.isNone && decide (o ≤ room r)

/-- What was done, with a sequence that was run by itself from the state `s`, if that is to be told. -/
def Join.tell (j : Join) (s : Sym) (evs : List Ev) : List Ev := if j.told then ⟨.piece j.stm, s.cells, s.given, j.names⟩ :: evs else evs

/-- What `l` has before `cs` is all of the bytes `outs`. -/
def within (outs : List Span) (cs l : List Cell) : Bool :=
  let n := l.length - cs.length
  decide (l.drop n = cs) && (l.take n).all fun c => outs.any (·.has c)

/-- The words before the statement's own that the hash of long data has for its own. -/
def absorbOuts : List Span := [⟨0, lanes - heap, some 480⟩]

/-- The transfer that is to be made in this state: from whom, to whom, how much. -/
def toMove (U : List Nat) (cells : List Cell) : Option (Nat × Nat × V) :=
  match Sym.look .b8 0 (metasAt - heap) cells, Sym.look .b8 0 (metasAt + 16 - heap) cells, Sym.look .b8 0 (ixData + 4 - heap) cells with
  | some (.ptr p _), some (.ptr t _), some v =>
    if transfers p t v ⟨⟨cells, [], 0⟩, [], [transferCall]⟩ && decide (0 ∈ U ∧ p ∈ U ∧ t ∈ U ∧ 1 ≤ p ∧ p ≤ 32 ∧ 1 ≤ t ∧ t ≤ 32 ∧ p ≠ t) then some (p, t, v) else none
  | _, _, _ => none

def moveOuts (p t : Nat) : List Span := [⟨0, infosAt - heap, some 112⟩, ⟨p, aLamports, some 8⟩, ⟨t, aLamports, some 8⟩]

/-- The account that is to be assigned in this state. -/
def toAssign (U : List Nat) (cells : List Cell) : Option Nat :=
  match Sym.look .b8 0 (metasAt - heap) cells with
  | some (.ptr a _) => if assigns a cells = true ∧ 0 ∈ U ∧ a ∈ U ∧ 1 ≤ a ∧ a ≤ 32 then some a else none
  | _ => none

def assignOuts (a : Nat) : List Span := [⟨0, infosAt - heap, some 56⟩, ⟨a, aOwner, some 48⟩]

/-- After a transfer of `v` from who had `x` to who had `y`. -/
def moved (s : Sym) (p t : Nat) (x y v : V) : Sym :=
  ⟨.word .b8 p aLamports (.bin .sub x v) :: .word .b8 t aLamports (.bin .add y v) :: s.cells, [⟨.le, v, x, true⟩] :: [⟨.le, v, .bin .sub (.lit 0xffffffffffffffff) y, true⟩] :: s.facts, s.given⟩

/-- What a call of the runtime writes, when its places are known and no more is. -/
def looseOuts (U : List Nat) (s : Sym) (name : UInt32) (args : List E) : Option (List Span) :=
  if name = sysMemset ∨ name = sysMemcpy then
    match args with
    | [d, _, n] => (d.sym U s.cells).bind fun p => (n.sym U s.cells).bind fun u => (u.most s.facts 6).bind fun m => (wide U s.facts p 0 m).map fun x => [x]
    | _ => none
  else (outArgs name).bind fun l => l.mapM fun (i, n) => (args[i]?).bind fun e => (e.sym U s.cells).bind fun p => wide U s.facts p 0 n

/-- Every name that is used was given. -/
def Trail.tight (a : Trail) : Bool := a.at_.sym.scoped && a.at_.log.all (·.scoped a.at_.sym.given) && a.evs.all (·.scoped a.at_.sym.given)

/-- A test as a fact of a state. -/
def factOf (U : List Nat) (cs : List Cell) (t : Test) (b : Bool) : List (List Fact) := match t.a.sym U cs, t.b.sym U cs with
  | some x, some y => [[⟨t.op, x, y, b⟩]]
  | _, _ => []

/-- What is left, with its first statement no longer a sequence. -/
def front : Nat → List Stm → List Stm
  | n + 1, .seq a b :: k => front n (a :: b :: k)
  | _, k => k

/-- A loop right after a check of its own test. -/
def keptLoop (J : List Join) (t : Test) (b : Stm) (k : List Stm) : Option (Join × Stm × List Stm) :=
  match b, front 4 k with
  | .refuse _, .loop b' t' :: k' => if t = t' then (J.find? fun j => j.stm = .loop b' t').bind fun j => if j.kept then some (j, b', k') else none else none
  | _, _ => none

/-- The state at the head of a round. -/
def Join.head (j : Join) (s : Sym) : Sym := j.names.foldl (fun s x => s.give x.1 x.2) (s.lose j.outs)

def Join.fits (U : List Nat) (j : Join) : Bool := j.outs.all (·.fits U) && j.names.all fun x => U.contains x.1 && decide (x.2 + 8 ≤ room x.1)

/-- Who pays for what account, where one is made. -/
def Act.made : Act → Option (Nat × Nat)
  | .create p t _ _ | .grow p t _ _ => some (p, t)
  | _ => none

/-- An account that was made was empty, and who paid for it has no data. -/
def Trail.learn (U : List Nat) (b : Trail) : Trail :=
  match b.evs with
  | e :: _ => match e.act.made with
    | some (p, t) => match Sym.look .b8 t aLen e.cells, Sym.look .b8 p aLen e.cells with
      | some v, some u => if t ∈ U ∧ aLen + 8 ≤ room t ∧ p ∈ U ∧ aLen + 8 ≤ room p then
          { b with at_ := { b.at_ with sym := { b.at_.sym with facts := [⟨.eq, v, .lit 0, true⟩] :: [⟨.eq, u, .lit 0, true⟩] :: b.at_.sym.facts } } } else b
      | _, _ => b
    | none => b
  | _ => b

/-- The account that `createF` is to make in this state, of a size that is no constant but has a bound. -/
def toGrow (U : List Nat) (s : Sym) : Option (Nat × Nat × Nat × Nat) :=
  let l (o : Nat) := Sym.look .b8 0 (o - heap) s.cells
  match l idAt, l cPayer, l cTarget, l cSeeds, l cLen with
  | some (.ptr i 0), some (.ptr p 0), some (.ptr t 0), some (.lit k), some v => (v.most s.facts 6).bind fun m =>
    if i = rProg ∧ p ≠ t ∧ 1 ≤ p ∧ p ≤ 32 ∧ 1 ≤ t ∧ t ≤ 32 ∧ m ≤ growth ∧ (0 ∈ U ∧ rProg ∈ U ∧ p ∈ U ∧ t ∈ U) ∧ Sym.look .b8 p aLen s.cells = some (.old .b8 p aLen) ∧
      createRuns p t k.toNat (.old .b8 0 (cLen - heap)) = true then some (p, t, k.toNat, m) else none
  | _, _, _, _, _ => none

/-- The state after such an account is made. -/
def grown (b : Trail) (k : List Stm) : Nat × Nat × Nat × Nat → Trail := fun (p, t, n, m) =>
  let s := b.at_.sym
  let s' := s.over (createOuts p t m) (createNotes p t)
  ⟨⟨{ s' with cells := .word .b8 0 (idAt - heap) (.ptr rProg 0) :: s'.cells }, b.at_.log, k⟩, ⟨.grow p t n m, s.cells, s.given, createNotes p t⟩ :: b.evs⟩

/-- Who is to pay for an account is that account. -/
def selfPaid (cells : List Cell) : Bool := match Sym.look .b8 0 (cPayer - heap) cells, Sym.look .b8 0 (cTarget - heap) cells with
  | some x, some y => decide (x = y)
  | _, _ => false

/-- `fs` has that the two words are the same, and the fact says that they are not. -/
def refuted (fs : List (List Fact)) : Fact → Bool
  | ⟨.ne, u, v, true⟩ => fs.any fun m => match m with
    | [⟨.eq, x, y, true⟩] => decide (x = u ∧ y = v)
    | _ => false
  | _ => false

/-- One of the facts `l` says of a word that it is another constant than one of `fs` does, or that it is not itself; or of words that they are not all the same, which `fs` says that they are. -/
def clash (l fs : List (List Fact)) : Bool := l.any fun c => c.all (refuted fs) || match c with
  | [⟨.ne, u, v, true⟩] => decide (u = v)
  | [⟨.eq, v, .lit x, true⟩] => fs.any fun m => match m with
    | [⟨.eq, u, .lit y, true⟩] => x != y && decide (u = v)
    | _ => false
  | _ => false

def sweep (U : List Nat) (J : List Join) : Nat → Trail → Option (List Trail)
  | 0, _ => none
  | n + 1, a =>
    let s := a.at_.sym
    let go (s' : Sym) (k : List Stm) : Option (List Trail) := sweep U J n ⟨⟨s', a.at_.log, k⟩, a.evs⟩
    match a.at_.rest with
    | [] => some [a]
    | .skip :: k => go s k
    | .refuse _ :: _ => some []
    | .seq x y :: k =>
      match J.find? (fun j => j.stm = .seq x y) with
      | some j => if j.fits U then
          (sweep U J n ⟨⟨s, [], [x, y]⟩, []⟩).bind fun l => if l.all fun o => within j.outs s.cells o.at_.sym.cells then sweep U J n ⟨⟨j.head s, a.at_.log, k⟩, j.tell s a.evs⟩ else none
        else none
      | none => go s (x :: y :: k)
    | .st w e o v :: k => (e.sym U s.cells).bind fun p =>
      match locOf U w p o with
      | some (r, q) => if r ≤ 32 then
          match v.sym U s.cells with
          | some v => go { s with cells := .word w r q v :: s.cells } k
          | none => if w = .b8 then go ((s.lose [⟨r, q, some 8⟩]).give r q) k else go (s.lose [⟨r, q, some (size w)⟩]) k
        else none
      | none => (wide U s.facts p o (size w)).bind fun x => go (s.lose [x]) k
    | .unless t b :: k =>
      match keptLoop J t b k with
      | some (j, b', k') => if j.fits U then
          (sweep U J n ⟨⟨{ j.head s with facts := factOf U (j.head s).cells t true ++ (j.head s).facts }, [], [b']⟩, []⟩).bind fun l =>
            if l.all fun o => within j.outs s.cells o.at_.sym.cells then go (j.head s) k' else none
        else none
      | none =>
      match J.find? (fun j => j.stm = .unless t b) with
      | some j => if j.outs.all (·.fits U) then
          (sweep U J n ⟨⟨s, [], [b]⟩, []⟩).bind fun l => if l.all fun o => within j.outs s.cells o.at_.sym.cells then go (s.lose j.outs) k else none
        else none
      | none =>
        match (Stm.unless t b).asks with
        | some cs =>
          let l := cs.filterMap fun c => (found U s.cells c).getD none
          if l.contains [] || clash l s.facts then some [] else go { s with facts := l ++ s.facts } k
        | none =>
          match t.a.sym U s.cells, t.b.sym U s.cells with
          | some (.lit u), some (.lit v) => if evalJcc64 t.op u v then go s k else go s (b :: k)
          | _, _ => (go { s with facts := factOf U s.cells t true ++ s.facts } k).bind fun yes =>
            (go { s with facts := factOf U s.cells t false ++ s.facts } (b :: k)).map fun no => yes ++ no
    | .loop b t :: k => (J.find? (fun j => j.stm = .loop b t)).bind fun j =>
      if j.fits U then
        (sweep U J n ⟨⟨j.head s, [], [b]⟩, []⟩).bind fun l => if l.all fun o => within j.outs s.cells o.at_.sym.cells then go (j.head s) k else none
      else none
    | .call f :: k =>
      if f = fAbsorb then
        match Sym.look .b8 0 (sPos - heap) s.cells with
        | some v => match v.most s.facts 6 with
          | some m => if 0 ∈ U ∧ m < rate then
              let s' := (s.lose absorbOuts).give 0 (sPos - heap)
              go { s' with facts := [⟨.lt, .new s.given, .lit (.ofNat rate), true⟩] :: s'.facts } k
            else none
          | none => none
        | none => none
      else if f = fCreate ∧ selfPaid s.cells = true ∧ 0 ∈ U then some []
      else if f = fPermute ∨ f = fCreate ∨ f = fCount then ((next U a).or (if f = fCreate then (toGrow U s).map (grown a k) else none)).bind fun b =>
          let b := b.learn U; if clash (b.at_.sym.facts.take 2) (b.at_.sym.facts.drop 2) then some [] else sweep U J n b
      else (statements[f]?).bind fun b => go s (b :: k)
    | .sys name args :: k =>
      match (tokenCall? name args).bind (tokenOf U s) with
      | some outs => go (s.lose outs) k
      | none =>
      if Stm.sys name args = transferCall then
        (toMove U s.cells).bind fun (p, t, v) =>
          let s' := s.lose (moveOuts p t)
          match Sym.look .b8 p aLamports s.cells, Sym.look .b8 t aLamports s.cells with
          | some x, some y => go (moved s' p t x y v) k
          | _, _ => go ((s'.give p aLamports).give t aLamports) k
      else if Stm.sys name args = assignCall then (toAssign U s.cells).bind fun x => go { (s.lose (assignOuts x)).give x aLamports with cells := .word .b8 x aLen (.old .b8 x aLen) :: ((s.lose (assignOuts x)).give x aLamports).cells } k
      else match next U a with
        | some b => sweep U J n b
        | none => (looseOuts U s name args).bind fun outs => go (s.lose outs) k
    | .raw _ :: _ | .ask .. :: _ | .ite .. :: _ => none

/-! ## It is sound -/

section
variable {ε : Env} {U : List Nat} {s : Sym} {g g' : GuestMem} {S : Runtime}

/-- What is asked of the memory that a handler begins with. -/
structure Ground (ε : Env) (U : List Nat) : Prop where
  long : ε.Long U
  low : ∀ r ∈ U, 1 ≤ r → r ≤ 32 → input ≤ ε.base r

theorem Ground.grows {ε' : Env} {n : Nat} (h : Ground ε U) (G : ε.Grows ε' n) : Ground ε' U :=
  ⟨by have := h.long; unfold Env.Long Env.at_ at *; rw [G.base, G.ext, G.g0]; exact this, by rw [G.base]; exact h.low⟩

/-- One of the states is what the memory is, by names that agree on those that were given before. -/
def Comes (S : Runtime) (U : List Nat) (ε : Env) (n : Nat) (outs : List Trail) (g' : GuestMem) : Prop :=
  ∃ o ∈ outs, ∃ ε', ε.Grows ε' n ∧ Holds ε' U o.at_.sym g' ∧ (∀ c ∈ o.at_.log, c.holds S ε' U) ∧ ∀ e ∈ o.evs, e.holds S ε' U

theorem Comes.from {ε₁ : Env} {n m : Nat} {outs : List Trail} (G : ε.Grows ε₁ n) (le : n ≤ m) (h : Comes S U ε₁ m outs g') : Comes S U ε n outs g' := by
  obtain ⟨o, ho, ε', G', r⟩ := h
  exact ⟨o, ho, ε', G.trans G' le, r⟩

theorem Span.has_look {x : Span} {c : Cell} (h : x.has c = true) {w : MemWidth} {r o : Nat} (f : x.off r o w = true) (l : List Cell) : Sym.look w r o (c :: l) = Sym.look w r o l := by
  have sw := size_pos w
  obtain ⟨q, p, n⟩ := x
  cases c with
  | word w' r' o' v =>
    have sw' := size_pos w'
    simp only [Span.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    by_cases e : r = q
    · subst e
      have d : off_ o (size w) o' (size w') = true := by
        cases n <;> simp [Span.off, off_] at f h2 ⊢ <;> omega
      have n1 : ¬ (o = o' ∧ w = w') := by rintro ⟨rfl, rfl⟩; simp only [off_, Bool.or_eq_true, decide_eq_true_eq] at d; omega
      simp [Sym.look_word, Sym.look_gone, Sym.look_tail, n1, d]
    · simp [Sym.look_word, Sym.look_gone, Sym.look_tail, e]
  | gone r' o' k =>
    simp only [Span.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    by_cases e : r = q
    · subst e
      have d : off_ o (size w) o' k = true := by
        cases n <;> simp [Span.off, off_] at f h2 ⊢ <;> omega
      simp [Sym.look_word, Sym.look_gone, Sym.look_tail, d]
    · simp [Sym.look_word, Sym.look_gone, Sym.look_tail, e]
  | tail r' o' =>
    simp only [Span.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨rfl, h1⟩, rfl⟩, -⟩ := h
    by_cases e : r = q
    · subst e
      have d : o + size w ≤ o' := by simp [Span.off] at f; omega
      simp [Sym.look_word, Sym.look_gone, Sym.look_tail, d]
    · simp [Sym.look_word, Sym.look_gone, Sym.look_tail, e]

theorem Span.has_range (L : Lay ε.base ε.ext U) {x : Span} (fx : x.fits U = true) {c : Cell} (h : x.has c = true) :
    (x.range ε.base ε.ext).1 ≤ (c.range ε.base ε.ext).1 ∧ ((c.range ε.base ε.ext).1 + (c.range ε.base ε.ext).2 ≤ (x.range ε.base ε.ext).1 + (x.range ε.base ε.ext).2) := by
  obtain ⟨q, p, n⟩ := x
  simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at fx
  have := L.wide q fx.1.1
  cases c with
  | tail r o =>
    simp only [Span.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨rfl, h1⟩, rfl⟩, h3⟩ := h
    simp only [Span.range, Span.cell, Cell.range]; omega
  | word | gone =>
    simp only [Span.has, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    cases n <;> simp only [Span.range, Span.cell, Cell.range] at * <;> omega

/-- What was written within some bytes is forgotten with them. -/
theorem absorbs {o : Sym} (H : Holds ε U o g) {outs : List Span} (fit : outs.all (·.fits U) = true) (w : within outs s.cells o.cells = true) (f : ∀ l ∈ s.facts, ∃ f ∈ l, f.holds ε) :
    Holds ε U (s.lose outs) g := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at w
  obtain ⟨e, w⟩ := w
  have split_ : o.cells = o.cells.take (o.cells.length - s.cells.length) ++ s.cells := by
    conv => lhs; rw [← List.take_append_drop (o.cells.length - s.cells.length) o.cells, e]
  generalize o.cells.take (o.cells.length - s.cells.length) = new at split_ w
  refine ⟨H.flat, H.flat0, H.lay, fun w' r p v hr hp hl x hx => ?_, ?_, f⟩
  · obtain ⟨h1, h2⟩ := look_lose hl
    refine H.reads w' r p v hr hp ?_ x hx
    rw [split_]
    clear split_ e
    induction new with
    | nil => exact h1
    | cons c new ih =>
      simp only [List.all_cons, Bool.and_eq_true] at w
      obtain ⟨y, hy, hc⟩ := List.any_eq_true.1 w.1
      rw [List.cons_append, Span.has_look hc (h2 y hy)]
      exact ih w.2
  · refine H.frame.widen fun y hy => ?_
    rw [split_] at hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    simp only [Sym.lose, List.map_append, List.map_map, List.mem_append]
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨y, hy, k⟩ := List.any_eq_true.1 (List.all_eq_true.mp w c hc)
      exact ⟨_, .inl (List.mem_map.2 ⟨y, hy, rfl⟩), Span.has_range H.lay (List.all_eq_true.mp fit y hy) k⟩
    · exact ⟨_, .inr (List.mem_map.2 ⟨c, hc, rfl⟩), Nat.le_refl _, Nat.le_refl _⟩

theorem Holds.forget (H : Holds ε U s g) {outs : List Span} (fit : outs.all (·.fits U) = true) : Holds ε U (s.lose outs) g :=
  H.lose fit ((Keeps.refl (W := []) H.flat).mono fun _ h => by cases h)

theorem Holds.facts_scoped {ε' : Env} (sc : s.scoped = true) (G : ε.Grows ε' s.given) (H : ∀ l ∈ s.facts, ∃ f ∈ l, f.holds ε) : ∀ l ∈ s.facts, ∃ f ∈ l, f.holds ε' := fun l hl => by
  simp only [Sym.scoped, Bool.and_eq_true] at sc
  obtain ⟨f, hf, q⟩ := H l hl
  have b := List.all_eq_true.mp (List.all_eq_true.mp sc.2 l hl) f hf
  simp only [Bool.and_eq_true] at b
  refine ⟨f, hf, ?_⟩
  unfold Fact.holds at q ⊢
  rwa [G.val b.1, G.val b.2]

theorem Holds.grow {ε' : Env} (H : Holds ε U s g) (sc : s.scoped = true) (G : ε.Grows ε' s.given) : Holds ε' U s g := by
  simp only [Sym.scoped, Bool.and_eq_true] at sc
  exact G.holds H sc.1 sc.2

/-- A fact of a state is one of the memory. -/
theorem factOf_ok (H : Holds ε U s g) {t : Test} {b : Bool} (h : t.val g = some b) : ∀ l ∈ factOf U s.cells t b, ∃ f ∈ l, f.holds ε := fun l hl => by
  unfold factOf at hl
  split at hl
  · rename_i x y hx hy
    cases List.mem_singleton.1 hl
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, z, hz, h⟩ := h
    show evalJcc64 _ (x.val ε) (y.val ε) = b
    rw [← E.sym_val H hx hu, ← E.sym_val H hy hz]; exact h
  · cases hl

theorem unless_ran {t : Test} {b : Stm} {k : List Stm} (r : Runs S statements (.unless t b :: k) g g') :
    (t.val g = some true ∧ Runs S statements k g g') ∨ (t.val g = some false ∧ ∃ n d m, b.eval S statements (n + 1) d g = .ok m ∧ Runs S statements k m g') := by
  obtain ⟨n, d, m, e, r'⟩ := r.cons
  rcases unless_ok e with ⟨q, e⟩ | ⟨q, e⟩
  · exact .inl ⟨q, e ▸ r'⟩
  · exact .inr ⟨q, n, d, m, e, r'⟩

/-- What is known not to hold is found so; what is not known says nothing. -/
theorem told_ok (H : Holds ε U s g) {cs : List (List Test)} (h : ∀ c ∈ cs, ∃ t ∈ c, t.val g = some true) :
    ∀ l ∈ cs.filterMap (fun c => (found U s.cells c).getD none), ∃ f ∈ l, f.holds ε := fun l hl => by
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hl
  cases q : found U s.cells c with
  | none => rw [q] at e; cases e
  | some r => rw [q] at e; exact found_ok H q (h c hc) l e

theorem fits_one {x : Span} (h : x.fits U = true) : [x].all (·.fits U) = true := by simp [h]

/-- A word that is not known, or bytes of one, stored at a place. -/
theorem stored (H : Holds ε U s g) {w : MemWidth} {a : UInt64} {v : UInt64} {x : Span} (fx : x.fits U = true) (h1 : (x.range ε.base ε.ext).1 ≤ a.toNat)
    (h2 : a.toNat + size w ≤ (x.range ε.base ε.ext).1 + (x.range ε.base ε.ext).2) (h : g.store w a v = some g') : Holds ε U (s.lose [x]) g' :=
  H.lose (fits_one fx) ((store_keeps H.flat h).widen fun y hy => by cases List.mem_singleton.1 hy; exact ⟨_, List.mem_singleton_self _, h1, h2⟩)

theorem gives_named (H : Holds ε U s g) (sc : s.scoped = true) (l : List (Nat × Nat)) (ok : ∀ x ∈ l, x.1 ∈ U ∧ x.2 + 8 ≤ room x.1) :
    ∃ ε', ε.Grows ε' s.given ∧ Holds ε' U (l.foldl (fun s x => s.give x.1 x.2) s) g ∧ s.given ≤ (l.foldl (fun s x => s.give x.1 x.2) s).given := by
  obtain ⟨ε', G, H', -, n, -⟩ := gives_ok l H sc ok
  exact ⟨ε', G, H', by rw [n]; exact Nat.le_add_right _ _⟩

theorem st_ran {w : MemWidth} {e v : E} {o : Nat} {k : List Stm} (r : Runs S statements (.st w e o v :: k) g g') :
    ∃ p x m, e.val g = some p ∧ v.val g = some x ∧ g.store w (p + off (.ofNat o)) x = some m ∧ Runs S statements k m g' := by
  obtain ⟨n, d, m, e, r⟩ := r.cons
  have e := Res.of_ok e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨p, hp, x, hx, h⟩ := e
  exact ⟨p, x, m, hp, hx, h, r⟩

theorem looseOuts_ok (T : Tidy' S) (H : Holds ε U s g) {name : UInt32} {args : List E} {outs : List Span} (h : looseOuts U s name args = some outs) {vs : List UInt64} {m : GuestMem} (hv : vals g args = some vs)
    (hs : S name vs g = some (0, m)) : outs.all (·.fits U) = true ∧ Keeps (outs.map (·.range ε.base ε.ext)) g m := by
  have sum : ∀ {p : V} {n : Nat} {x : Span}, wide U s.facts p 0 n = some x → x.fits U = true ∧ (x.range ε.base ε.ext).1 ≤ (p.val ε).toNat ∧ (p.val ε).toNat + n ≤ (x.range ε.base ε.ext).1 + (x.range ε.base ε.ext).2 := fun h => by
    have := wide_ok H.lay H.flat0 H.facts h
    rwa [off_zero, UInt64.add_zero] at this
  unfold looseOuts at h
  split at h
  · rename_i nm
    split at h
    · rename_i d x n
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, u, hu, b, hb, y, hy, rfl⟩ := h
      simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨d', hd, _, ⟨x', hx, _, ⟨n', hn, _, z, rfl⟩, rfl⟩, rfl⟩ := hv
      cases z
      have K := T.moves name _ _ _ g 0 m nm H.flat hs
      rw [E.sym_val H hp hd, E.sym_val H hu hn] at K
      have := V.most_ok H.flat0 H.facts _ _ _ hb
      obtain ⟨f, h1, h2⟩ := sum hy
      exact ⟨fits_one f, K.widen fun z hz => by cases List.mem_singleton.1 hz; exact ⟨_, List.mem_singleton_self _, h1, by simp only; omega⟩⟩
    · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, h⟩ := h
    have K := T.tidy name _ l g 0 m H.flat hl hs
    have each : ∀ (l : List (Nat × Nat)) (outs : List Span), l.mapM (fun (i, n) => (args[i]?).bind fun e => (e.sym U s.cells).bind fun p => wide U s.facts p 0 n) = some outs →
        outs.all (·.fits U) = true ∧ ∀ y ∈ l, ∃ x ∈ outs, (x.range ε.base ε.ext).1 ≤ ((vs.getD y.1 0)).toNat ∧ (vs.getD y.1 0).toNat + y.2 ≤ (x.range ε.base ε.ext).1 + (x.range ε.base ε.ext).2 := by
      intro l
      induction l with
      | nil => intro outs h; cases h; exact ⟨rfl, fun _ h => by cases h⟩
      | cons y l ih =>
        intro outs h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨x, ⟨e, he, p, hp, hx⟩, xs, hxs, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih xs hxs
        obtain ⟨f, f1, f2⟩ := sum hx
        refine ⟨by rw [List.all_cons, h1, f]; rfl, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · have : ∀ {es : List E} {vs : List UInt64} {i : Nat}, vals g es = some vs → es[i]? = some e → ∃ u, e.val g = some u ∧ vs.getD i 0 = u := by
            intro es
            induction es with
            | nil => intro vs i _ h; cases h
            | cons a es ih =>
              intro vs i h q
              simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
              obtain ⟨u, hu, ws, hw, rfl⟩ := h
              cases i with
              | zero => cases q; exact ⟨u, hu, rfl⟩
              | succ i => obtain ⟨u', h1, h2⟩ := ih hw (i := i) (by simpa using q); exact ⟨u', h1, by simpa using h2⟩
          obtain ⟨u, hu, e'⟩ := this hv he
          rw [e', E.sym_val H hp hu]
          exact ⟨x, List.mem_cons_self, f1, f2⟩
        · obtain ⟨x', hx', r⟩ := h2 z hz; exact ⟨x', List.mem_cons_of_mem _ hx', r⟩
    obtain ⟨f, k⟩ := each l outs h
    refine ⟨f, K.widen fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨x, hx, r⟩ := k z hz
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, r⟩

/-- **A transfer**, wherever a handler makes it: the two accounts' lamports are what they were less and more by it, and neither goes past a word. -/
theorem move_ok (Y : SystemDoes S) (H : Holds ε U s g) (low : ∀ r ∈ U, 1 ≤ r → r ≤ 32 → input ≤ ε.base r) {p t : Nat} {v : V} (h : toMove U s.cells = some (p, t, v)) {m : GuestMem}
    (r : Runs S statements [transferCall] g m) : (p ∈ U ∧ aLamports + 8 ≤ room p) ∧ (t ∈ U ∧ aLamports + 8 ≤ room t) ∧ Holds ε U (s.lose (moveOuts p t)) m ∧
      ∀ x y, Sym.look .b8 p aLamports s.cells = some x → Sym.look .b8 t aLamports s.cells = some y → Holds ε U (moved (s.lose (moveOuts p t)) p t x y v) m := by
  unfold toMove at h
  split at h
  · split at h
    · rename_i p' _ t' _ v' _ _ _ c
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨tr, h0, hp, ht, p1, p2, t1, t2, ne⟩ := c
      have rm : ∀ {a}, 1 ≤ a → a ≤ 32 → room a = 10328 := fun h h' => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      have rp := rm p1 p2; have rt := rm t1 t2
      have a3 : aLamports = 72 := rfl
      have ci : infosAt = 12884902504 := rfl
      have ch : heap = 12884901888 := rfl
      have r0 : room 0 = 32768 := rfl
      have b0 : ε.base 0 = heap := H.lay.heap
      obtain ⟨⟨x, y, m1, m2, m3, m4, m5, m6⟩, K⟩ := transfer_ok Y (o := ⟨⟨s.cells, [], 0⟩, [], [transferCall]⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ r tr h0 hp ht ⟨p1, p2⟩ ⟨t1, t2⟩ ne (low p hp p1 p2) (low t ht t1 t2)
      have K' : Holds ε U (s.lose (moveOuts p t)) m := H.lose (by simp [moveOuts, Span.fits, h0, hp, ht, p2, t2, rp, rt, r0, a3, ci, ch])
        (by simpa [moveOuts, Span.range, Span.cell, Cell.range, b0, ci, ch] using K)
      refine ⟨⟨hp, by omega⟩, ⟨ht, by omega⟩, K', fun X Y' hX hY => ?_⟩
      have eX := H.reads .b8 p aLamports X hp (by simp only [size]; omega) hX x m1
      have eY := H.reads .b8 t aLamports Y' ht (by simp only [size]; omega) hY y m2
      have k1 := K'.know (r := t) (o := aLamports) (v := .bin .add Y' v) fun z hz => by
        have hz : wd m (ε.base t + aLamports) = some z := hz
        rw [m6] at hz; cases hz; rw [eY]; rfl
      have k2 := k1.know (r := p) (o := aLamports) (v := .bin .sub X v) fun z hz => by
        have hz : wd m (ε.base p + aLamports) = some z := hz
        rw [m5] at hz; cases hz; rw [eX]; rfl
      refine k2.found (l := [[⟨.le, v, X, true⟩], [⟨.le, v, .bin .sub (.lit 0xffffffffffffffff) Y', true⟩]]) fun l hl => ?_
      have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
      have := y.toNat_lt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
      · show decide (v.val ε ≤ X.val ε) = true
        rw [← eX, decide_eq_true_eq, UInt64.le_iff_toNat_le]; exact m3
      · show decide (v.val ε ≤ 0xffffffffffffffff - Y'.val ε) = true
        rw [← eY, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big]; omega
    · cases h
  · cases h

/-- What holds after each round of a loop holds after it, and its test does not. -/
theorem loop_ran {b : Stm} {t : Test} {I E : GuestMem → Prop} (step : ∀ n d m m', I m → b.eval S statements (n + 1) d m = .ok m' → E m') (again : ∀ m, E m → t.val m = some true → I m) :
    ∀ (n d : Nat) {g g' : GuestMem}, I g → (Stm.loop b t).eval S statements n d g = .ok g' → E g' ∧ t.val g' = some false
  | 0, _, _, _, _, h => by cases h
  | n + 1, d, g, g', i, h => by
    obtain ⟨m, h1, h2⟩ := Res.bind_ok (show (b.eval S statements (n + 1) d g).bind (fun g => match t.val g with | none => Res.no | some true => (Stm.loop b t).eval S statements n d g | some false => .ok g) = .ok g' from h)
    have e := step n d g m i h1
    split at h2
    · cases h2
    · rename_i q; exact loop_ran step again n d (again m e q) h2
    · rename_i q; cases h2; exact ⟨e, q⟩

/-- **The hash of long data takes its bytes in**: it writes its own words alone, and the place of the next byte stays in the block. -/
theorem absorb_ok {n d : Nat} (F : Flat g) (h0 : ∀ x, wd g sPos = some x → x.toNat < 136) (e : (absorbF fPermute).eval S statements (n + 1) d g = .ok g') :
    Keeps [(lanes, 480)] g g' ∧ ∀ x, wd g' sPos = some x → x.toNat < 136 := by
  have c0 : lanes = 12884903088 := rfl
  have c1 : sPos = 12884903536 := rfl
  have c2 : sFrom = 12884903544 := rfl
  have c3 : sLeft = 12884903552 := rfl
  have c4 : absorbF.sStep = 12884903560 := rfl
  let I : GuestMem → Prop := fun m => Keeps [(lanes, 480)] g m ∧ ∀ x, wd m sPos = some x → x.toNat < 136
  suffices h : I g' from h
  rcases unless_ok e with ⟨-, rfl⟩ | ⟨-, e⟩
  · exact ⟨.refl F, h0⟩
  refine (loop_ran (I := I) (E := I) (fun n d m m' i r => ?_) (fun _ i _ => i) _ _ (show I g from ⟨.refl F, h0⟩) e).1
  obtain ⟨K, lt⟩ := i
  have sub : ∀ {p k : Nat} {a b : GuestMem}, lanes ≤ p → p + k ≤ lanes + 480 → Keeps [(p, k)] a b → Keeps [(lanes, 480)] a b := fun h1 h2 k => k.widen fun w hw => by
    cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, h1, h2⟩
  have away : ∀ {p k q : Nat} {a b : GuestMem}, Flat a → Keeps [(p, k)] a b → q < 2 ^ 64 → q + 8 ≤ p ∨ p + k ≤ q → wd b q = wd a q := fun F k hq o => k.wd F hq fun w hw => by
    cases List.mem_singleton.1 hw; exact o
  obtain ⟨m1, r1, r⟩ := all_ok r
  obtain ⟨m2, r2, r⟩ := all_ok r
  obtain ⟨m3, r3, r⟩ := all_ok r
  obtain ⟨m4, r4, r⟩ := all_ok r
  obtain ⟨m5, r5, r⟩ := all_ok r
  obtain ⟨m6, r6, r⟩ := all_ok r
  obtain ⟨m7, r7, r8⟩ := all_ok r
  obtain ⟨v1, hv, w1, k1⟩ := put_word (by omega) K.flat r1
  cases hv
  -- One byte, or a word at a place that is a word's.
  obtain ⟨st, hst, k2, al⟩ : ∃ st, wd m2 absorbF.sStep = some st ∧ Keeps [(absorbF.sStep, 8)] m1 m2 ∧ (st = 1 ∨ (st = 8 ∧ ∀ x, wd m1 sPos = some x → x.toNat % 8 = 0)) := by
    rcases unless_ok r2 with ⟨-, rfl⟩ | ⟨q, r2⟩
    · exact ⟨_, w1, .refl k1.flat, .inl rfl⟩
    rcases unless_ok r2 with ⟨-, rfl⟩ | ⟨-, r2⟩
    · exact ⟨_, w1, .refl k1.flat, .inl rfl⟩
    obtain ⟨v2, hv, w2, k2⟩ := put_word (by omega) k1.flat r2
    cases hv
    refine ⟨_, w2, k2, .inr ⟨rfl, fun x hx => ?_⟩⟩
    obtain ⟨y, h1, h2⟩ := ne_false q
    simp only [E.val, at_val, hx, Option.bind_some, Option.map_some, Option.some.injEq] at h1
    cases h2
    have := congrArg UInt64.toNat h1
    change (x &&& 7).toNat = 0 at this
    rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  have F2 := k2.flat
  have p2 : wd m2 sPos = wd m sPos := (away k1.flat k2 (by omega) (by omega)).trans (away K.flat k1 (by omega) (by omega))
  have p1 : wd m1 sPos = wd m sPos := away K.flat k1 (by omega) (by omega)
  have stn : st.toNat = 1 ∨ st.toNat = 8 := by exact al.imp (fun h => by rw [h]; rfl) fun h => by rw [h.1]; rfl
  -- It is written in the block.
  have put_ : ∀ {w : MemWidth} {v : E} {a b : GuestMem} {n d : Nat}, Flat a → wd a sPos = wd m sPos → (Stm.st w (lit lanes + at_ sPos) 0 v).eval S statements (n + 1) d a = .ok b →
      (∀ x, wd m sPos = some x → x.toNat + size w ≤ 136) → Keeps [(lanes, 136)] a b := by
    intro w v a b n d Fa pa r sz
    have r := Res.of_ok r
    simp only [Option.bind_eq_some_iff] at r
    obtain ⟨p, hp, x, -, r⟩ := r
    change (E.bin .add (.lit (.ofNat lanes)) (at_ sPos)).val a = some p at hp
    simp only [E.val, at_val, Option.bind_some, Option.map_eq_some_iff] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    rw [pa] at hy
    have := sz y hy; have := size_pos w
    have e : (Bop.val .add (.ofNat lanes) y + off (.ofNat 0)).toNat = lanes + y.toNat := by
      rw [off_zero, UInt64.add_zero]; show (UInt64.ofNat lanes + y).toNat = _
      rw [UInt64.toNat_add, lit_toNat (by omega)]; omega
    exact (store_keeps Fa r).widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by simp only [e]; omega, by simp only [e]; omega⟩
  have k3 : Keeps [(lanes, 136)] m2 m3 := by
    rcases unless_ok r3 with ⟨-, rfl⟩ | ⟨q, r3⟩
    · exact .refl F2
    · obtain ⟨y, h1, h2⟩ := ne_false q
      rw [at_val, hst] at h1; cases h1; cases h2
      refine put_ F2 p2 r3 fun x hx => ?_
      rcases al with h | ⟨-, al⟩
      · exact absurd h (by decide)
      · have := al x (by rw [p1]; exact hx); have := lt x hx; simp only [size]; omega
  have p3 : wd m3 sPos = wd m sPos := (away F2 k3 (by omega) (by omega)).trans p2
  have k4 : Keeps [(lanes, 136)] m3 m4 := by
    rcases unless_ok r4 with ⟨-, rfl⟩ | ⟨-, r4⟩
    · exact .refl k3.flat
    · exact put_ k3.flat p3 r4 fun x hx => by have := lt x hx; simp only [size]; omega
  obtain ⟨-, -, -, k5⟩ := put_word (by omega) k4.flat r5
  obtain ⟨-, -, -, k6⟩ := put_word (by omega) k5.flat r6
  obtain ⟨v7, hv, w7, k7⟩ := put_word (by omega) k6.flat r7
  have K7 := K.trans ((sub (by omega) (by omega) k1).trans ((sub (by omega) (by omega) k2).trans ((sub (by omega) (by omega) k3).trans ((sub (by omega) (by omega) k4).trans
    ((sub (by omega) (by omega) k5).trans ((sub (by omega) (by omega) k6).trans (sub (by omega) (by omega) k7)))))))
  have p6 : wd m6 sPos = wd m sPos := (away k5.flat k6 (by omega) (by omega)).trans ((away k4.flat k5 (by omega) (by omega)).trans ((away k3.flat k4 (by omega) (by omega)).trans p3))
  have s6 : wd m6 absorbF.sStep = some st := (away k5.flat k6 (by omega) (by omega)).trans ((away k4.flat k5 (by omega) (by omega)).trans ((away k3.flat k4 (by omega) (by omega)).trans ((away F2 k3 (by omega) (by omega)).trans hst)))
  change (E.bin .add (at_ sPos) (at_ absorbF.sStep)).val m6 = some v7 at hv
  simp only [E.val, at_val, s6, p6, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  have le : (Bop.val .add x st).toNat ≤ 136 := by
    show (x + st).toNat ≤ _
    have := lt x hx
    rw [UInt64.toNat_add]
    rcases al with rfl | ⟨rfl, al⟩
    · rw [show (1 : UInt64).toNat = 1 from rfl]; omega
    · have := al x (by rw [p1]; exact hx); rw [show (8 : UInt64).toNat = 8 from rfl]; omega
  rcases unless_ok r8 with ⟨q, rfl⟩ | ⟨-, r8⟩
  · obtain ⟨a, b, h1, h2, ne⟩ := ne_held q
    rw [at_val, w7] at h1; cases h1; cases h2
    refine ⟨K7, fun y hy => ?_⟩
    rw [w7] at hy; cases hy
    have : (Bop.val .add x st).toNat ≠ 136 := fun e => ne (UInt64.toNat_inj.mp (e.trans (by decide)))
    omega
  · obtain ⟨u, c, r8⟩ := Res.bind_ok r8
    obtain ⟨i, d', u', e', c'⟩ := Runs.called (S := S) (fs := statements) (f := fPermute) (b := permuteF fRound) (k := []) rfl ⟨_ + 1, _, u, c, rfl⟩
    cases c'
    have k8 := (permute_ok rfl k7.flat e').2
    obtain ⟨v9, hv, w9, k9⟩ := put_word (by omega) k8.flat r8
    cases hv
    refine ⟨K7.trans ((sub (by omega) (by omega) k8).trans (sub (by omega) (by omega) k9)), fun y hy => ?_⟩
    rw [w9] at hy; cases hy; decide

/-! ## The run -/

/-! ### Names are given before they are used -/

theorem sym_before (sc : s.scoped = true) : ∀ {e : E} {v : V}, e.sym U s.cells = some v → v.before s.given = true
  | .lit _, _, h => by cases h; rfl
  | .ld w a o, v, h => by
    simp only [Sym.scoped, Bool.and_eq_true] at sc
    simp only [E.sym, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact look_before sc.1 h
  | .bin op a b, v, h => by
    simp only [E.sym, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h1 := sym_before sc hx; have h2 := sym_before sc hy
    unfold mk
    split
    · rfl
    · split
      · rfl
      · simp only [V.before, h2, Bool.and_true]
    · simp only [V.before, h1, h2, Bool.and_true]

/-- More facts of words that are named. -/
theorem facts_scoped (sc : s.scoped = true) {l : List (List Fact)} (h : ∀ c ∈ l, ∀ f ∈ c, f.a.before s.given = true ∧ f.b.before s.given = true) : ({ s with facts := l ++ s.facts } : Sym).scoped = true := by
  simp only [Sym.scoped, List.all_append, Bool.and_eq_true] at sc ⊢
  exact ⟨sc.1, List.all_eq_true.mpr fun c hc => List.all_eq_true.mpr fun f hf => by simp [h c hc f hf], sc.2⟩

theorem factOf_scoped (sc : s.scoped = true) {t : Test} {b : Bool} : ∀ c ∈ factOf U s.cells t b, ∀ f ∈ c, f.a.before s.given = true ∧ f.b.before s.given = true := fun c hc f hf => by
  unfold factOf at hc
  split at hc
  · rename_i x y hx hy
    cases List.mem_singleton.1 hc; cases List.mem_singleton.1 hf
    exact ⟨sym_before sc hx, sym_before sc hy⟩
  · cases hc

theorem found_scoped (sc : s.scoped = true) : ∀ {c : List Test} {l : List Fact}, found U s.cells c = some (some l) → ∀ f ∈ l, f.a.before s.given = true ∧ f.b.before s.given = true
  | [], _, h, f, hf => by cases h; cases hf
  | t :: ts, l, h, f, hf => by
    simp only [found, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, r, hr, h⟩ := h
    split at h
    · simp only [Option.some.injEq] at h
      split at h
      · cases h
      · subst h; exact found_scoped sc hr f hf
    · simp only [Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨l', rfl, rfl⟩ := h
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨sym_before sc hx, sym_before sc hy⟩
      · exact found_scoped sc hr f hf

theorem told_scoped (sc : s.scoped = true) {cs : List (List Test)} : ∀ l ∈ cs.filterMap (fun c => (found U s.cells c).getD none), ∀ f ∈ l, f.a.before s.given = true ∧ f.b.before s.given = true := fun l hl => by
  obtain ⟨c, -, e⟩ := List.mem_filterMap.1 hl
  cases q : found U s.cells c with
  | none => rw [q] at e; cases e
  | some r => rw [q] at e; exact found_scoped sc (q.trans (congrArg some e))

theorem word_scoped (sc : s.scoped = true) {w : MemWidth} {r o : Nat} {v : V} (h : v.before s.given = true) : ({ s with cells := .word w r o v :: s.cells } : Sym).scoped = true := by
  simp only [Sym.scoped, List.all_cons, Bool.and_eq_true] at sc ⊢
  exact ⟨⟨h, sc.1⟩, sc.2⟩

theorem gives_scoped : ∀ (l : List (Nat × Nat)) {s : Sym}, s.scoped = true → (l.foldl (fun s x => s.give x.1 x.2) s).scoped = true ∧ (l.foldl (fun s x => s.give x.1 x.2) s).given = s.given + l.length
  | [], _, h => ⟨h, rfl⟩
  | x :: l, s, h => by
    obtain ⟨h1, h2⟩ := gives_scoped l (give_scoped (r := x.1) (o := x.2) h)
    exact ⟨h1, by rw [List.foldl_cons, h2]; show s.given + 1 + _ = _; rw [List.length_cons]; omega⟩

/-- What was noted has its names still. -/
theorem noted_mono {n m : Nat} (h : n ≤ m) {lg : List Call} {evs : List Ev} (l : lg.all (·.scoped n) = true) (e : evs.all (·.scoped n) = true) : lg.all (·.scoped m) = true ∧ evs.all (·.scoped m) = true := by
  refine ⟨List.all_eq_true.mpr fun c hc => ?_, List.all_eq_true.mpr fun c hc => ?_⟩
  · have := List.all_eq_true.mp l c hc
    simp only [Call.scoped, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; exact ⟨this.1, by omega⟩
  · have := List.all_eq_true.mp e c hc
    simp only [Ev.scoped, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; exact ⟨this.1, by omega⟩

/-- A call leaves names that were given, and gives no fewer. -/
theorem next_tight {a b : Trail} (h : next U a = some b) (t : a.tight = true) : b.tight = true ∧ a.at_.sym.given ≤ b.at_.sym.given := by
  simp only [Trail.tight, Bool.and_eq_true] at t
  obtain ⟨⟨sc, sl⟩, se⟩ := t
  have over : ∀ (outs : List Span) (notes : List (Nat × Nat)), (a.at_.sym.over outs notes).scoped = true ∧ (a.at_.sym.over outs notes).given = a.at_.sym.given + notes.length := fun outs notes => gives_scoped notes (lose_scoped (l := outs) sc)
  have sc1 := sc; simp only [Sym.scoped, Bool.and_eq_true] at sc1
  -- One of the three.
  have ok : ∀ {act : Act} {notes : List (Nat × Nat)} {s' : Sym} {k : List Stm}, s'.scoped = true → s'.given = a.at_.sym.given + notes.length → b = ⟨⟨s', a.at_.log, k⟩, ⟨act, a.at_.sym.cells, a.at_.sym.given, notes⟩ :: a.evs⟩ →
      b.tight = true ∧ a.at_.sym.given ≤ b.at_.sym.given := fun {act notes s' k} h1 h2 e => by
    subst e
    obtain ⟨m1, m2⟩ := noted_mono (n := a.at_.sym.given) (m := s'.given) (by omega) sl se
    refine ⟨?_, by show _ ≤ s'.given; omega⟩
    simp only [Trail.tight, List.all_cons, Bool.and_eq_true]
    exact ⟨⟨h1, m1⟩, by simp only [Ev.scoped, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨sc1.1, by omega⟩, m2⟩
  unfold next at h
  dsimp only at h
  split at h
  · rename_i f k e
    split at h
    · split at h
      · split at h
        · cases h; exact ok (over _ _).1 (over _ _).2 rfl
        · cases h
      · cases h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨p, t, n, len⟩, -, h⟩ := h
        dsimp only at h
        split at h
        · cases h
          exact ok (word_scoped (over (createOuts p t len) (createNotes p t)).1 rfl) (over (createOuts p t len) (createNotes p t)).2 rfl
        · cases h
      · split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨v, -, h⟩ := h
          split at h
          · cases h; exact ok (over _ _).1 (over _ _).2 rfl
          · cases h
        · cases h
  · rw [ite_eq_left se] at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      unfold call at hb
      split at hb
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
        obtain ⟨us, -, ws, -, outs, -, notes, -, hb⟩ := hb
        split at hb
        · rename_i c
          simp only [Bool.and_eq_true] at c
          cases hb
          obtain ⟨h1, h2⟩ := over outs notes
          have h2' : (notes.foldl (fun s x => s.give x.1 x.2) (a.at_.sym.lose outs)).given = a.at_.sym.given + notes.length := h2
          obtain ⟨m1, m2⟩ := noted_mono (n := a.at_.sym.given) (m := (notes.foldl (fun s x => s.give x.1 x.2) (a.at_.sym.lose outs)).given) (by omega) sl se
          refine ⟨?_, by show _ ≤ (notes.foldl (fun s x => s.give x.1 x.2) (a.at_.sym.lose outs)).given; omega⟩
          simp only [Trail.tight, List.all_cons, Bool.and_eq_true]
          exact ⟨⟨h1, by simp only [Call.scoped, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨c.1.2, sc1.1⟩, by omega⟩, m1⟩, m2⟩
        · cases hb
      · cases hb

theorem refuted_no {fs : List (List Fact)} (h2 : ∀ c ∈ fs, ∃ f ∈ c, f.holds ε) {f : Fact} (h : refuted fs f = true) (a : f.holds ε) : False := by
  unfold refuted at h
  split at h
  · rename_i u v
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    split at h
    · obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
      obtain ⟨f, hf, b⟩ := h2 _ hm
      cases List.mem_singleton.1 hf
      simp only [Fact.holds, evalJcc64, beq_iff_eq, bne_iff_ne] at a b
      exact a b
    · cases h
  · cases h

theorem clash_no {l : List (List Fact)} (h1 : ∀ c ∈ l, ∃ f ∈ c, f.holds ε) (h2 : ∀ c ∈ s.facts, ∃ f ∈ c, f.holds ε) : clash l s.facts = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨f, hf, a⟩ := h1 _ hc
    exact refuted_no h2 (List.all_eq_true.mp h f hf) a
  split at h
  · have := of_decide_eq_true h; subst this
    obtain ⟨f, hf, a⟩ := h1 _ hc
    cases List.mem_singleton.1 hf
    simp [Fact.holds, evalJcc64] at a
  · rename_i v x
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    split at h
    · rename_i u y
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨ne, rfl⟩ := h
      obtain ⟨f, hf, a⟩ := h1 _ hc; obtain ⟨f', hf', b⟩ := h2 _ hm
      cases List.mem_singleton.1 hf; cases List.mem_singleton.1 hf'
      simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val] at a b
      exact ne (a.symm.trans b)
    · cases h
  · cases h

/-- What was noted holds by names that agree on those given before. -/
theorem noted_grow {ε' : Env} {n : Nat} (G : ε.Grows ε' n) {lg : List Call} {evs : List Ev} (sl : lg.all (·.scoped n) = true) (se : evs.all (·.scoped n) = true) (l : ∀ c ∈ lg, c.holds S ε U) (v : ∀ e ∈ evs, e.holds S ε U) :
    (∀ c ∈ lg, c.holds S ε' U) ∧ ∀ e ∈ evs, e.holds S ε' U :=
  ⟨fun c hc => G.call (List.all_eq_true.mp sl c hc) (l c hc), fun e he => G.ev (List.all_eq_true.mp se e he) (v e he)⟩

/-- **A loop is one round from a state that forgets what it writes.** `kept`: its test was asked before it. -/
theorem looped {j : Join} {b : Stm} {t : Test} (kept : Bool) (H : Holds ε U s g) (sc : s.scoped = true) (fit : j.fits U = true) (k : kept = true → t.val g = some true)
    (round : ∀ {ε1 : Env} {m m' : GuestMem} {n d : Nat}, ε.Grows ε1 s.given → s.given ≤ (j.head s).given →
      Holds ε1 U { j.head s with facts := (if kept = true then factOf U (j.head s).cells t true else []) ++ (j.head s).facts } m → b.eval S statements (n + 1) d m = .ok m' →
      ∃ o : Sym, within j.outs s.cells o.cells = true ∧ ∃ ε2, ε1.Grows ε2 (j.head s).given ∧ Holds ε2 U o m') {n d : Nat} (r : (Stm.loop b t).eval S statements n d g = .ok g') :
    ∃ ε', ε.Grows ε' s.given ∧ s.given ≤ (j.head s).given ∧ Holds ε' U (j.head s) g' := by
  simp only [Join.fits, Bool.and_eq_true] at fit
  obtain ⟨fit, nm⟩ := fit
  have nm' : ∀ x ∈ j.names, x.1 ∈ U ∧ x.2 + 8 ≤ room x.1 := fun x hx => by
    have := List.all_eq_true.mp nm x hx
    simpa only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] using this
  let Out : GuestMem → Prop := fun m => ∃ ε', ε.Grows ε' s.given ∧ Holds ε' U (s.lose j.outs) m
  let In : GuestMem → Prop := fun m => Out m ∧ (kept = true → t.val m = some true)
  have step : ∀ n' d m m', In m → b.eval S statements (n' + 1) d m = .ok m' → Out m' := fun n' d m m' ⟨⟨ε1, G1, K⟩, hk⟩ e => by
    obtain ⟨ε2, G2, K2, le2⟩ := gives_named K (lose_scoped sc) j.names nm'
    have G2 : ε1.Grows ε2 s.given := G2
    have G12 := G1.trans G2 (Nat.le_refl _)
    obtain ⟨o, w, ε3, G3, H1⟩ := round G12 le2 (K2.found (l := if kept = true then factOf U (j.head s).cells t true else []) (by
      split
      · rename_i q; exact factOf_ok K2 (hk q)
      · intro _ h; cases h)) e
    have G := G12.trans G3 le2
    exact ⟨ε3, G, absorbs H1 fit w (Holds.facts_scoped sc G H.facts)⟩
  obtain ⟨⟨ε1, G1, K⟩, -⟩ := loop_ran (I := In) (E := Out) step (fun m o q => ⟨o, fun _ => q⟩) _ _ (show In g from ⟨⟨ε, .refl _ _, H.forget fit⟩, k⟩) r
  obtain ⟨ε2, G2, K2, le2⟩ := gives_named K (lose_scoped sc) j.names nm'
  exact ⟨ε2, G1.trans G2 (Nat.le_refl _), le2, K2⟩

theorem front_runs {fs : List Stm} : ∀ (n : Nat) {k : List Stm} {g : GuestMem}, Runs S fs k g g' → Runs S fs (front n k) g g'
  | 0, k, _, r => by cases k <;> exact r
  | n + 1, [], _, r => r
  | n + 1, a :: k, g, r => by
    cases a with
    | seq x y => exact front_runs n r.seq
    | _ => exact r

theorem made_ok {act : Act} {p t : Nat} (h : act.made = some (p, t)) {base : Nat → Nat} {m : GuestMem} (d : act.does S base g m) : wd g (base t + aLen) = some 0 ∧ wd g (base p + aLen) = some 0 := by
  cases act with
  | create => cases h; exact ⟨Created.empty d, Created.bare d⟩
  | grow => cases h; obtain ⟨_, -, -, d⟩ := d; exact ⟨d.empty, d.bare⟩
  | _ => cases h

theorem learn_ok {b : Trail} (H : Holds ε U b.at_.sym g) (v : ∀ e ∈ b.evs, e.holds S ε U) : Holds ε U (b.learn U).at_.sym g ∧ (b.learn U).at_.log = b.at_.log ∧ (b.learn U).at_.rest = b.at_.rest ∧ (b.learn U).evs = b.evs ∧
    (b.learn U).at_.sym.given = b.at_.sym.given := by
  have same : Holds ε U b.at_.sym g ∧ b.at_.log = b.at_.log ∧ b.at_.rest = b.at_.rest ∧ b.evs = b.evs ∧ b.at_.sym.given = b.at_.sym.given := ⟨H, rfl, rfl, rfl, rfl⟩
  unfold Trail.learn
  split
  · rename_i e tl q
    split
    · rename_i p t hm
      split
      · rename_i u w hu hw
        split
        · rename_i le
          obtain ⟨g1, m1, H1, C, -⟩ := v e (by rw [q]; exact List.mem_cons_self)
          obtain ⟨z1, z2⟩ := made_ok hm C
          refine ⟨H.found (l := [[⟨.eq, u, .lit 0, true⟩], [⟨.eq, w, .lit 0, true⟩]]) fun x hx => ?_, rfl, rfl, rfl, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> refine ⟨_, List.mem_singleton_self _, ?_⟩
          · show ((u.val ε) == 0) = true
            rw [← H1.reads .b8 t aLen u le.1 le.2.1 hu 0 z1]; rfl
          · show ((w.val ε) == 0) = true
            rw [← H1.reads .b8 p aLen w le.2.2.1 le.2.2.2 hw 0 z2]; rfl
        · exact same
      · exact same
    · exact same
  · exact same

theorem grow_ok (T : Tidy' S) (Y : SystemDoes S) {a : Trail} {k : List Stm} {x : Nat × Nat × Nat × Nat} (h : toGrow U a.at_.sym = some x) (t : a.tight = true) (H : Holds ε U a.at_.sym g) (gd : Ground ε U)
    (l : ∀ c ∈ a.at_.log, c.holds S ε U) (v : ∀ e ∈ a.evs, e.holds S ε U) (r : Runs S statements (.call fCreate :: k) g g') :
    (grown a k x).tight = true ∧ a.at_.sym.given ≤ (grown a k x).at_.sym.given ∧ ∃ ε' m, ε.Grows ε' a.at_.sym.given ∧ Holds ε' U (grown a k x).at_.sym m ∧ (∀ c ∈ (grown a k x).at_.log, c.holds S ε' U) ∧
      (∀ e ∈ (grown a k x).evs, e.holds S ε' U) ∧ Runs S statements (grown a k x).at_.rest m g' := by
  obtain ⟨⟨s, lg, rest⟩, evs⟩ := a
  have t2 := t; simp only [Trail.tight, Bool.and_eq_true] at t2
  dsimp only at H l v h t2 ⊢
  unfold toGrow at h
  dsimp only at h
  split at h
  · rename_i i p' t' k' u w1 w2 w3 w4 w5
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨mx, hm, h⟩ := h
    split at h
    · rename_i c
      cases h
      obtain ⟨rfl, ne, p1, p2, t1, t3, small, ⟨u0, ui, up, ut⟩, lp, ran⟩ := c
      have b0 : ε.base 0 = heap := H.lay.heap
      have r0 : room 0 = 32768 := rfl
      obtain ⟨i, d, m, e, r⟩ := (r.called (b := createF) rfl).cons
      have sy : ∀ {a : Nat} {v : V}, Sym.look .b8 0 (a - heap) s.cells = some v → heap ≤ a → a + 8 ≤ heap + 32768 → Says g .b8 a (v.val ε) := fun h h1 h2 =>
        H.says u0 (by simp only [r0, size]; omega) h (by rw [b0]; omega)
      have rp : room p' = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      have rt : room t' = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      have wp := H.lay.wide p' up
      have a5 : aData = 88 := rfl
      have long : aData + ((wd g (ε.base p' + aLen)).getD 0).toNat ≤ ε.ext p' := by
        have := gd.long p' up p1 p2
        cases z : wd g (ε.base p' + aLen) with
        | none => show aData + 0 ≤ _; omega
        | some x =>
          have := H.reads .b8 p' aLen _ up (by rw [rp]; decide) lp x z
          subst this; assumption
      obtain ⟨len, hlen⟩ : ∃ len, len = ((wd g cLen).getD 0).toNat := ⟨_, rfl⟩
      have el : UInt64.ofNat len = (wd g cLen).getD 0 := by rw [hlen, UInt64.ofNat_toNat]
      have w5' : Says g .b8 cLen (.ofNat len) := fun x hx => by rw [el, show wd g cLen = some x from hx]; rfl
      have le : len ≤ mx := by
        rw [hlen]
        cases z : wd g cLen with
        | none => exact Nat.zero_le _
        | some x => rw [Option.getD_some, sy w5 (by decide) (by decide) x z]; exact V.most_ok H.flat0 H.facts _ _ _ hm
      obtain ⟨did, K, again⟩ := create_ok T Y H.flat H.lay up ut u0 ui ⟨p1, p2⟩ ⟨t1, t3⟩ ne (gd.low _ up p1 p2) (gd.low _ ut t1 t3) (Nat.le_trans le small) (sy w1 (by decide) (by decide)) (sy w2 (by decide) (by decide))
        (sy w3 (by decide) (by decide)) (by rw [UInt64.ofNat_toNat]; exact sy w4 (by decide) (by decide)) w5' long (.inr ⟨rfl, el⟩) ran e
      have gr : growth = 10240 := rfl
      have a2 : aOwner = 40 := rfl
      have a3 : aLamports = 72 := rfl
      have a4 : aLen = 80 := rfl
      have ci : idAt - heap = 24 := rfl
      have K : Keeps ((createOuts p' t' mx).map (·.range ε.base ε.ext)) g m := K.widen fun w hw => by
        simp only [createOuts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, .inl rfl, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, .inr (.inl rfl), Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, .inr (.inr (.inl rfl)), Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, .inr (.inr (.inr (.inl rfl))), Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, .inr (.inr (.inr (.inr rfl))), Nat.le_refl _, by simp only [Span.range, Span.cell, Cell.range]; omega⟩
      obtain ⟨ε', G, H', n, gave⟩ := over_ok H t2.1.1 (outs := createOuts p' t' mx) (notes := createNotes p' t')
        (by simp [createOuts, Span.fits, u0, up, ut, r0, rp, rt, p2, t3, a2, a3, ci]; omega) K
        (fun x hx => by
          simp only [createNotes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
          rcases hx with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
          · exact ⟨ut, by simp only [rt, a3]; omega⟩
          · exact ⟨up, by simp only [rp, a3]; omega⟩
          · exact ⟨ut, by simp only [rt, a4]; omega⟩
          · exact ⟨ut, by simp only [rt, a2]; omega⟩)
      have sc1 := t2.1.1; simp only [Sym.scoped, Bool.and_eq_true] at sc1
      obtain ⟨l', v'⟩ := noted_grow G t2.1.2 t2.2 l v
      have le' : s.given ≤ (s.over (createOuts p' t' mx) (createNotes p' t')).given := by rw [n]; exact Nat.le_add_right _ _
      obtain ⟨m1, m2⟩ := noted_mono le' t2.1.2 t2.2
      refine ⟨?_, le', ε', m, G, H'.know fun x hx => ?_, l', fun e he => ?_, r⟩
      · simp only [Trail.tight, grown, List.all_cons, Bool.and_eq_true]
        exact ⟨⟨word_scoped (gives_scoped (createNotes p' t') (lose_scoped (l := createOuts p' t' mx) t2.1.1)).1 rfl, m1⟩, by
          simp only [Ev.scoped, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨sc1.1, by rw [← n]; exact Nat.le_refl _⟩, m2⟩
      · show x = .ofNat (ε'.base rProg + 0)
        rw [G.base]
        refine again x (hx ▸ ?_)
        show _ = m.load .b8 (.ofNat (ε'.base 0 + (idAt - heap))); rw [G.base, b0]; rfl
      · rcases List.mem_cons.1 he with rfl | he
        · refine ⟨g, m, G.holds (s := ⟨s.cells, [], s.given⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ sc1.1 rfl, ?_, fun j r o hj => ?_⟩
          · show ∃ len, _; rw [G.base]; exact ⟨len, le, el, did⟩
          · rw [gave j r o hj]; unfold Env.at_; rw [G.base]
        · exact v' e he
    · cases h
  · cases h

theorem clash_split {n : Nat} (h : ∀ c ∈ s.facts, ∃ f ∈ c, f.holds ε) : clash (s.facts.take n) (s.facts.drop n) = false :=
  clash_no (s := ⟨[], s.facts.drop n, 0⟩) (fun c hc => h c (List.mem_of_mem_take hc)) fun c hc => h c (List.mem_of_mem_drop hc)

theorem learn_tight {b : Trail} (t : b.tight = true) : (b.learn U).tight = true := by
  have t' := t
  simp only [Trail.tight, Bool.and_eq_true] at t'
  unfold Trail.learn
  split
  · rename_i e tl q
    split
    · split
      · rename_i x w hx hw
        split
        · have e' := List.all_eq_true.mp t'.2 e (by rw [q]; exact List.mem_cons_self)
          simp only [Ev.scoped, Bool.and_eq_true, decide_eq_true_eq] at e'
          have mono : ∀ {v : V}, v.before e.given = true → v.before b.at_.sym.given = true := fun h => before_mono (by omega) h
          simp only [Trail.tight, Bool.and_eq_true]
          refine ⟨⟨facts_scoped (l := [[⟨.eq, x, .lit 0, true⟩], [⟨.eq, w, .lit 0, true⟩]]) t'.1.1 fun c hc f hf => ?_, t'.1.2⟩, t'.2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> cases List.mem_singleton.1 hf
          · exact ⟨mono (look_before e'.1 hx), rfl⟩
          · exact ⟨mono (look_before e'.1 hw), rfl⟩
        · exact t
      · exact t
    · exact t
  · exact t

theorem moved_scoped (sc : s.scoped = true) {p t : Nat} {v x y : V} (h : toMove U s.cells = some (p, t, v)) (hx : Sym.look .b8 p aLamports s.cells = some x) (hy : Sym.look .b8 t aLamports s.cells = some y) :
    (moved (s.lose (moveOuts p t)) p t x y v).scoped = true := by
  have sc1 := sc; simp only [Sym.scoped, Bool.and_eq_true] at sc1
  have bx := look_before sc1.1 hx; have by_ := look_before sc1.1 hy
  have bv : v.before s.given = true := by
    unfold toMove at h
    split at h
    · rename_i h3
      split at h
      · cases h; exact look_before sc1.1 h3
      · cases h
    · cases h
  have k := word_scoped (w := .b8) (r := p) (o := aLamports) (word_scoped (w := .b8) (r := t) (o := aLamports) (lose_scoped (l := moveOuts p t) sc) (v := .bin .add y v) (by simp [V.before, by_, bv, Sym.lose]))
    (v := .bin .sub x v) (by simp [V.before, bx, bv, Sym.lose])
  refine facts_scoped (l := [[⟨.le, v, x, true⟩], [⟨.le, v, .bin .sub (.lit 0xffffffffffffffff) y, true⟩]]) k fun c hc f hf => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> cases List.mem_singleton.1 hf <;> simp [V.before, bx, by_, bv, Sym.lose]

/-- **The memory is one of the states that the run comes to**, the runtime was called as their logs say, and what else is in their lists was done. -/
theorem sweep_sound (T : Tidy' S) (Y : SystemDoes S) {J : List Join} : ∀ (n : Nat) {a : Trail} {outs : List Trail} {ε : Env} {g g' : GuestMem}, sweep U J n a = some outs → a.tight = true → Holds ε U a.at_.sym g → Ground ε U →
    (∀ c ∈ a.at_.log, c.holds S ε U) → (∀ e ∈ a.evs, e.holds S ε U) → Runs S statements a.at_.rest g g' → Comes S U ε a.at_.sym.given outs g'
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | n + 1, ⟨⟨s, lg, rest⟩, evs⟩, outs, ε, g, g', h, tt, H, gd, l, v, r => by
    have IH := fun {a outs ε g g'} => @sweep_sound T Y J n a outs ε g g'
    have t2 := tt; simp only [Trail.tight, Bool.and_eq_true] at t2
    have sc : s.scoped = true := t2.1.1
    have tight : ∀ {s' : Sym} {k : List Stm}, s.given ≤ s'.given → s'.scoped = true → Trail.tight ⟨⟨s', lg, k⟩, evs⟩ = true := fun le sc' => by
      obtain ⟨m1, m2⟩ := noted_mono le t2.1.2 t2.2
      simp only [Trail.tight, Bool.and_eq_true]; exact ⟨⟨sc', m1⟩, m2⟩
    -- Where the names are those of before.
    have go : ∀ {s' : Sym} {k : List Stm} {outs : List Trail} {g : GuestMem}, sweep U J n ⟨⟨s', lg, k⟩, evs⟩ = some outs → s.given ≤ s'.given → s'.scoped = true → Holds ε U s' g → Runs S statements k g g' → Comes S U ε s.given outs g' :=
      fun h le sc' H r => (IH h (tight le sc') H gd l v r).from (.refl _ _) le
    -- Where some are new.
    have on : ∀ {s' : Sym} {k : List Stm} {outs : List Trail} {g : GuestMem} {ε' : Env}, sweep U J n ⟨⟨s', lg, k⟩, evs⟩ = some outs → ε.Grows ε' s.given → s.given ≤ s'.given → s'.scoped = true →
        Holds ε' U s' g → Runs S statements k g g' → Comes S U ε s.given outs g' := fun h G le sc' H r => by
      obtain ⟨l', v'⟩ := noted_grow G t2.1.2 t2.2 l v
      exact (IH h (tight le sc') H (gd.grows G) l' v' r).from G le
    have headed : ∀ (j : Join), (j.head s).scoped = true := fun j => (gives_scoped j.names (lose_scoped sc)).1
    have alone : ∀ {s' : Sym} {k : List Stm}, s'.scoped = true → Trail.tight ⟨⟨s', [], k⟩, []⟩ = true := fun h => by simp [Trail.tight, h]
    dsimp only at H l v r ⊢
    unfold sweep at h
    dsimp only at h
    split at h
    · -- The end.
      cases h; cases r
      exact ⟨_, List.mem_singleton_self _, ε, .refl _ _, H, l, v⟩
    · -- `skip`.
      obtain ⟨i, d, m, e, r⟩ := r.cons
      cases e; exact go h (Nat.le_refl _) sc H r
    · obtain ⟨i, d, m, e, r⟩ := r.cons
      cases e
    · -- A sequence.
      rename_i x y k
      split at h
      · rename_i j hj
        split at h
        · rename_i fit
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨outs', h1, h⟩ := h
          split at h
          · rename_i all
            obtain ⟨i, d, m, e, r'⟩ := r.cons
            obtain ⟨o, ho, ε', G, H1, -, -⟩ := IH h1 (alone sc) H gd (fun _ h => by cases h) (fun _ h => by cases h) (Runs.one e).seq
            have fit' := fit; simp only [Join.fits, Bool.and_eq_true] at fit'
            obtain ⟨ε2, G2, K2, -, n2, gave⟩ := gives_ok j.names (absorbs H1 fit'.1 (List.all_eq_true.mp all o ho) (Holds.facts_scoped sc G H.facts)) (lose_scoped sc) fun x hx => by
              have := List.all_eq_true.mp fit'.2 x hx
              simpa only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] using this
            have G3 := G.trans G2 (Nat.le_refl _)
            have n2 : (j.head s).given = s.given + j.names.length := n2
            have le2 : s.given ≤ (j.head s).given := by omega
            have sc1 := sc; simp only [Sym.scoped, Bool.and_eq_true] at sc1
            obtain ⟨l', v'⟩ := noted_grow G3 t2.1.2 t2.2 l v
            obtain ⟨m1, m2⟩ := noted_mono le2 t2.1.2 t2.2
            refine (IH h ?_ K2 (gd.grows G3) l' (fun e' he => ?_) r').from G3 le2
            · simp only [Trail.tight, Bool.and_eq_true]
              refine ⟨⟨headed j, m1⟩, ?_⟩
              unfold Join.tell
              split
              · simp only [List.all_cons, Bool.and_eq_true]
                exact ⟨by simp only [Ev.scoped, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨sc1.1, by omega⟩, m2⟩
              · exact m2
            · unfold Join.tell at he
              split at he
              · rcases List.mem_cons.1 he with rfl | he
                · refine ⟨g, m, G3.holds (s := ⟨s.cells, [], s.given⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ sc1.1 rfl, ⟨i, d, ?_⟩, fun q r o hq => ?_⟩
                  · rw [show j.stm = .seq x y by simpa using List.find?_some hj]; exact e
                  · refine (gave q r o hq).trans ?_
                    unfold Env.at_; rw [G.base, G3.base]
                · exact v' e' he
              · exact v' e' he
          · cases h
        · cases h
      · exact go h (Nat.le_refl _) sc H r.seq
    · -- A store.
      rename_i w e o v' k
      obtain ⟨p, x, m, hp, hx, st, r2⟩ := st_ran r
      clear r; have r := r2; clear r2
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨q, hq, h⟩ := h
      have eq_ := E.sym_val H hq hp
      split at h
      · rename_i r' o' hl
        obtain ⟨h1, h2, h3⟩ := loc_val (ε := ε) H.lay hl
        rw [eq_, h3] at st
        split at h
        · rename_i le
          split at h
          · rename_i u hu
            rw [E.sym_val H hu hx] at st
            exact go h (Nat.le_refl _) (word_scoped sc (sym_before sc hu)) (H.store h1 le h2 st) r
          · have H' : ∀ {k}, k = size w → Holds ε U (s.lose [⟨r', o', some k⟩]) m := fun e => by
              subst e
              refine stored H (x := ⟨r', o', some (size w)⟩) (by simp [Span.fits, h1, le, h2]) ?_ ?_ st <;> rw [at_nat H.lay h1 h2] <;> exact Nat.le_refl _
            split at h
            · rename_i ew; subst ew
              obtain ⟨ε', G, H2, le2⟩ := gives_named (H' (k := 8) rfl) (lose_scoped sc) [(r', o')] fun x hx => by cases List.mem_singleton.1 hx; exact ⟨h1, h2⟩
              exact on h G le2 (give_scoped (lose_scoped sc)) H2 r
            · exact go h (Nat.le_refl _) (lose_scoped sc) (H' rfl) r
        · cases h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨x', hx', h⟩ := h
        obtain ⟨f, h1, h2⟩ := wide_ok H.lay H.flat0 H.facts hx'
        rw [eq_] at st
        exact go h (Nat.le_refl _) (lose_scoped sc) (stored H f h1 h2 st) r
    · -- A branch.
      rename_i t b k
      split at h
      · -- With a loop after it.
        rename_i j b' k' hj
        split at h
        · rename_i fit
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨outs', h1, h⟩ := h
          split at h
          · rename_i all
            unfold keptLoop at hj
            split at hj
            · rename_i q fr
              split at hj
              · rename_i et; subst et
                simp only [Option.bind_eq_some_iff] at hj
                obtain ⟨j', -, hj⟩ := hj
                split at hj
                · cases hj
                  rcases unless_ran r with ⟨z, r⟩ | ⟨-, i, d, m, e, -⟩
                  · have r := front_runs 4 r
                    rw [fr] at r
                    obtain ⟨i, d, m, e, r⟩ := r
                    obtain ⟨ε', G, le, K⟩ := looped true H sc fit (fun _ => z) (fun {ε1 m m' n' d'} G1 le K e => by
                      obtain ⟨o, ho, ε2, G2, H2, -, -⟩ := IH h1 (alone (facts_scoped (headed j) (factOf_scoped (headed j)))) K (gd.grows G1) (fun _ h => by cases h) (fun _ h => by cases h) (Runs.one e)
                      exact ⟨o.at_.sym, List.all_eq_true.mp all o ho, ε2, G2, H2⟩) e
                    exact on h G le (headed j) K r
                  · cases e
                · cases hj
              · cases hj
            · cases hj
          · cases h
        · cases h
      split at h
      · rename_i j hj
        split at h
        · rename_i fit
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨outs', h1, h⟩ := h
          split at h
          · rename_i all
            rcases unless_ran r with ⟨-, r⟩ | ⟨-, i, d, m, e, r⟩
            · exact go h (Nat.le_refl _) (lose_scoped sc) (H.forget fit) r
            · obtain ⟨o, ho, ε', G, H1, -, -⟩ := IH h1 (alone sc) H gd (fun _ h => by cases h) (fun _ h => by cases h) (Runs.one e)
              exact on h G (Nat.le_refl _) (lose_scoped sc) (absorbs H1 fit (List.all_eq_true.mp all o ho) (Holds.facts_scoped sc G H.facts)) r
          · cases h
        · cases h
      · split at h
        · rename_i cs hc
          obtain ⟨i, d, m, e, r'⟩ := r.cons
          obtain ⟨e, k1⟩ := asks_ok hc e
          have told := told_ok H k1
          split at h
          · rename_i no
            rcases Bool.or_eq_true_iff.1 no with no | no
            · obtain ⟨f, hf, -⟩ := told [] (List.contains_iff_mem.1 no); cases hf
            · rw [clash_no told H.facts] at no; cases no
          · exact go h (Nat.le_refl _) (facts_scoped sc (told_scoped sc)) (H.found told) (e ▸ r')
        · split at h
          · rename_i u u' hu hu'
            have val : ∀ {c : Bool}, t.val g = some c → c = evalJcc64 t.op u u' := fun {c} q => by
              simp only [Test.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at q
              obtain ⟨y, hy, z, hz, q⟩ := q
              rw [E.sym_val H hu hy, E.sym_val H hu' hz] at q; exact q.symm
            split at h <;> rename_i q <;> rcases unless_ran r with ⟨z, r⟩ | ⟨z, i, d, m, e, r⟩
            · exact go h (Nat.le_refl _) sc H r
            · exact absurd ((val z).trans q) (by decide)
            · exact absurd (val z).symm q
            · exact go h (Nat.le_refl _) sc H ⟨_, _, m, e, r⟩
          · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
            obtain ⟨yes, h1, no, h2, rfl⟩ := h
            rcases unless_ran r with ⟨z, r⟩ | ⟨z, i, d, m, e, r⟩
            · obtain ⟨o, ho, q⟩ := go h1 (Nat.le_refl _) (facts_scoped sc (factOf_scoped sc)) (H.found (factOf_ok H z)) r
              exact ⟨o, List.mem_append_left _ ho, q⟩
            · obtain ⟨o, ho, q⟩ := go h2 (Nat.le_refl _) (facts_scoped sc (factOf_scoped sc)) (H.found (factOf_ok H z)) ⟨_, _, m, e, r⟩
              exact ⟨o, List.mem_append_right _ ho, q⟩
    · -- A loop.
      rename_i b t k
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨j, hj, h⟩ := h
      split at h
      · rename_i fit
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨outs', h1, h⟩ := h
        split at h
        · rename_i all
          obtain ⟨i, d, m, e, r⟩ := r
          obtain ⟨ε', G, le, K⟩ := looped false H sc fit (fun h => by cases h) (fun {ε1 m m' n' d'} G1 le K e => by
            obtain ⟨o, ho, ε2, G2, H2, -, -⟩ := IH h1 (alone (headed j)) K (gd.grows G1) (fun _ h => by cases h) (fun _ h => by cases h) (Runs.one e)
            exact ⟨o.at_.sym, List.all_eq_true.mp all o ho, ε2, G2, H2⟩) e
          exact on h G le (headed j) K r
        · cases h
      · cases h
    · -- A function.
      rename_i f k
      split at h
      · rename_i hf; subst hf
        split at h
        · rename_i u hu
          split at h
          · rename_i m hm
            split at h
            · rename_i c
              obtain ⟨u0, lt⟩ := c
              have b0 : ε.base 0 = heap := H.lay.heap
              have cl : lanes = 12884903088 := rfl
              have cs : sPos = 12884903536 := rfl
              have ch : heap = 12884901888 := rfl
              have r0 : room 0 = 32768 := rfl
              have ra : rate = 136 := rfl
              have ap : ∀ {ε : Env}, ε.base 0 = heap → ε.at_ 0 (sPos - heap) = .ofNat sPos := fun h => by unfold Env.at_; rw [h]; rfl
              obtain ⟨i, d, m1, e, r⟩ := Runs.cons (r.called (b := absorbF fPermute) rfl)
              obtain ⟨K, lt'⟩ := absorb_ok H.flat (fun x hx => by
                have := H.reads .b8 0 (sPos - heap) u u0 (by simp only [size, r0, cs, ch]; omega) hu x (by rw [ap b0]; exact hx)
                rw [this]; have := V.most_ok H.flat0 H.facts _ _ _ hm; omega) e
              have H1 := H.lose (l := absorbOuts) (by simp [absorbOuts, Span.fits, u0, r0, cl, ch]) (by simpa [absorbOuts, Span.range, Span.cell, Cell.range, b0, cl, ch] using K)
              have G : ε.Grows (ε.with s.given ((m1.load .b8 (ε.at_ 0 (sPos - heap))).getD 0)) s.given := ⟨rfl, rfl, rfl, fun j hj => by
                show (if j = s.given then _ else ε.gave j) = _; rw [ite_eq_right (by omega)]⟩
              have H2 := H1.give (lose_scoped sc) (r := 0) (o := sPos - heap) u0 (by simp only [r0, cs, ch]; omega)
              refine on h G (Nat.le_succ _) (facts_scoped (l := [[⟨.lt, .new s.given, .lit (.ofNat rate), true⟩]]) (give_scoped (lose_scoped sc)) fun c hc f hf => by
                cases List.mem_singleton.1 hc; cases List.mem_singleton.1 hf; exact ⟨by simp [V.before, Sym.give, Sym.lose], rfl⟩) (H2.found (l := [[⟨.lt, .new s.given, .lit (.ofNat rate), true⟩]]) fun x hx => ?_) r
              cases List.mem_singleton.1 hx
              refine ⟨_, List.mem_singleton_self _, ?_⟩
              have val : (V.new s.given).val (ε.with s.given ((m1.load .b8 (ε.at_ 0 (sPos - heap))).getD 0)) = (m1.load .b8 (ε.at_ 0 (sPos - heap))).getD 0 := by
                show (if s.given = s.given then _ else _) = _; rw [ite_eq_left rfl]
              show decide ((V.new s.given).val (ε.with s.given ((m1.load .b8 (ε.at_ 0 (sPos - heap))).getD 0)) < .ofNat rate) = true
              rw [val, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, ap b0]
              cases q : m1.load .b8 (.ofNat sPos) with
              | none => decide
              | some x => have := lt' x q; rw [Option.getD_some, lit_toNat (by omega)]; omega
            · cases h
          · cases h
        · cases h
      · split at h
        · -- Whoever pays is not who is paid for.
          rename_i c
          obtain ⟨rfl, c, u0⟩ := c
          exfalso
          obtain ⟨i, d, m, e, -⟩ := Runs.cons (r.called (b := createF) rfl)
          obtain ⟨m', e, -⟩ := Res.bind_ok e
          obtain ⟨x, y, h1, h2, ne⟩ := ne_held (must_ok e).1
          rw [at_val] at h1 h2
          have b0 : ε.base 0 = heap := H.lay.heap
          have word : ∀ {p : Nat} {v : V} {z : UInt64}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) s.cells = some v → wd g p = some z → z = v.val ε := fun {p v z} h h' hl hz =>
            H.reads .b8 0 (p - heap) v u0 (by simp only [size, room, ite_true]; omega) hl z (by unfold Env.at_; rw [b0, show heap + (p - heap) = p by omega]; exact hz)
          unfold selfPaid at c
          split at c
          · rename_i a b ha hb
            have := of_decide_eq_true c; subst this
            exact ne ((word (by decide) (by decide) ha h1).trans (word (by decide) (by decide) hb h2).symm)
          · cases c
        split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨b, hb, h⟩ := h
          obtain ⟨tb, le, ε', m, G, H', l', v', r'⟩ : b.tight = true ∧ s.given ≤ b.at_.sym.given ∧ ∃ ε' m, ε.Grows ε' s.given ∧ Holds ε' U b.at_.sym m ∧ (∀ c ∈ b.at_.log, c.holds S ε' U) ∧ (∀ e ∈ b.evs, e.holds S ε' U) ∧
              Runs S statements b.at_.rest m g' := by
            cases hn : next U ⟨⟨s, lg, .call f :: k⟩, evs⟩ with
            | some b' =>
              rw [hn] at hb; cases hb
              obtain ⟨tb, le⟩ := next_tight hn tt
              exact ⟨tb, le, next_ok T Y hn H gd.long gd.low l v r⟩
            | none =>
              rw [hn] at hb
              have hb : (if f = fCreate then (toGrow U s).map (grown ⟨⟨s, lg, .call f :: k⟩, evs⟩ k) else none) = some b := hb
              split at hb
              · rename_i hf; subst hf
                simp only [Option.map_eq_some_iff] at hb
                obtain ⟨x, hx, rfl⟩ := hb
                exact grow_ok T Y (a := ⟨⟨s, lg, .call fCreate :: k⟩, evs⟩) hx tt H gd l v r
              · cases hb
          obtain ⟨k1, k2, k3, k4, k5⟩ := learn_ok H' v'
          rw [clash_split k1.facts] at h
          have := IH h (learn_tight tb) k1 (gd.grows G) (by rw [k2]; exact l') (by rw [k4]; exact v') (by rw [k3]; exact r')
          rw [k5] at this
          exact this.from G le
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨b, hb, h⟩ := h
          exact go h (Nat.le_refl _) sc H (r.called hb)
    · -- A call of the runtime.
      rename_i name args k
      split at h
      · rename_i os ho
        simp only [Option.bind_eq_some_iff] at ho
        obtain ⟨n', hn, ho⟩ := ho
        obtain ⟨vs, m, hv, hs, r⟩ := r.sys
        obtain ⟨fit, K⟩ := token_ok Y H gd.long gd.low hn ho hv hs
        exact go h (Nat.le_refl _) (lose_scoped sc) (H.lose fit K) r
      split at h
      · rename_i et
        rw [et] at r
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨p, t, v⟩, hm, h⟩ := h
        obtain ⟨i, d, m, e, r⟩ := r
        obtain ⟨op, ot, K, k⟩ := move_ok Y H gd.low hm ⟨i, d, m, e, rfl⟩
        dsimp only at h
        split at h
        · rename_i x y hx hy
          exact go h (Nat.le_refl _) (moved_scoped sc hm hx hy) (k x y hx hy) r
        · obtain ⟨ε', G, K2, le⟩ := gives_named K (lose_scoped sc) [(p, aLamports), (t, aLamports)] fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> assumption
          exact on h G le (give_scoped (give_scoped (lose_scoped sc))) K2 r
      split at h
      · rename_i et
        rw [et] at r
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, h⟩ := h
        unfold toAssign at hx
        split at hx
        · split at hx
          · rename_i c
            cases hx
            obtain ⟨as, u0, ux, x1, x2⟩ := c
            obtain ⟨m, hl, K, r⟩ := assign_ok Y H r as u0 ux ⟨x1, x2⟩ (gd.low _ ux x1 x2)
            have rx : room x = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
            have b0 : ε.base 0 = heap := H.lay.heap
            have ci : infosAt = 12884902504 := rfl
            have ch : heap = 12884901888 := rfl
            have r0 : room 0 = 32768 := rfl
            have H1 := H.lose (l := assignOuts x) (by simp [assignOuts, Span.fits, u0, ux, x2, rx, r0, ci, ch, show aOwner = 40 from rfl]) (by simpa [assignOuts, Span.range, Span.cell, Cell.range, b0, ci, ch] using K)
            obtain ⟨ε', G, K2, le⟩ := gives_named H1 (lose_scoped sc) [(x, aLamports)] fun y hy => by
              cases List.mem_singleton.1 hy; exact ⟨ux, by rw [rx]; show aLamports + 8 ≤ _; decide⟩
            have ll : Sym.look .b8 x aLen s.cells = some (.old .b8 x aLen) := by
              simp only [assigns, Bool.and_eq_true, decide_eq_true_eq] at as; exact as.2
            refine on h G le (word_scoped (give_scoped (lose_scoped sc)) rfl) (K2.know (r := x) (o := aLen) (v := .old .b8 x aLen) fun y hy => ?_) r
            have hy : wd m (ε'.base x + aLen) = some y := hy
            rw [G.base, hl] at hy
            have e := H.reads .b8 x aLen _ ux (by rw [rx]; decide) ll y hy
            rw [e]; show _ = (ε'.g0.load .b8 (.ofNat (ε'.base x + aLen))).getD 0; rw [G.base, G.g0]; rfl
          · cases hx
        · cases hx
      · split at h
        · rename_i b hb
          obtain ⟨tb, le⟩ := next_tight hb tt
          obtain ⟨ε', m, G, H', l', v', r'⟩ := next_ok T Y hb H gd.long gd.low l v r
          exact (IH h tb H' (gd.grows G) l' v' r').from G le
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨os, ho, h⟩ := h
          obtain ⟨vs, m, hv, hs, r⟩ := r.sys
          obtain ⟨fit, K⟩ := looseOuts_ok T H ho hv hs
          exact go h (Nat.le_refl _) (lose_scoped sc) (H.lose fit K) r
    all_goals cases h
end

#assert_std_axioms absorb_ok sweep_sound
end SolanaLift.Vault

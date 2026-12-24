-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# What a JSON text says, and what it says when parts of its strings are hidden

A reader of JSON texts (RFC 8259) in two steps: `lex` cuts a text into tokens, `parse` makes the tree of
objects and arrays from them. Strings are kept as they are written between their quotes, and numbers and the
three names as they are written, so two texts have one tree only when they write the same values. A string
ends at its first quote that no backslash takes.

The reader takes symbols, which are bytes or holes, so that it reads a text and a template alike. A hole
stands inside a string (`text`) or for digits of a number (`digits`), and nowhere else: `lex` refuses it.

`read_fill`: whatever fills the holes, as long as a text hole gets bytes that a string may have (`Body`: no
control byte, no quote that a backslash does not take, no backslash left open at the end) and a digit hole
gets digits, the filled text has the template's tree with the holes filled. No value closes its string, adds a
member or changes the shape of the document.

The reader takes any byte after a backslash and any run of ordinary bytes as a number or a name, so it reads
more than RFC 8259 allows. On a text the RFC allows, its cuts are those of the RFC.
-/

namespace PanZk.Passkey.JsonText

set_option autoImplicit false

/-- What stands in a hole. -/
inductive Kind where
  | text
  | digits
  deriving DecidableEq, Repr

/-- A byte of a text, or a hole of a template. -/
inductive Sym where
  | byte (c : UInt8)
  | hole (k : Kind) (i : Nat)
  deriving DecidableEq, Repr

/-- A token: one of `{ } [ ] : ,`, a number or a name, or a string without its quotes. -/
inductive Tok where
  | punct (c : UInt8)
  | atom (l : List Sym)
  | str (s : List Sym)
  deriving DecidableEq, Repr

def isPunct (c : UInt8) : Bool :=
  c.toNat == 123 || c.toNat == 125 || c.toNat == 91 || c.toNat == 93 || c.toNat == 58 || c.toNat == 44

/-- RFC 8259 white space. -/
def isSpace (c : UInt8) : Bool := c.toNat == 32 || c.toNat == 9 || c.toNat == 10 || c.toNat == 13

/-! ## Tokens -/

/-- Where the reader is: between tokens, in a number or a name, in a string, or after a backslash in one. -/
inductive At where
  | out
  | atom (l : List Sym)
  | str (s : List Sym)
  | esc (s : List Sym)
  deriving DecidableEq, Repr

/-- The place, and the tokens read. -/
abbrev St := At × List Tok

/-- The tokens after the reader leaves a number or a name, if it is in one. -/
def St.close : St → Option (List Tok)
  | (.out, ts) => some ts
  | (.atom l, ts) => some (ts ++ [.atom l])
  | _ => none

/-- One byte outside a string. -/
def outside (st : St) (c : UInt8) : Option St :=
  if c.toNat = 34 then st.close.map fun ts => (.str [], ts)
  else if isPunct c then st.close.map fun ts => (.out, ts ++ [.punct c])
  else if isSpace c then st.close.map fun ts => (.out, ts)
  else if c.toNat < 32 then none
  else match st with
    | (.out, ts) => some (.atom [.byte c], ts)
    | (.atom l, ts) => some (.atom (l ++ [.byte c]), ts)
    | _ => none

def step : St → Sym → Option St
  | (.str s, ts), .byte c =>
    if c.toNat = 34 then some (.out, ts ++ [.str s])
    else if c.toNat = 92 then some (.esc (s ++ [.byte c]), ts)
    else if c.toNat < 32 then none
    else some (.str (s ++ [.byte c]), ts)
  | (.esc s, ts), .byte c => if c.toNat < 32 then none else some (.str (s ++ [.byte c]), ts)
  | st, .byte c => outside st c
  | (.str s, ts), .hole .text i => some (.str (s ++ [.hole .text i]), ts)
  | (.out, ts), .hole .digits i => some (.atom [.hole .digits i], ts)
  | (.atom l, ts), .hole .digits i => some (.atom (l ++ [.hole .digits i]), ts)
  | _, .hole _ _ => none

def run : St → List Sym → Option St
  | st, [] => some st
  | st, x :: xs => (step st x).bind fun st' => run st' xs

/-- The tokens of a text. -/
def lex (t : List Sym) : Option (List Tok) := (run (.out, []) t).bind St.close

theorem run_append : ∀ (a b : List Sym) (st : St), run st (a ++ b) = (run st a).bind fun st' => run st' b
  | [], _, _ => rfl
  | x :: a, b, st => by
    simp only [List.cons_append, run]
    cases step st x with
    | none => rfl
    | some st' => exact run_append a b st'

/-! ## Filling holes -/

abbrev Fill := Nat → List UInt8

def bytes (l : List UInt8) : List Sym := l.map .byte

def Sym.fill (σ : Fill) : Sym → List Sym
  | .byte c => [.byte c]
  | .hole _ i => bytes (σ i)

def fill (σ : Fill) (t : List Sym) : List Sym := t.flatMap (Sym.fill σ)

/-- The bytes of a filled template. -/
def text (σ : Fill) (t : List Sym) : List UInt8 :=
  t.flatMap fun | .byte c => [c] | .hole _ i => σ i

theorem bytes_text (σ : Fill) (t : List Sym) : bytes (text σ t) = fill σ t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases x <;> simp only [text, fill, bytes, List.flatMap_cons, List.map_append, Sym.fill] at ih ⊢ <;> rw [ih] <;> rfl

@[simp] theorem fill_append (σ : Fill) (a b : List Sym) : fill σ (a ++ b) = fill σ a ++ fill σ b := by
  simp [fill, List.flatMap_append]

def Tok.fill (σ : Fill) : Tok → Tok
  | .punct c => .punct c
  | .atom l => .atom (JsonText.fill σ l)
  | .str s => .str (JsonText.fill σ s)

def At.fill (σ : Fill) : At → At
  | .out => .out
  | .atom l => .atom (JsonText.fill σ l)
  | .str s => .str (JsonText.fill σ s)
  | .esc s => .esc (JsonText.fill σ s)

def St.fill (σ : Fill) (st : St) : St := (st.1.fill σ, st.2.map (Tok.fill σ))

/-- Reading the inside of a string: whether a backslash is open after it, or `none` where the bytes end the
string or are none of a string's. -/
def body : Bool → List UInt8 → Option Bool
  | e, [] => some e
  | true, c :: r => if c.toNat < 32 then none else body false r
  | false, c :: r =>
    if c.toNat = 34 ∨ c.toNat < 32 then none else body (decide (c.toNat = 92)) r

/-- The bytes stay inside a string and leave no backslash open. -/
def Body (v : List UInt8) : Prop := body false v = some false

def Digits (v : List UInt8) : Prop := v ≠ [] ∧ ∀ c ∈ v, 48 ≤ c.toNat ∧ c.toNat ≤ 57

/-- What a filling must be for the holes of a template. -/
def Good (σ : Fill) (t : List Sym) : Prop :=
  ∀ k i, Sym.hole k i ∈ t → match k with | .text => Body (σ i) | .digits => Digits (σ i)

theorem run_body : ∀ (v : List UInt8) (e e' : Bool) (s : List Sym) (ts : List Tok), body e v = some e' →
    run (if e then .esc s else .str s, ts) (bytes v) =
      some (if e' then .esc (s ++ bytes v) else .str (s ++ bytes v), ts)
  | [], e, e', s, ts, h => by
    simp only [body, Option.some.injEq] at h
    subst h; simp [bytes, run]
  | c :: r, true, e', s, ts, h => by
    simp only [body] at h
    by_cases hc : c.toNat < 32
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      have ih := run_body r false e' (s ++ [.byte c]) ts h
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      simp only [bytes, List.map_cons, run, ↓reduceIte, step, hc, Option.bind_some]
      simp only [bytes] at ih
      rw [ih]; simp
  | c :: r, false, e', s, ts, h => by
    simp only [body] at h
    by_cases hc : c.toNat = 34 ∨ c.toNat < 32
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      have h34 : ¬ c.toNat = 34 := fun x => hc (.inl x)
      have h32 : ¬ c.toNat < 32 := fun x => hc (.inr x)
      have ih := run_body r (decide (c.toNat = 92)) e' (s ++ [.byte c]) ts h
      simp only [bytes, List.map_cons, run, Bool.false_eq_true, ↓reduceIte, step, h34, h32]
      by_cases h92 : c.toNat = 92
      · simp only [h92, decide_true, ↓reduceIte, bytes] at ih
        simp only [h92, ↓reduceIte, Option.bind_some, ih]; simp
      · simp only [h92, decide_false, Bool.false_eq_true, ↓reduceIte, bytes] at ih
        simp only [h92, ↓reduceIte, Option.bind_some, ih]; simp

theorem step_digit (c : UInt8) (h : 48 ≤ c.toNat ∧ c.toNat ≤ 57) (ts : List Tok) :
    step (.out, ts) (.byte c) = some (.atom [.byte c], ts) ∧
    ∀ l, step (.atom l, ts) (.byte c) = some (.atom (l ++ [.byte c]), ts) := by
  have h1 : ¬ c.toNat = 34 := by omega
  have h2 : isPunct c = false := by simp [isPunct]; omega
  have h3 : isSpace c = false := by simp [isSpace]; omega
  have h4 : ¬ c.toNat < 32 := by omega
  constructor
  · simp [step, outside, h1, h2, h3, h4]
  · intro l; simp [step, outside, h1, h2, h3, h4]

theorem run_digits : ∀ (v : List UInt8) (l : List Sym) (ts : List Tok), (∀ c ∈ v, 48 ≤ c.toNat ∧ c.toNat ≤ 57) →
    run (.atom l, ts) (bytes v) = some (.atom (l ++ bytes v), ts)
  | [], l, ts, _ => by simp [bytes, run]
  | c :: r, l, ts, h => by
    have ih := run_digits r (l ++ [.byte c]) ts fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [bytes, List.map_cons, run, (step_digit c (h c List.mem_cons_self) ts).2, Option.bind_some] at ih ⊢
    rw [ih]; simp

theorem close_fill (σ : Fill) (st : St) : (st.fill σ).close = st.close.map (List.map (Tok.fill σ)) := by
  obtain ⟨p, ts⟩ := st
  cases p <;> simp [St.fill, At.fill, St.close, Tok.fill]

theorem step_byte_fill (σ : Fill) (st : St) (c : UInt8) :
    step (st.fill σ) (.byte c) = (step st (.byte c)).map (St.fill σ) := by
  have out : outside (st.fill σ) c = (outside st c).map (St.fill σ) := by
    unfold outside
    rw [close_fill]
    by_cases h1 : c.toNat = 34
    · simp only [h1, ↓reduceIte, Option.map_map]; congr 1
    simp only [h1, ↓reduceIte]
    by_cases h2 : isPunct c = true
    · simp only [h2, ↓reduceIte, Option.map_map]
      congr 1; funext ts; simp [St.fill, At.fill, Tok.fill]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : isSpace c = true
    · simp only [h3, ↓reduceIte, Option.map_map]; congr 1
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : c.toNat < 32
    · simp [h4]
    simp only [h4, ↓reduceIte]
    obtain ⟨p, ts⟩ := st
    cases p <;> simp [St.fill, At.fill, fill, Sym.fill]
  obtain ⟨p, ts⟩ := st
  cases p with
  | out => exact out
  | atom l => exact out
  | str s =>
    simp only [St.fill, At.fill, step]
    by_cases h1 : c.toNat = 34
    · simp [h1, St.fill, At.fill, Tok.fill]
    by_cases h2 : c.toNat = 92
    · simp [h2, St.fill, At.fill, fill, Sym.fill]
    by_cases h3 : c.toNat < 32 <;> simp [h1, h2, h3, St.fill, At.fill, fill, Sym.fill]
  | esc s =>
    simp only [St.fill, At.fill, step]
    by_cases h3 : c.toNat < 32 <;> simp [h3, St.fill, At.fill, fill, Sym.fill]

theorem run_hole_fill (σ : Fill) (st st' : St) (k : Kind) (i : Nat)
    (hg : match k with | .text => Body (σ i) | .digits => Digits (σ i)) (h : step st (.hole k i) = some st') :
    run (st.fill σ) (bytes (σ i)) = some (st'.fill σ) := by
  obtain ⟨p, ts⟩ := st
  cases k with
  | text =>
    cases p <;> simp only [step, reduceCtorEq, Option.some.injEq] at h
    subst h
    have := run_body (σ i) false false (fill σ ‹_›) (ts.map (Tok.fill σ)) hg
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    simp only [St.fill, At.fill, this, fill_append]
    simp [fill, Sym.fill]
  | digits =>
    obtain ⟨hne, hd⟩ := hg
    cases p with
    | out =>
      simp only [step, Option.some.injEq] at h
      subst h
      cases hv : σ i with
      | nil => exact absurd hv hne
      | cons c r =>
        rw [hv] at hd
        have := run_digits r [.byte c] (ts.map (Tok.fill σ)) fun x hx => hd x (List.mem_cons_of_mem _ hx)
        simp only [bytes, List.map_cons, run, St.fill, At.fill, (step_digit c (hd c List.mem_cons_self) _).1,
          Option.bind_some] at this ⊢
        rw [this]; simp [fill, Sym.fill, hv, bytes]
    | atom l =>
      simp only [step, Option.some.injEq] at h
      subst h
      simp only [St.fill, At.fill, run_digits (σ i) _ _ hd, fill_append]
      simp [fill, Sym.fill]
    | str s => simp [step] at h
    | esc s => simp [step] at h

theorem run_fill (σ : Fill) : ∀ (t : List Sym) (st st' : St), Good σ t → run st t = some st' →
    run (st.fill σ) (fill σ t) = some (st'.fill σ)
  | [], st, st', _, h => by
    simp only [run, Option.some.injEq] at h
    subst h; rfl
  | x :: t, st, st', hg, h => by
    simp only [run] at h
    cases hs : step st x with
    | none => simp [hs] at h
    | some st1 =>
      simp only [hs, Option.bind_some] at h
      have ih := run_fill σ t st1 st' (fun k i hm => hg k i (List.mem_cons_of_mem _ hm)) h
      have hx : fill σ (x :: t) = x.fill σ ++ fill σ t := by simp [fill]
      have h1 : run (st.fill σ) (x.fill σ) = some (st1.fill σ) := by
        cases x with
        | byte c => simp [Sym.fill, run, step_byte_fill, hs]
        | hole k i => exact run_hole_fill σ st st1 k i (hg k i List.mem_cons_self) hs
      rw [hx, run_append, h1, Option.bind_some, ih]

/-- **The tokens of a filled template are the template's, filled.** -/
theorem lex_fill (σ : Fill) (t : List Sym) (ts : List Tok) (hg : Good σ t) (h : lex t = some ts) :
    lex (fill σ t) = some (ts.map (Tok.fill σ)) := by
  unfold lex at h ⊢
  cases hr : run (.out, []) t with
  | none => simp [hr] at h
  | some st =>
    simp only [hr, Option.bind_some] at h
    have := run_fill σ t _ st hg hr
    have h0 : St.fill σ (At.out, []) = (.out, []) := rfl
    rw [h0] at this
    rw [this, Option.bind_some, close_fill, h]; rfl

/-! ## The tree -/

mutual
/-- A JSON value, its strings and numbers as they are written. -/
inductive Tree where
  | atom (l : List Sym)
  | str (s : List Sym)
  | arr (xs : Trees)
  | obj (ms : Members)
inductive Trees where
  | nil
  | cons (v : Tree) (r : Trees)
inductive Members where
  | nil
  | cons (key : List Sym) (v : Tree) (r : Members)
end

mutual
def Tree.fill (σ : Fill) : Tree → Tree
  | .atom l => .atom (JsonText.fill σ l)
  | .str s => .str (JsonText.fill σ s)
  | .arr xs => .arr (xs.fill σ)
  | .obj ms => .obj (ms.fill σ)
def Trees.fill (σ : Fill) : Trees → Trees
  | .nil => .nil
  | .cons v r => .cons (v.fill σ) (r.fill σ)
def Members.fill (σ : Fill) : Members → Members
  | .nil => .nil
  | .cons k v r => .cons (JsonText.fill σ k) (v.fill σ) (r.fill σ)
end

/-- `c` when the next token is that mark. -/
def eat (c : Nat) : List Tok → Option (List Tok)
  | .punct d :: r => if d.toNat = c then some r else none
  | _ => none

mutual
/-- One value, and the tokens after it. The number is fuel. -/
def pVal : Nat → List Tok → Option (Tree × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .atom l :: r => some (.atom l, r)
    | .str s :: r => some (.str s, r)
    | .punct c :: r =>
      if c.toNat = 91 then
        match eat 93 r with
        | some r' => some (.arr .nil, r')
        | none => (pVal n r).bind fun v => (pTail n v.2).map fun x => (.arr (.cons v.1 x.1), x.2)
      else if c.toNat = 123 then
        match eat 125 r with
        | some r' => some (.obj .nil, r')
        | none => (pMember n r).map fun x => (.obj x.1, x.2)
      else none
    | [] => none
/-- The rest of an array after a value. -/
def pTail : Nat → List Tok → Option (Trees × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match eat 93 ts with
    | some r => some (.nil, r)
    | none => (eat 44 ts).bind fun r => (pVal n r).bind fun v => (pTail n v.2).map fun x => (.cons v.1 x.1, x.2)
/-- A member and the rest of its object. -/
def pMember : Nat → List Tok → Option (Members × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .str k :: r => (eat 58 r).bind fun r => (pVal n r).bind fun v =>
      match eat 125 v.2 with
      | some r' => some (.cons k v.1 .nil, r')
      | none => (eat 44 v.2).bind fun r => (pMember n r).map fun x => (.cons k v.1 x.1, x.2)
    | _ => none
end

/-- The tree of all the tokens. -/
def parse (ts : List Tok) : Option Tree :=
  (pVal (ts.length + 1) ts).bind fun v => if v.2 = [] then some v.1 else none

/-- **What a text says.** -/
def read (t : List Sym) : Option Tree := (lex t).bind parse

theorem eat_fill (σ : Fill) (c : Nat) (ts : List Tok) :
    eat c (ts.map (Tok.fill σ)) = (eat c ts).map (List.map (Tok.fill σ)) := by
  cases ts with
  | nil => rfl
  | cons t r =>
    cases t with
    | punct d => by_cases h : d.toNat = c <;> simp [eat, Tok.fill, h]
    | atom _ => rfl
    | str _ => rfl

theorem p_fill (σ : Fill) : ∀ (n : Nat),
    (∀ ts, pVal n (ts.map (Tok.fill σ)) = (pVal n ts).map fun x => (x.1.fill σ, x.2.map (Tok.fill σ))) ∧
    (∀ ts, pTail n (ts.map (Tok.fill σ)) = (pTail n ts).map fun x => (x.1.fill σ, x.2.map (Tok.fill σ))) ∧
    (∀ ts, pMember n (ts.map (Tok.fill σ)) = (pMember n ts).map fun x => (x.1.fill σ, x.2.map (Tok.fill σ)))
  | 0 => ⟨fun _ => by simp [pVal], fun _ => by simp [pTail], fun _ => by simp [pMember]⟩
  | n + 1 => by
    obtain ⟨iv, it, im⟩ := p_fill σ n
    refine ⟨fun ts => ?_, fun ts => ?_, fun ts => ?_⟩
    · cases ts with
      | nil => simp [pVal]
      | cons t r =>
        cases t with
        | atom l => simp [pVal, Tok.fill, Tree.fill]
        | str s => simp [pVal, Tok.fill, Tree.fill]
        | punct c =>
          simp only [List.map_cons, Tok.fill, pVal, eat_fill]
          by_cases h1 : c.toNat = 91
          · simp only [h1, ↓reduceIte]
            cases eat 93 r with
            | some r' => simp [Tree.fill, Trees.fill]
            | none =>
              simp only [Option.map_none, iv]
              cases pVal n r with
              | none => rfl
              | some v =>
                simp only [Option.map_some, Option.bind_some, it]
                cases pTail n v.2 <;> simp [Tree.fill, Trees.fill]
          simp only [h1, ↓reduceIte]
          by_cases h2 : c.toNat = 123
          · simp only [h2, ↓reduceIte]
            cases eat 125 r with
            | some r' => simp [Tree.fill, Members.fill]
            | none =>
              simp only [Option.map_none, im]
              cases pMember n r <;> simp [Tree.fill]
          · simp [h2]
    · simp only [pTail, eat_fill]
      cases eat 93 ts with
      | some r => simp [Trees.fill]
      | none =>
        simp only [Option.map_none]
        cases eat 44 ts with
        | none => rfl
        | some r =>
          simp only [Option.map_some, Option.bind_some, iv]
          cases pVal n r with
          | none => rfl
          | some v =>
            simp only [Option.map_some, Option.bind_some, it]
            cases pTail n v.2 <;> simp [Trees.fill]
    · cases ts with
      | nil => simp [pMember]
      | cons t r =>
        cases t with
        | atom l => simp [pMember, Tok.fill]
        | punct c => simp [pMember, Tok.fill]
        | str k =>
          simp only [List.map_cons, Tok.fill, pMember, eat_fill]
          cases eat 58 r with
          | none => rfl
          | some r1 =>
            simp only [Option.map_some, Option.bind_some, iv]
            cases pVal n r1 with
            | none => rfl
            | some v =>
              simp only [Option.map_some, Option.bind_some, eat_fill]
              cases eat 125 v.2 with
              | some r' => simp [Members.fill]
              | none =>
                simp only [Option.map_none]
                cases eat 44 v.2 with
                | none => rfl
                | some r2 =>
                  simp only [Option.map_some, Option.bind_some, im]
                  cases pMember n r2 <;> simp [Members.fill]

theorem parse_fill (σ : Fill) (ts : List Tok) (T : Tree) (h : parse ts = some T) :
    parse (ts.map (Tok.fill σ)) = some (T.fill σ) := by
  unfold parse at h ⊢
  rw [List.length_map, (p_fill σ _).1]
  cases hv : pVal (ts.length + 1) ts with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Option.bind_some] at h
    by_cases h2 : v.2 = []
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      simp [h2, h]
    · simp [h2] at h

/-- **A filled template says what the template says, with its holes filled.** -/
theorem read_fill (σ : Fill) (t : List Sym) (T : Tree) (hg : Good σ t) (h : read t = some T) :
    read (bytes (text σ t)) = some (T.fill σ) := by
  rw [bytes_text]
  unfold read at h ⊢
  cases hl : lex t with
  | none => simp [hl] at h
  | some ts =>
    simp only [hl, Option.bind_some] at h
    rw [lex_fill σ t ts hg hl, Option.bind_some, parse_fill σ ts T h]

#assert_std_axioms read_fill

end PanZk.Passkey.JsonText

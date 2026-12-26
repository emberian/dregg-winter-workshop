-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Accounts

/-!
# When a handler goes through

`Sweep` says of a run that went through what it did. `walk` is for the other direction: it goes one way through a handler on symbols, and gives beside the state that the way ends in what the way needs (`Need`):
of a word that is not known that it is as a test asks, and of the runtime that it answers a call. `walk_goes`: where these are so, the evaluation ends with `ok`, in that state.

* At a branch whose test is not known the way is told which side to take (`Way.picks`), and that the test says so is one of the needs. A loop is gone through round by round, as long as its test is known.
* What can be read is asked of the memory that the handler begins with (`Reach`): so many bytes of each region. Nothing else is.
* `knows_goes`, `loose_goes`: a piece that is gone through by itself, from a state that forgets what it writes to one that does. So the levels of a path are not multiplied.
* `Serves`, `Pays`, `Rents`: the runtime answers when it is asked well. It is the converse of `Tidy'` and `SystemDoes`, and each of it is what Agave 4.3 does. The lemmas `*_met` say of each kind of call that a way needs when it is so.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-! ## Statements that end with `ok` -/

/-- With enough rounds the statement ends, with this memory. -/
def Thru (S : Runtime) (d : Nat) (s : Stm) (g g' : GuestMem) : Prop := ∃ N, ∀ n, N ≤ n → s.eval S statements n d g = .ok g'

section
variable {S : Runtime} {d : Nat} {s a b : Stm} {t : Test} {g m g' : GuestMem}

theorem Thru.now (h : ∀ n, s.eval S statements (n + 1) d g = .ok g') : Thru S d s g g' := ⟨1, fun n hn => by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h k⟩

theorem Thru.runs (h : Thru S d s g g') : Runs S statements [s] g g' := by
  obtain ⟨N, h⟩ := h; exact ⟨N, d, g', h N (Nat.le_refl _), rfl⟩

/-- As the plan of a run says it: some number of rounds is enough. -/
theorem Thru.ok (h : Thru S d s g g') : ∃ n, s.eval S statements n d g = .ok g' := by obtain ⟨N, h⟩ := h; exact ⟨N, h N (Nat.le_refl _)⟩

theorem Thru.seq (h1 : Thru S d a g m) (h2 : Thru S d b m g') : Thru S d (.seq a b) g g' := by
  obtain ⟨N1, h1⟩ := h1; obtain ⟨N2, h2⟩ := h2
  refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (a.eval S statements (k + 1) d g).bind (b.eval S statements (k + 1) d) = _
  rw [h1 _ (by omega)]; exact h2 _ (by omega)

theorem Thru.held (h : t.val g = some true) : Thru S d (.unless t s) g g := .now fun n => by
  show (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S statements (n + 1) d g) = _; rw [h]

theorem Thru.other (h : t.val g = some false) (k : Thru S d s g g') : Thru S d (.unless t s) g g' := by
  obtain ⟨N, k⟩ := k
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S statements (i + 1) d g) = _
  rw [h]; exact k _ (by omega)

theorem Thru.last (k : Thru S d s g g') (h : t.val g' = some false) : Thru S d (.loop s t) g g' := by
  obtain ⟨N, k⟩ := k
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (s.eval S statements (i + 1) d g).bind (fun g => match t.val g with | none => Res.no | some true => (Stm.loop s t).eval S statements i d g | some false => .ok g) = _
  rw [k _ (by omega)]; show (match t.val g' with | none => Res.no | some true => (Stm.loop s t).eval S statements i d g' | some false => .ok g') = _; rw [h]

theorem Thru.round (k : Thru S d s g m) (h : t.val m = some true) (j : Thru S d (.loop s t) m g') : Thru S d (.loop s t) g g' := by
  obtain ⟨N, k⟩ := k; obtain ⟨M, j⟩ := j
  refine ⟨N + M + 1, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (s.eval S statements (i + 1) d g).bind (fun g => match t.val g with | none => Res.no | some true => (Stm.loop s t).eval S statements i d g | some false => .ok g) = _
  rw [k _ (by omega)]; show (match t.val m with | none => Res.no | some true => (Stm.loop s t).eval S statements i d m | some false => .ok m) = _; rw [h]
  exact j _ (by omega)

theorem Thru.called {f : Nat} (hd : d < 63) (hf : statements[f]? = some b) (k : Thru S (d + 1) b g g') : Thru S d (.call f) g g' := by
  obtain ⟨N, k⟩ := k
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (if d < 63 then match statements[f]? with | some b => b.eval S statements i (d + 1) g | none => Res.no else .no) = _
  rw [ite_eq_left hd, hf]; exact k _ (by omega)

theorem Thru.sys {name : UInt32} {args : List E} {vs : List UInt64} (hv : vals g args = some vs) (hs : S name vs g = some (0, g')) : Thru S d (.sys name args) g g' := .now fun n => by
  show Res.of ((vals g args).bind fun vs => (S name vs g).bind fun (r, g') => if r = 0 then some g' else none) = _
  rw [hv, Option.bind_some, hs]; rfl
end

/-! ## What can be read and written -/

/-- A program may write where it may read, but for its own text. -/
theorem store_some {g : GuestMem} (F : Flat g) {w : MemWidth} {a : UInt64} (v : UInt64) (r : Readable g a (size w)) (hi : 2 ^ 32 ≤ a.toNat) : ∃ g', g.store w a v = some g' := by
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize; have := size_pos w
  obtain ⟨-, reg⟩ := region_cases F (size_pos w).1 (size_pos w).2 r
  unfold GuestMem.store
  simp only [offsetOf_eq, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat, size_bytes, F.stackW, F.heapW, F.inputW, ite_true, storeExtRegions]
  rcases reg with r | r | r | r
  · rw [ite_eq_left (by omega)]; exact ⟨_, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact ⟨_, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact ⟨_, rfl⟩
  · omega

/-- The first `C r` bytes of each region can be read when the handler begins. -/
def Reach (ε : Env) (U : List Nat) (C : Nat → Nat) : Prop := ∀ r ∈ U, ∀ p w, p + size w ≤ C r → Readable ε.g0 (ε.at_ r p) (size w)

/-- The word that an expression is, where all that it reads can be read. -/
def E.can (U : List Nat) (C : Nat → Nat) (l : List Cell) : E → Option V
  | .lit v => some (.lit v)
  | .ld w a o => (a.can U C l).bind fun a => (locOf U w a o).bind fun x => if x.2 + size w ≤ C x.1 then Sym.look w x.1 x.2 l else none
  -- A division has no word where the divisor is zero, so none is taken for certain.
  | .bin op a b => if op ≠ .div ∧ op ≠ .mod then (a.can U C l).bind fun a => (b.can U C l).map (mk op a) else none

/-- A word of the memory that can be read, whatever it is. -/
def E.there (U : List Nat) (C : Nat → Nat) (l : List Cell) : E → Bool
  | .ld w a o => match a.can U C l with
    | some u => match locOf U w u o with | some x => decide (x.2 + size w ≤ C x.1) | none => false
    | none => false
  | _ => false

/-- Whether a test holds, when both words are constants. -/
def Test.told (U : List Nat) (C : Nat → Nat) (l : List Cell) (t : Test) : Option Bool := match t.a.can U C l, t.b.can U C l with
  | some (.lit u), some (.lit v) => some (evalJcc64 t.op u v)
  | _, _ => none

/-- One of the tests is to hold: what is to be so for that, without those known to fail; `none` within where one is known to hold. -/
def asked (U : List Nat) (C : Nat → Nat) (l : List Cell) : List Test → Option (Option (List Fact))
  | [] => some (some [])
  | t :: ts => (t.a.can U C l).bind fun x => (t.b.can U C l).bind fun y => (asked U C l ts).bind fun r =>
    match x, y with
    | .lit u, .lit v => some (if evalJcc64 t.op u v then none else r)
    | x, y => some (r.map (⟨t.op, x, y, true⟩ :: ·))

/-- The tests of a statement that refuses unless one of them holds. -/
def Stm.chain : Stm → Option (List Test)
  | .refuse _ => some []
  | .unless t s => s.chain.map (t :: ·)
  | _ => none

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {g g' : GuestMem} {d : Nat}

theorem E.can_sym : ∀ {e : E} {v : V}, e.can U C s.cells = some v → e.sym U s.cells = some v
  | .lit _, _, h => h
  | .ld w a o, v, h => by
    simp only [E.can, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, x, hx, h⟩ := h
    split at h
    · simp only [E.sym, can_sym hu, Option.bind_some, hx]; exact h
    · cases h
  | .bin op a b, v, h => by
    unfold E.can at h
    split at h
    case isFalse => cases h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, t, ht, rfl⟩ := h
    simp only [E.sym, can_sym hu, can_sym ht, Option.bind_some, Option.map_some]

theorem E.can_val (H : Holds ε U s g) (R : Reach ε U C) : ∀ {e : E} {v : V}, e.can U C s.cells = some v → e.val g = some (v.val ε)
  | .lit _, _, h => by cases h; rfl
  | .ld w a o, v, h => by
    have hs := E.can_sym h
    simp only [E.can, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, ⟨r, p⟩, hx, h⟩ := h
    split at h
    · rename_i c
      obtain ⟨h1, h2, h3⟩ := loc_val (ε := ε) H.lay hx
      have rd : Readable g (ε.at_ r p) (size w) := by unfold Readable; rw [H.frame.rd]; exact R r h1 p w c
      have l := load_word H.flat rd
      show (a.val g).bind (fun a => g.load w (a + off (.ofNat o))) = _
      rw [can_val H R hu, Option.bind_some, h3, l]
      exact congrArg some (H.reads w r p v h1 h2 h _ l)
    · cases h
  | .bin op a b, v, h => by
    unfold E.can at h
    split at h
    case isFalse => cases h
    rename_i no
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, t, ht, rfl⟩ := h
    rw [E.bin_val no, can_val H R hu, can_val H R ht, mk_val]; rfl

theorem E.there_val (H : Holds ε U s g) (R : Reach ε U C) {e : E} (h : e.there U C s.cells = true) : ∃ x, e.val g = some x := by
  unfold E.there at h
  split at h
  · rename_i w a o
    split at h
    · rename_i u hu
      split at h
      · rename_i x hx
        obtain ⟨h1, h2, h3⟩ := loc_val (ε := ε) H.lay hx
        refine ⟨wordOf (memOf g).byte (ε.at_ x.1 x.2) w, ?_⟩
        show (a.val g).bind (fun a => g.load w (a + off (.ofNat o))) = _
        rw [E.can_val H R hu, Option.bind_some, h3]
        exact load_word H.flat (by unfold Readable; rw [H.frame.rd]; exact R _ h1 _ w (of_decide_eq_true h))
      · cases h
    · cases h
  · cases h

theorem Test.can_val (H : Holds ε U s g) (R : Reach ε U C) {t : Test} {x y : V} (hx : t.a.can U C s.cells = some x) (hy : t.b.can U C s.cells = some y) : t.val g = some (evalJcc64 t.op (x.val ε) (y.val ε)) := by
  show (t.a.val g).bind (fun a => (t.b.val g).map (evalJcc64 t.op a)) = _
  rw [E.can_val H R hx, E.can_val H R hy]; rfl

theorem Test.told_val (H : Holds ε U s g) (R : Reach ε U C) {t : Test} {c : Bool} (h : t.told U C s.cells = some c) : t.val g = some c := by
  unfold Test.told at h
  split at h
  · rename_i u v hu hv; cases h; exact Test.can_val H R hu hv
  · cases h

theorem asked_goes (H : Holds ε U s g) (R : Reach ε U C) (sc : s.scoped = true) : ∀ {c : List Test} {r : Option (List Fact)}, asked U C s.cells c = some r →
    (∀ t ∈ c, ∃ b, t.val g = some b) ∧ ((∀ l, r = some l → ∃ f ∈ l, f.holds ε) → ∃ t ∈ c, t.val g = some true) ∧ ∀ l, r = some l → ∀ f ∈ l, f.a.before s.given = true ∧ f.b.before s.given = true
  | [], r, h => by
    cases h
    exact ⟨fun _ h => (by cases h), fun h => (by obtain ⟨_, h, _⟩ := h _ rfl; cases h), fun l hl f hf => (by cases hl; cases hf)⟩
  | t :: ts, r, h => by
    simp only [asked, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, r', hr, h⟩ := h
    obtain ⟨i1, i2, i3⟩ := asked_goes H R sc hr
    have tv := Test.can_val H R hx hy
    refine ⟨fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ ⟨_, tv⟩) (i1 u), ?_⟩
    have tail : (∃ t ∈ ts, t.val g = some true) → ∃ u ∈ t :: ts, u.val g = some true := fun ⟨u, hu, q⟩ => ⟨u, List.mem_cons_of_mem _ hu, q⟩
    split at h
    · simp only [Option.some.injEq] at h
      split at h
      · rename_i q; subst h
        exact ⟨fun _ => ⟨t, List.mem_cons_self, tv.trans (congrArg some q)⟩, fun _ h => (by cases h)⟩
      · subst h; exact ⟨fun k => tail (i2 k), i3⟩
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun k => ?_, fun l hl f hf => ?_⟩
      · cases r' with
        | none => exact tail (i2 fun _ h => by cases h)
        | some l' =>
          obtain ⟨f, hf, q⟩ := k _ rfl
          rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨t, List.mem_cons_self, tv.trans (congrArg some q)⟩
          · exact tail (i2 fun l e => by cases e; exact ⟨f, hf, q⟩)
      · simp only [Option.map_eq_some_iff] at hl
        obtain ⟨l', rfl, rfl⟩ := hl
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨sym_before sc (E.can_sym hx), sym_before sc (E.can_sym hy)⟩
        · exact i3 _ rfl f hf

/-- A statement that refuses unless one of some tests holds, where one does. -/
theorem chain_goes : ∀ {b : Stm} {ts : List Test}, b.chain = some ts → (∀ t ∈ ts, ∃ c, t.val g = some c) → (∃ t ∈ ts, t.val g = some true) → Thru S d b g g
  | .refuse _, _, h, _, q => by cases h; obtain ⟨_, h, _⟩ := q; cases h
  | .unless t b, ts, h, all, q => by
    simp only [Stm.chain, Option.map_eq_some_iff] at h
    obtain ⟨ts', hb, rfl⟩ := h
    obtain ⟨c, hc⟩ := all t List.mem_cons_self
    cases c with
    | true => exact .held hc
    | false =>
      refine .other hc (chain_goes hb (fun u hu => all u (List.mem_cons_of_mem _ hu)) ?_)
      obtain ⟨u, hu, q⟩ := q
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [hc] at q; cases q
      · exact ⟨u, hu, q⟩
  | .skip, _, h, _, _ | .st .., _, h, _, _ | .sys .., _, h, _, _ | .seq .., _, h, _, _ | .loop .., _, h, _, _ | .call _, _, h, _, _ | .raw _, _, h, _, _ => by cases h
end

/-! ## A way through -/

/-- What a way needs: that one of some facts holds, or that the runtime answers a call from a state. With it what had been called and done before. -/
inductive Need where
  | fact (l : List Fact) (log : List Call) (evs : List Ev)
  | call (name : UInt32) (args : List V) (s : Sym) (log : List Call) (evs : List Ev)
  deriving DecidableEq, Repr, Inhabited

def Need.met (S : Runtime) (ε : Env) (U : List Nat) : Need → Prop
  | .fact l log evs => (∀ c ∈ log, c.holds S ε U) → (∀ e ∈ evs, e.holds S ε U) → ∃ f ∈ l, f.holds ε
  | .call name args s log evs => (∀ c ∈ log, c.holds S ε U) → (∀ e ∈ evs, e.holds S ε U) → ∀ g, Holds ε U s g → ∃ m, S name (args.map (V.val ε)) g = some (0, m)

/-- A state on a way, and which sides are to be taken further on. -/
structure Way where
  sym : Sym
  log : List Call
  evs : List Ev
  picks : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- One of `l` is to hold. -/
def Way.want (a : Way) (l : List Fact) : Way × List Need :=
  if l ∈ a.sym.facts then (a, []) else ({ a with sym := { a.sym with facts := l :: a.sym.facts } }, [.fact l a.log a.evs])

/-! ## Calls whose effect is known -/

def findNotes : List (Nat × Nat) := (List.range 4).map fun j => (0, pdaAt - heap + 8 * j)

/-- After an address was found: it and its bump have names. The call is noted twice, with the bump and without it. -/
def Way.found (U : List Nat) (a : Way) (us : List V) : Option Way := match us with
  | [.lit p, k, i, .lit q, .lit b] =>
    if p = .ofNat slices ∧ q = .ofNat pdaAt ∧ b = .ofNat bumpAt ∧ 0 ∈ U ∧ us.all (·.before a.sym.given) = true then
      some ⟨a.sym.over [⟨0, pdaAt - heap, some 32⟩, ⟨0, bumpAt - heap, some 1⟩] (findNotes ++ [(0, bumpAt - heap)]),
        ⟨sysFindPda, [.lit p, k, i, .lit q, .lit b], a.sym.cells, a.sym.given, findNotes ++ [(0, bumpAt - heap)]⟩ :: ⟨sysFindPda, [.lit p, k, i, .lit q, .lit b], a.sym.cells, a.sym.given, findNotes⟩ :: a.log, a.evs, a.picks⟩
    else none
  | _ => none

def makeOuts (p t len : Nat) (two : Bool) : List Span := [⟨0, infosAt - heap, some 112⟩, ⟨t, aOwner, some (48 + len)⟩] ++ if two then [⟨p, aLamports, some 8⟩] else []
/-- What is known of an account that was made: its length and its owner; and the lamports of it and of who paid `v` for it. -/
def ownCells (t : Nat) (len : UInt64) : List Cell :=
  [.word .b8 t aLen (.lit len), .word .b8 t (aOwner + 0) (.old .b8 rProg 0), .word .b8 t (aOwner + 8) (.old .b8 rProg 8), .word .b8 t (aOwner + 16) (.old .b8 rProg 16), .word .b8 t (aOwner + 24) (.old .b8 rProg 24)]
def makeCells (p t : Nat) (len : UInt64) (two : Bool) (x y v : V) : List Cell :=
  ownCells t len ++ if two then [.word .b8 p aLamports (.bin .sub x v), .word .b8 t aLamports (.bin .add y v)] else [.word .b8 t aLamports y]

/-- The account that is to be made in this state: by whom, which, what it is paid, its size, and whether it is paid anything. -/
def toMake (U : List Nat) (cells : List Cell) : Option (Nat × Nat × V × UInt64 × Bool) :=
  let l (o : Nat) := Sym.look .b8 0 (o - heap) cells
  match l cPayer, l cTarget, l createF.cMetas, l (ixData + 12), l (ixData + 4) with
  | some (.ptr p 0), some (.ptr t 0), some (.lit n), some (.lit len), some v =>
    if p ≠ t ∧ 1 ≤ p ∧ p ≤ 32 ∧ 1 ≤ t ∧ t ≤ 32 ∧ len.toNat ≤ growth ∧ (0 ∈ U ∧ rProg ∈ U ∧ p ∈ U ∧ t ∈ U) ∧ (n = 2 ∨ n = 1) ∧ Sym.look .b8 p aLen cells = some (.old .b8 p aLen) ∧ Sym.look .b8 t aLen cells = some (.old .b8 t aLen) ∧
      ((createWords p t (.lit len) n.toNat).all fun (w, a, v) => Sym.look w 0 (a - heap) cells = some v && decide (heap ≤ a ∧ a + size w ≤ heap + 32768)) = true then some (p, t, v, len, n = 2) else none
  | _, _, _, _, _ => none

/-- After a call of the runtime that went through. -/
def Way.after (U : List Nat) (a : Way) (name : UInt32) (args : List E) (us : List V) : Option Way :=
  if Stm.sys name args = transferCall then (toMove U a.sym.cells).bind fun (p, t, v) => (Sym.look .b8 p aLamports a.sym.cells).bind fun x => (Sym.look .b8 t aLamports a.sym.cells).map fun y =>
    { a with sym := moved (a.sym.lose (moveOuts p t)) p t x y v }
  else if Stm.sys name args = invocation then (toMake U a.sym.cells).bind fun (p, t, v, len, two) => (Sym.look .b8 p aLamports a.sym.cells).bind fun x => (Sym.look .b8 t aLamports a.sym.cells).map fun y =>
    { a with sym := { a.sym.lose (makeOuts p t len.toNat two) with cells := makeCells p t len two x y v ++ (a.sym.lose (makeOuts p t len.toNat two)).cells } }
  else if name = sysFindPda then a.found U us
  else (next U ⟨⟨a.sym, a.log, [.sys name args]⟩, a.evs⟩).bind fun b => if b.at_.rest = [] then some ⟨b.at_.sym, b.at_.log, b.evs, a.picks⟩ else none

/-- **The way through a statement**, and what it needs. `C`: how many bytes of each region can be read. -/
def walk (U : List Nat) (C : Nat → Nat) : Nat → Nat → Stm → Way → Option (Way × List Need)
  | 0, _, _, _ => none
  | n + 1, d, s, a =>
    match s with
    | .skip => some (a, [])
    | .refuse _ => none
    | .raw _ | .ask .. | .ite .. => none
    | .st w e o v => (e.can U C a.sym.cells).bind fun p => (locOf U w p o).bind fun x => if x.1 ≤ 32 ∧ x.2 + size w ≤ C x.1 then match v.can U C a.sym.cells with
      | some u => some ({ a with sym := { a.sym with cells := .word w x.1 x.2 u :: a.sym.cells } }, [])
      | none => if v.there U C a.sym.cells = true then
          some ({ a with sym := if w = .b8 then (a.sym.lose [⟨x.1, x.2, some (size w)⟩]).give x.1 x.2 else a.sym.lose [⟨x.1, x.2, some (size w)⟩] }, [])
        else none
      else none
    | .seq x y => (walk U C n d x a).bind fun m => (walk U C n d y m.1).map fun b => (b.1, m.2 ++ b.2)
    | .loop b t => (walk U C n d b a).bind fun m => (t.told U C m.1.sym.cells).bind fun c =>
      if c then (walk U C n d (.loop b t) m.1).map fun b => (b.1, m.2 ++ b.2) else some m
    | .call f =>
      if f = fPermute then
        if d < 62 ∧ C 0 = 32768 then (next U ⟨⟨a.sym, a.log, [.call f]⟩, a.evs⟩).bind fun b => if b.at_.rest = [] then some (⟨b.at_.sym, b.at_.log, b.evs, a.picks⟩, []) else none else none
      else if d < 63 then (statements[f]?).bind fun b => walk U C n (d + 1) b a else none
    | .unless t b =>
      match b.chain with
      | some ts => (asked U C a.sym.cells (t :: ts)).bind fun r => match r with
        | none => some (a, [])
        | some l => some (a.want l)
      | none =>
        match t.told U C a.sym.cells with
        | some true => some (a, [])
        | some false => walk U C n d b a
        | none => (t.a.can U C a.sym.cells).bind fun x => (t.b.can U C a.sym.cells).bind fun y => match a.picks with
          | [] => none
          | c :: ps =>
            let w := ({ a with picks := ps } : Way).want [⟨t.op, x, y, c⟩]
            if c then some w else (walk U C n d b w.1).map fun b => (b.1, w.2 ++ b.2)
    | .sys name args => if args.all (fun e => (e.can U C a.sym.cells).isSome) then
        (symArgs U a.sym.cells args).bind fun us => (a.after U name args us).map fun b => (b, [.call name us a.sym a.log a.evs])
      else none

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {g g' : GuestMem}

/-- The memory is as the state says, and what is asked of where the handler began is so. -/
structure Stood (S : Runtime) (ε : Env) (U : List Nat) (C : Nat → Nat) (a : Way) (g : GuestMem) : Prop where
  holds : Holds ε U a.sym g
  ground : Ground ε U
  reach : Reach ε U C
  log : ∀ c ∈ a.log, c.holds S ε U
  evs : ∀ e ∈ a.evs, e.holds S ε U
  tight : Trail.tight ⟨⟨a.sym, a.log, []⟩, a.evs⟩ = true

theorem Reach.grows {ε' : Env} {n : Nat} (h : Reach ε U C) (G : ε.Grows ε' n) : Reach ε' U C := by
  unfold Reach Env.at_ at *; rw [G.base, G.g0]; exact h

theorem Stood.scoped {a : Way} (h : Stood S ε U C a g) : a.sym.scoped = true := by
  have := h.tight; simp only [Trail.tight, Bool.and_eq_true] at this; exact this.1.1

theorem want_ok {a : Way} {l : List Fact} (st : Stood S ε U C a g) (sc : ∀ f ∈ l, f.a.before a.sym.given = true ∧ f.b.before a.sym.given = true) (h : ∀ x ∈ (a.want l).2, x.met S ε U) :
    (∃ f ∈ l, f.holds ε) ∧ Stood S ε U C (a.want l).1 g ∧ (a.want l).1.sym.given = a.sym.given := by
  unfold Way.want at h ⊢
  split at h
  · rename_i c; rw [ite_eq_left c]; exact ⟨st.holds.facts l c, st, rfl⟩
  · rename_i c; rw [ite_eq_right c]
    have q := h _ (List.mem_singleton_self _) st.log st.evs
    have t := st.tight; simp only [Trail.tight, Bool.and_eq_true] at t
    refine ⟨q, ⟨st.holds.found (l := [l]) fun c hc => by cases List.mem_singleton.1 hc; exact q, st.ground, st.reach, st.log, st.evs, ?_⟩, rfl⟩
    simp only [Trail.tight, Bool.and_eq_true]
    exact ⟨⟨facts_scoped (l := [l]) t.1.1 fun c hc => by cases List.mem_singleton.1 hc; exact sc, t.1.2⟩, t.2⟩

theorem args_val {s : Sym} (H : Holds ε U s g) (R : Reach ε U C) : ∀ {es : List E} {us : List V}, es.all (fun e => (e.can U C s.cells).isSome) = true → symArgs U s.cells es = some us → vals g es = some (us.map (V.val ε))
  | [], _, _, h => by cases h; rfl
  | e :: es, us, a, h => by
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at a
    obtain ⟨⟨v, hv⟩, a⟩ := a
    simp only [symArgs, E.can_sym hv, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨ws, hw, rfl⟩ := h
    simp only [vals, E.can_val H R hv, args_val H R a hw, Option.bind_some, Option.map_some, List.map_cons]

/-! ### The permutation goes through -/

/-- Instructions that load and store at constant places of the heap; `A`: the registers that are known to hold a constant. -/
def rawFine : List Insn → (Reg → Option UInt64) → Bool
  | [], _ => true
  | i :: is, A =>
    let inside (a : UInt64) (w : MemWidth) : Bool := decide (heap ≤ a.toNat ∧ a.toNat + size w ≤ heap + 32768)
    match i with
    | .alu64Imm op d _ => op != .div && op != .mod && op != .sdiv && op != .smod && rawFine is fun r => if r = d then none else A r
    | .alu64Reg op d _ => op != .div && op != .mod && op != .sdiv && op != .smod && rawFine is fun r => if r = d then none else A r
    | .lddw d v => rawFine is fun r => if r = d then some v else A r
    | .ldx w d r o => (match A r with | some a => inside (a + off o) w | none => false) && rawFine is fun r => if r = d then none else A r
    | .stx w d _ o => (match A d with | some a => inside (a + off o) w | none => false) && rawFine is A
    | _ => false

theorem alu_some {op : AluOp} (h : (op != .div && op != .mod && op != .sdiv && op != .smod) = true) (b : Bool) (x y : UInt64) : ∃ z, evalAlu64 .v3 op b x y = some z := by
  cases op <;> first | exact absurd h (by decide) | exact ⟨_, rfl⟩ | (cases b <;> exact ⟨_, rfl⟩)

theorem heap_there {g : GuestMem} (R : Roomy 32768 g) {a : UInt64} {n : Nat} (h : heap ≤ a.toNat ∧ a.toNat + n ≤ heap + 32768) : Readable g a n := fun k hk => by
  have := R (a.toNat + k) (by omega) (by omega)
  rwa [← ofNat_add, UInt64.ofNat_toNat] at this

theorem raw_goes_ : ∀ (is : List Insn) {A : Reg → Option UInt64} {R : Regs} {g : GuestMem}, rawFine is A = true → (∀ r v, A r = some v → R r = v) → Flat g → Roomy 32768 g →
    ∃ R' g', rawRun is (R, g) = some (R', g') ∧ Keeps [(heap, 32768)] g g'
  | [], _, R, g, _, _, F, _ => ⟨R, g, rfl, .refl F⟩
  | i :: is, A, R, g, h, k, F, Ro => by
    have h0 : heap = 12884901888 := rfl
    have forget : ∀ {d : Reg} {v : UInt64} (r : Reg) (x : UInt64), (if r = d then none else A r) = some x → R.set d v r = x := fun {d v} r x e => by
      split at e
      · cases e
      · rename_i n; rw [Regs.set_ne _ _ n]; exact k r x e
    have cont : ∀ {R1 : Regs} {A1 : Reg → Option UInt64}, rawStep i (R, g) = some (R1, g) → rawFine is A1 = true → (∀ r v, A1 r = some v → R1 r = v) → ∃ R' g', rawRun (i :: is) (R, g) = some (R', g') ∧ Keeps [(heap, 32768)] g g' := fun e h' k' => by
      obtain ⟨R', g', r, K⟩ := raw_goes_ is h' k' F Ro
      exact ⟨R', g', by simp only [rawRun, e, Option.bind_some, r], K⟩
    cases i with
    | alu64Imm op d im =>
      simp only [rawFine, Bool.and_eq_true] at h
      obtain ⟨z, hz⟩ := alu_some (op := op) (by simp only [Bool.and_eq_true]; exact h.1) true (R d) (sext32To64 im)
      exact cont (R1 := R.set d z) (by simp only [rawStep, hz, Option.map_some]) h.2 forget
    | alu64Reg op d s =>
      simp only [rawFine, Bool.and_eq_true] at h
      obtain ⟨z, hz⟩ := alu_some (op := op) (by simp only [Bool.and_eq_true]; exact h.1) false (R d) (R s)
      exact cont (R1 := R.set d z) (by simp only [rawStep, hz, Option.map_some]) h.2 forget
    | lddw d v =>
      refine cont (R1 := R.set d v) rfl h fun r x e => ?_
      split at e
      · rename_i n; cases e; rw [n]; exact Regs.set_self _ _ _
      · rename_i n; rw [Regs.set_ne _ _ n]; exact k r x e
    | ldx w d r o =>
      simp only [rawFine, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i a ha
        have l := load_word F (w := w) (heap_there Ro (of_decide_eq_true h1))
        exact cont (R1 := R.set d _) (by simp only [rawStep, k r a ha, l, Option.map_some]; rfl) h2 forget
      · cases h1
    | stx w d r o =>
      simp only [rawFine, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i a ha
        have q := of_decide_eq_true h1
        obtain ⟨m, hm⟩ := store_some F (w := w) (R r) (heap_there Ro q) (by omega)
        have K := (store_keeps F hm).widen (W' := [(heap, 32768)]) fun x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, q.1, q.2⟩
        obtain ⟨R', g', e, K'⟩ := raw_goes_ is h2 k K.flat (Ro.keeps K)
        exact ⟨R', g', by simp only [rawRun, rawStep, k d a ha, hm, Option.map_some, Option.bind_some, e], K.trans K'⟩
      · cases h1
    | _ => cases h

def roundText : List Insn := match roundF with | .raw is => is | _ => []
theorem round_fine : rawFine roundText (fun _ => none) = true := by decide +kernel

/-- **The permutation goes through** wherever the heap is whole. -/
theorem permute_goes {S : Runtime} {d : Nat} {g : GuestMem} (hd : d < 62) (F : Flat g) (R : Roomy 32768 g) : ∃ g', Thru S d (.call fPermute) g g' := by
  have h0 : heap = 12884901888 := rfl
  have cr : roundAt = 12884903528 := rfl
  have one : ∀ (c : UInt64) {g : GuestMem}, Flat g → Roomy 32768 g → ∃ g', Thru S (d + 1) (put roundAt (.lit c) ++ .call fRound) g g' ∧ Flat g' ∧ Roomy 32768 g' := fun c {g} F R => by
    have at_ : (UInt64.ofNat roundAt).toNat = roundAt := lit_toNat (by omega)
    obtain ⟨m, hm⟩ := store_some F (w := .b8) (a := .ofNat roundAt) c (heap_there R (by rw [at_, size]; omega)) (by rw [at_]; omega)
    have K := store_keeps F hm
    obtain ⟨R', g', e, K'⟩ := raw_goes_ roundText (R := fun _ => 0) round_fine (fun _ _ h => by cases h) K.flat (R.keeps K)
    refine ⟨g', Thru.seq (m := m) (.now fun n => ?_) (Thru.called (b := roundF) (by omega) rfl (.now fun n => ?_)), K'.flat, (R.keeps K).keeps K'⟩
    · show Res.of (g.store .b8 (.ofNat roundAt + off (.ofNat 0)) c) = _
      rw [off_zero, UInt64.add_zero, hm]; rfl
    · show Res.of ((rawRun roundText (fun _ => 0, m)).map (·.2)) = _
      rw [e]; rfl
  have all : ∀ (l : List UInt64) {g : GuestMem}, Flat g → Roomy 32768 g → ∃ g', Thru S (d + 1) (.all (l.map fun c => put roundAt (.lit c) ++ .call fRound)) g g' := by
    intro l
    induction l with
    | nil => intro g F R; exact ⟨g, .now fun _ => rfl⟩
    | cons c l ih =>
      intro g F R
      obtain ⟨m, r, F1, R1⟩ := one c F R
      cases l with
      | nil => exact ⟨m, r⟩
      | cons c' l => obtain ⟨g', r'⟩ := ih F1 R1; exact ⟨g', r.seq r'⟩
  obtain ⟨g', r⟩ := all rounds12 F R
  exact ⟨g', Thru.called (b := permuteF fRound) (by omega) rfl r⟩

/-! ### What a call left -/

theorem Reach.roomy (R : Reach ε U C) (b0 : ε.base 0 = heap) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (rd : (memOf g).rd = (memOf ε.g0).rd) : Roomy 32768 g := fun p a b => by
  have := R 0 h0 (p - heap) .b1 (by rw [c0]; simp only [size]; omega) 0 (by decide)
  rw [rd]
  rwa [show ε.at_ 0 (p - heap) + .ofNat 0 = .ofNat p by unfold Env.at_; rw [b0, ofNat_add]; exact congrArg _ (by omega)] at this

/-- An invocation that makes an account, as the System program reads it. -/
theorem make_laid {s : Sym} (H : Holds ε U s g) {p t : Nat} {len : UInt64} {n : Nat} {v : V} (h0 : 0 ∈ U) (hp : p ∈ U) (ht : t ∈ U) (p1 : 1 ≤ p ∧ p ≤ 32) (t1 : 1 ≤ t ∧ t ≤ 32) (lowp : input ≤ ε.base p) (lowt : input ≤ ε.base t)
    (words : ∀ x ∈ createWords p t (.lit len) n, Sym.look x.1 0 (x.2.1 - heap) s.cells = some x.2.2 ∧ heap ≤ x.2.1 ∧ x.2.1 + size x.1 ≤ heap + 32768) (hv : Sym.look .b8 0 (ixData + 4 - heap) s.cells = some v)
    (lp : Sym.look .b8 p aLen s.cells = some (.old .b8 p aLen)) (lt : Sym.look .b8 t aLen s.cells = some (.old .b8 t aLen)) :
    ToSystem g ixAt metasAt ixData (.ofNat n) 52 ∧ Named g metasAt infosAt 0 (ε.base t) 1 ∧ Named g metasAt infosAt 1 (ε.base p) 1 ∧ Says g .b4 ixData 13 ∧ Says g .b8 (ixData + 4) (v.val ε) ∧ Says g .b8 (ixData + 12) len ∧
      ∀ j, j < 4 → Says g .b8 (ixData + (20 + 8 * j)) ((V.old .b8 rProg (8 * j)).val ε) := by
  have b0 : ε.base 0 = heap := H.lay.heap
  have r0 : room 0 = 32768 := rfl
  have rm : ∀ {a}, 1 ≤ a ∧ a ≤ 32 → room a = 10328 := fun h => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have sp := H.lay.small p hp; have st := H.lay.small t ht
  have say : ∀ {w : MemWidth} {a : Nat} {u : V}, (w, a, u) ∈ createWords p t (.lit len) n → Says g w a (u.val ε) := fun {w a u} hm => by
    obtain ⟨h1, h2, h3⟩ := words _ hm
    dsimp only at h1 h2 h3
    exact H.says (r := 0) (o := a - heap) h0 (by rw [r0]; omega) h1 (by rw [b0]; omega)
  have one1 : lowOf .b1 1 = 1 := by decide +kernel
  have th : lowOf .b4 13 = 13 := by decide +kernel
  have nam : ∀ i a, (i = 0 ∧ a = t) ∨ (i = 1 ∧ a = p) → Named g metasAt infosAt i (ε.base a) 1 := by
    intro i a hia
    have ia : input ≤ ε.base a ∧ ε.base a < 2 ^ 42 := by rcases hia with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have au : a ∈ U ∧ room a = 10328 ∧ Sym.look .b8 a aLen s.cells = some (.old .b8 a aLen) := by
      rcases hia with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨ht, rm t1, lt⟩
      · exact ⟨hp, rm p1, lp⟩
    have go : ∀ {x : MemWidth × Nat × V}, x ∈ ([(.b8, metasAt + 16 * i, .ptr a aKey), (.b1, metasAt + 16 * i + 8, .low .b1 (.lit 1)), (.b1, metasAt + 16 * i + 9, .low .b1 (.lit 1)),
        (.b8, infosAt + 56 * i, .ptr a aKey), (.b8, infosAt + 56 * i + 8, .ptr a aLamports), (.b8, infosAt + 56 * i + 16, .old .b8 a aLen), (.b8, infosAt + 56 * i + 24, .ptr a aData),
        (.b8, infosAt + 56 * i + 32, .ptr a aOwner)] : List (MemWidth × Nat × V)) → x ∈ createWords p t (.lit len) n := fun hx => by
      rcases hia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ hx
    have ptr : ∀ {q r o : Nat}, (.b8, q, V.ptr r o) ∈ createWords p t (.lit len) n → Says g .b8 q (.ofNat (ε.base r + o)) := fun h => say h
    have flag : ∀ {q : Nat}, (.b1, q, V.low .b1 (.lit 1)) ∈ createWords p t (.lit len) n → Says g .b1 q 1 := fun h => by
      have := say h; rwa [show (V.low .b1 (.lit 1)).val ε = lowOf .b1 1 from rfl, one1] at this
    exact ⟨ia, ptr (go (List.mem_of_getElem? (i := 0) rfl)), flag (go (List.mem_of_getElem? (i := 1) rfl)), flag (go (List.mem_of_getElem? (i := 2) rfl)),
      ⟨ptr (go (List.mem_of_getElem? (i := 3) rfl)), ptr (go (List.mem_of_getElem? (i := 4) rfl)), ptr (go (List.mem_of_getElem? (i := 6) rfl)), ptr (go (List.mem_of_getElem? (i := 7) rfl))⟩,
      ⟨_, say (go (List.mem_of_getElem? (i := 5) rfl)), H.says (r := a) (o := aLen) au.1 (by rw [au.2.1]; decide) au.2.2 rfl⟩⟩
  refine ⟨⟨⟨systemId, say (u := .lit _) (List.mem_of_getElem? (i := 0) rfl), fun j hj => say (u := .lit 0) ?_⟩, say (u := .lit _) (List.mem_of_getElem? (i := 1) rfl), say (u := .lit _) (List.mem_of_getElem? (i := 2) rfl),
    say (u := .lit _) (List.mem_of_getElem? (i := 3) rfl), say (u := .lit 52) (List.mem_of_getElem? (i := 4) rfl)⟩, nam 0 t (.inl ⟨rfl, rfl⟩), nam 1 p (.inr ⟨rfl, rfl⟩), ?_, ?_, ?_, fun j hj => ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
  · have := say (w := .b4) (a := ixData) (u := .low .b4 (.lit 13)) (List.mem_of_getElem? (i := 5) rfl); rwa [show (V.low .b4 (.lit 13)).val ε = lowOf .b4 13 from rfl, th] at this
  · exact H.says (r := 0) h0 (by decide) hv (by rw [b0]; rfl)
  · exact say (u := .lit len) (List.mem_of_getElem? (i := 6) rfl)
  · exact say (w := .b8) (a := ixData + (20 + 8 * j)) (u := .old .b8 rProg (8 * j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))

theorem Stood.states {a : Way} (st : Stood S ε U C a g) {s : Sym} (H : Holds ε U s g') (sc : s.scoped = true) (e : s.given = a.sym.given) : Stood S ε U C { a with sym := s } g' := by
  have t := st.tight; simp only [Trail.tight, Bool.and_eq_true] at t
  exact ⟨H, st.ground, st.reach, st.log, st.evs, by simp only [Trail.tight, Bool.and_eq_true]; rw [e]; exact ⟨⟨sc, t.1.2⟩, t.2⟩⟩

theorem make_ok (Y : SystemDoes S) {a : Way} (st : Stood S ε U C a g) {p t : Nat} {v x y : V} {len : UInt64} {two : Bool} (h : toMake U a.sym.cells = some (p, t, v, len, two)) (hx : Sym.look .b8 p aLamports a.sym.cells = some x)
    (hy : Sym.look .b8 t aLamports a.sym.cells = some y) {vs : List UInt64} (hvs : vals g [lit ixAt, lit infosAt, at_ createF.cMetas, lit signersAt, 1] = some vs) {m : GuestMem} (hs : S sysInvoke vs g = some (0, m)) :
    Stood S ε U C { a with sym := { a.sym.lose (makeOuts p t len.toNat two) with cells := makeCells p t len two x y v ++ (a.sym.lose (makeOuts p t len.toNat two)).cells } } m := by
  have H := st.holds
  have sc1 := st.scoped; simp only [Sym.scoped, Bool.and_eq_true] at sc1
  unfold toMake at h
  dsimp only at h
  split at h
  · rename_i p' t' n len' v' wp wt wn wl wv
    split at h
    · rename_i c
      cases h
      obtain ⟨ne, p1, p2, t1, t2, small, ⟨u0, ui, up, ut⟩, hn, lp, lt, words⟩ := c
      have b0 : ε.base 0 = heap := H.lay.heap
      have h0 : heap = 12884901888 := rfl
      have i0 : input = 17179869184 := rfl
      have ci : infosAt = 12884902504 := rfl
      have r0 : room 0 = 32768 := rfl
      have a2 : aOwner = 40 := rfl
      have a3 : aLamports = 72 := rfl
      have a4 : aLen = 80 := rfl
      have a5 : aData = 88 := rfl
      have gr : growth = 10240 := rfl
      have rm : ∀ {a}, 1 ≤ a → a ≤ 32 → room a = 10328 := fun h h' => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      have rp := rm p1 p2; have rt := rm t1 t2
      have sp := H.lay.small p up; have stt := H.lay.small t ut; have wdp := H.lay.wide p up; have wdt := H.lay.wide t ut
      have apt := H.lay.apart p up t ut ne p2
      have lowp := st.ground.low p up p1 p2; have lowt := st.ground.low t ut t1 t2
      have ne2 : ∀ {n : UInt64}, n = 2 ∨ n = 1 → UInt64.ofNat n.toNat = n := fun _ => UInt64.ofNat_toNat
      obtain ⟨ins, nt, np, s13, sn, ssp, sow⟩ := make_laid H (n := n.toNat) u0 up ut ⟨p1, p2⟩ ⟨t1, t2⟩ lowp lowt (fun x hx => by
        have := List.all_eq_true.mp words x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this) wv lp lt
      rw [UInt64.ofNat_toNat] at ins
      have hvs' : vs = [.ofNat ixAt, .ofNat infosAt, n, .ofNat signersAt, 1] := by
        simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hvs
        obtain ⟨_, a1, _, ⟨_, a2, _, ⟨_, a3, _, ⟨_, a4, _, ⟨_, a5, _, z, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hvs
        cases a1; cases a2; cases a4; cases a5; cases z
        rw [at_val] at a3
        have := H.says (r := 0) (o := createF.cMetas - heap) (a := createF.cMetas) (w := .b8) u0 (by decide) wn (by rw [b0]; rfl) _ a3
        rw [this]; rfl
      subst hvs'
      -- What is left, by whether it is paid.
      have here : ∀ {r o q : Nat}, ε.base r + o = q → ε.at_ r o = .ofNat q := fun e => congrArg UInt64.ofNat e
      have bx := look_before sc1.1 hx; have by_ := look_before sc1.1 hy; have bv := look_before sc1.1 wv
      have made : ∀ {two : Bool} {lam : List Cell}, Fresh m (ε.base t) len (fun j => (V.old .b8 rProg (8 * j)).val ε) → Holds ε U { a.sym.lose (makeOuts p t len.toNat two) with cells := lam ++ (a.sym.lose (makeOuts p t len.toNat two)).cells } m →
          Holds ε U { a.sym.lose (makeOuts p t len.toNat two) with cells := ownCells t len ++ (lam ++ (a.sym.lose (makeOuts p t len.toNat two)).cells) } m := fun fr K => by
        have own : ∀ j, j < 4 → ∀ z, m.load .b8 (ε.at_ t (aOwner + 8 * j)) = some z → z = (V.old .b8 rProg (8 * j)).val ε := fun j hj z hz => Option.some.inj (hz.symm.trans (fr.owner j hj))
        exact ((((K.know (own 3 (by decide))).know (own 2 (by decide))).know (own 1 (by decide))).know (own 0 (by decide))).know fun z hz => Option.some.inj (hz.symm.trans fr.len)
      have scl : (a.sym.lose (makeOuts p t len.toNat (n = 2))).scoped = true := lose_scoped st.scoped
      have five : ∀ {s : Sym}, s.scoped = true → ({ s with cells := ownCells t len ++ s.cells } : Sym).scoped = true := fun h =>
        word_scoped (word_scoped (word_scoped (word_scoped (word_scoped h rfl) rfl) rfl) rfl) rfl
      rcases hn with rfl | rfl
      · obtain ⟨⟨x0, y0, m1, m2, m3, m4, m5, m6⟩, fr, K⟩ := Y.create H.flat (by omega) ins nt np (by unfold Apart; omega) s13 sn ssp sow hs
        have eX := H.reads .b8 p aLamports x up (by simp only [size]; omega) hx x0 m1
        have eY := H.reads .b8 t aLamports y ut (by simp only [size]; omega) hy y0 m2
        have K' : Holds ε U (a.sym.lose (makeOuts p t len.toNat true)) m := H.lose (by simp [makeOuts, Span.fits, u0, up, ut, r0, rp, rt, p2, t2, a2, a3, ci, h0]; omega)
          (K.widen fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨(ε.base 0 + (infosAt - heap), 112), by simp [makeOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
            · exact ⟨(ε.base t + aOwner, 48 + len.toNat), by simp [makeOuts, Span.range, Span.cell, Cell.range], Nat.le_refl _, Nat.le_refl _⟩
            · exact ⟨(ε.base p + aLamports, 8), by simp [makeOuts, Span.range, Span.cell, Cell.range], Nat.le_refl _, Nat.le_refl _⟩)
        have k1 := (K'.know (r := t) (o := aLamports) (v := .bin .add y v) fun z hz => by
          have := Option.some.inj ((show wd m (ε.base t + aLamports) = some z from hz).symm.trans m6); rw [this, eY]; rfl).know (r := p) (o := aLamports) (v := .bin .sub x v) fun z hz => by
          have := Option.some.inj ((show wd m (ε.base p + aLamports) = some z from hz).symm.trans m5); rw [this, eX]; rfl
        refine st.states (made (two := true) (lam := [.word .b8 p aLamports (.bin .sub x v), .word .b8 t aLamports (.bin .add y v)]) fr k1) (five (word_scoped (word_scoped scl ?_) ?_)) rfl
        · show (V.before _ _ && V.before _ _) = true; exact Bool.and_eq_true_iff.2 ⟨by_, bv⟩
        · show (V.before _ _ && V.before _ _) = true; exact Bool.and_eq_true_iff.2 ⟨bx, bv⟩
      · obtain ⟨⟨y0, m1, m2⟩, fr, K⟩ := Y.createFree H.flat (by omega) ins nt s13 sn ssp sow hs
        have eY := H.reads .b8 t aLamports y ut (by simp only [size]; omega) hy y0 m1
        have K' : Holds ε U (a.sym.lose (makeOuts p t len.toNat false)) m := H.lose (by simp [makeOuts, Span.fits, u0, ut, r0, rt, t2, a2, ci, h0]; omega)
          (K.widen fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact ⟨(ε.base 0 + (infosAt - heap), 112), by simp [makeOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
            · exact ⟨(ε.base t + aOwner, 48 + len.toNat), by simp [makeOuts, Span.range, Span.cell, Cell.range], Nat.le_refl _, Nat.le_refl _⟩)
        have k1 := K'.know (r := t) (o := aLamports) (v := y) fun z hz => by
          have := Option.some.inj ((show wd m (ε.base t + aLamports) = some z from hz).symm.trans m2); rw [this, eY]
        exact st.states (made (two := false) (lam := [.word .b8 t aLamports y]) fr k1) (five (word_scoped scl by_)) rfl
    · cases h
  · cases h

theorem found_ok_ (T : Tidy' S) {a b : Way} {us : List V} (h : a.found U us = some b) (st : Stood S ε U C a g) {m : GuestMem} (hs : S sysFindPda (us.map (V.val ε)) g = some (0, m)) :
    ∃ ε', ε.Grows ε' a.sym.given ∧ a.sym.given ≤ b.sym.given ∧ Stood S ε' U C b m := by
  have H := st.holds
  have t := st.tight; simp only [Trail.tight, Bool.and_eq_true] at t
  have sc1 := st.scoped; simp only [Sym.scoped, Bool.and_eq_true] at sc1
  unfold Way.found at h
  split at h
  · rename_i p k i q b'
    split at h
    · rename_i c
      obtain ⟨rfl, rfl, rfl, u0, ub⟩ := c
      cases h
      have b0 : ε.base 0 = heap := H.lay.heap
      have h0 : heap = 12884901888 := rfl
      have cp : pdaAt = 12884902904 := rfl
      have cb : bumpAt = 12884902896 := rfl
      have r0 : room 0 = 32768 := rfl
      have K := T.tidy sysFindPda _ [(3, 32), (4, 1)] g 0 m H.flat rfl hs
      have K : Keeps [(pdaAt, 32), (bumpAt, 1)] g m := K
      obtain ⟨ε', G, H', n, gave⟩ := over_ok H st.scoped (outs := [⟨0, pdaAt - heap, some 32⟩, ⟨0, bumpAt - heap, some 1⟩]) (notes := findNotes ++ [(0, bumpAt - heap)]) (by simp [Span.fits, u0, r0, cp, cb, h0])
        (by simpa [Span.range, Span.cell, Cell.range, b0, cp, cb, h0] using K) (fun x hx => by
          simp only [findNotes, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
          rcases hx with ⟨j, hj, rfl⟩ | rfl
          · exact ⟨u0, by simp only [r0]; omega⟩
          · exact ⟨u0, by simp only [r0]; omega⟩)
      have le : a.sym.given ≤ (a.sym.over [⟨0, pdaAt - heap, some 32⟩, ⟨0, bumpAt - heap, some 1⟩] (findNotes ++ [(0, bumpAt - heap)])).given := by rw [n]; exact Nat.le_add_right _ _
      have scl : (a.sym.over [⟨0, pdaAt - heap, some 32⟩, ⟨0, bumpAt - heap, some 1⟩] (findNotes ++ [(0, bumpAt - heap)])).scoped = true := (gives_scoped _ (lose_scoped st.scoped)).1
      obtain ⟨l', v'⟩ := noted_grow G t.1.2 t.2 st.log st.evs
      obtain ⟨m1, m2⟩ := noted_mono le t.1.2 t.2
      have call_ : ∀ {ns : List (Nat × Nat)}, (∀ j x, ns[j]? = some x → (findNotes ++ [(0, bumpAt - heap)])[j]? = some x) →
          Call.holds S ε' U ⟨sysFindPda, [.lit (.ofNat slices), k, i, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)], a.sym.cells, a.sym.given, ns⟩ := fun {ns} sub => by
        refine ⟨g, m, G.holds (s := ⟨a.sym.cells, [], a.sym.given⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ sc1.1 rfl, ?_, fun j r o hj => ?_⟩
        · rw [← hs]; congr 1; exact List.map_congr_left fun v hv => G.val (List.all_eq_true.mp ub v hv)
        · rw [show Call.given _ + j = a.sym.given + j from rfl, gave j r o (sub j _ hj)]
          show _ = (m.load .b8 (.ofNat (ε'.base r + o))).getD 0; rw [G.base]; rfl
      refine ⟨ε', G, le, H', st.ground.grows G, st.reach.grows G, fun c hc => ?_, v', ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact call_ fun _ _ h => h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact call_ fun j x h => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
        · exact l' c hc
      · simp only [Trail.tight, List.all_cons, Bool.and_eq_true]
        refine ⟨⟨scl, ?_, ?_, m1⟩, m2⟩ <;> simp only [Call.scoped, Bool.and_eq_true, decide_eq_true_eq] <;> refine ⟨⟨ub, sc1.1⟩, ?_⟩ <;> rw [n] <;> simp [findNotes]
    · cases h
  · cases h

/-- **What is so after a call**, wherever it was made. -/
theorem after_ok (T : Tidy' S) (Y : SystemDoes S) {a b : Way} {name : UInt32} {args : List E} {us : List V} (h : a.after U name args us = some b) (st : Stood S ε U C a g) (hv : vals g args = some (us.map (V.val ε))) {m : GuestMem}
    (hs : S name (us.map (V.val ε)) g = some (0, m)) (r : Runs S statements [.sys name args] g m) : ∃ ε', ε.Grows ε' a.sym.given ∧ a.sym.given ≤ b.sym.given ∧ Stood S ε' U C b m := by
  unfold Way.after at h
  split at h
  · rename_i et
    rw [et] at r
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, t, v⟩, hm, x, hx, y, hy, rfl⟩ := h
    obtain ⟨-, -, -, k⟩ := move_ok Y st.holds st.ground.low hm r
    exact ⟨ε, .refl _ _, Nat.le_refl _, st.states (k x y hx hy) (moved_scoped st.scoped hm hx hy) rfl⟩
  split at h
  · rename_i et
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, t, v, len, two⟩, hm, x, hx, y, hy, rfl⟩ := h
    unfold invocation at et
    injection et with e1 e2
    subst e1; subst e2
    exact ⟨ε, .refl _ _, Nat.le_refl _, make_ok Y st hm hx hy hv hs⟩
  split at h
  · rename_i et; subst et; exact found_ok_ T h st hs
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨b', hb, h⟩ := h
    split at h
    · rename_i rest
      cases h
      have tt : Trail.tight ⟨⟨a.sym, a.log, [.sys name args]⟩, a.evs⟩ = true := st.tight
      obtain ⟨tb, le⟩ := next_tight hb tt
      obtain ⟨ε', m', G, H', l', v', r'⟩ := next_ok T Y hb st.holds st.ground.long st.ground.low st.log st.evs r
      rw [rest] at r'
      cases r'
      exact ⟨ε', G, le, H', st.ground.grows G, st.reach.grows G, l', v', tb⟩
    · cases h

/-- **Where what a way needs is so, the statement goes through**, and the memory is as the state at the end of the way says. -/
theorem walk_goes (T : Tidy' S) (Y : SystemDoes S) : ∀ (n d : Nat) (s : Stm) {a b : Way} {l : List Need} {ε : Env} {g : GuestMem}, walk U C n d s a = some (b, l) → Stood S ε U C a g →
    (∀ ε', ε.Grows ε' a.sym.given → ∀ x ∈ l, x.met S ε' U) → ∃ ε' g', ε.Grows ε' a.sym.given ∧ a.sym.given ≤ b.sym.given ∧ Thru S d s g g' ∧ Stood S ε' U C b g'
  | 0, _, _, _, _, _, _, _, h, _, _ => by cases h
  | n + 1, d, s, a, b, l, ε, g, h, st, met => by
    have IH := fun d s {a b l ε g} => @walk_goes T Y n d s a b l ε g
    have H := st.holds
    have R := st.reach
    -- One part after another.
    have two : ∀ {d1 d2 : Nat} {x y : Stm} {m : Way × List Need} {b : Way × List Need}, walk U C n d1 x a = some m → walk U C n d2 y m.1 = some b → (∀ ε', ε.Grows ε' a.sym.given → ∀ x ∈ m.2 ++ b.2, x.met S ε' U) →
        ∃ ε1 g1 ε2 g2, Thru S d1 x g g1 ∧ Stood S ε1 U C m.1 g1 ∧ Thru S d2 y g1 g2 ∧ ε.Grows ε2 a.sym.given ∧ a.sym.given ≤ b.1.sym.given ∧ Stood S ε2 U C b.1 g2 := by
      intro d1 d2 x y m b h1 h2 met
      obtain ⟨ε1, g1, G1, le1, r1, st1⟩ := IH d1 x h1 st fun ε' G x hx => met ε' G x (List.mem_append_left _ hx)
      obtain ⟨ε2, g2, G2, le2, r2, st2⟩ := IH d2 y h2 st1 fun ε' G x hx => met ε' (G1.trans G le1) x (List.mem_append_right _ hx)
      exact ⟨ε1, g1, ε2, g2, r1, st1, r2, G1.trans G2 le1, Nat.le_trans le1 le2, st2⟩
    unfold walk at h
    split at h
    · cases h; exact ⟨ε, g, .refl _ _, Nat.le_refl _, .now fun _ => rfl, st⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · -- A store.
      rename_i w e o v
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, ⟨r, q⟩, hl, h⟩ := h
      split at h
      · rename_i c
        obtain ⟨h1, h2, h3⟩ := loc_val (ε := ε) H.lay hl
        have rd : Readable g (ε.at_ r q) (size w) := by unfold Readable; rw [H.frame.rd]; exact R r h1 q w c.2
        have big : 2 ^ 32 ≤ (ε.at_ r q).toNat := by
          rw [at_nat H.lay h1 h2]
          by_cases r0 : r = 0
          · subst r0; rw [H.lay.heap, show heap = 12884901888 from rfl]; omega
          · have := st.ground.low r h1 (by omega) c.1; have : input = 17179869184 := rfl; omega
        have t := st.tight; simp only [Trail.tight, Bool.and_eq_true] at t
        have goes : ∀ {x : UInt64} {m : GuestMem}, v.val g = some x → g.store w (ε.at_ r q) x = some m → Thru S d (.st w e o v) g m := fun hx hm => .now fun k => by
          show Res.of ((e.val g).bind fun a => (v.val g).bind fun v => g.store w (a + off (.ofNat o)) v) = _
          rw [E.can_val H R hp, hx, Option.bind_some, Option.bind_some, h3, hm]; rfl
        split at h
        · rename_i u hu
          cases h
          obtain ⟨m, hm⟩ := store_some H.flat (u.val ε) rd big
          refine ⟨ε, m, .refl _ _, Nat.le_refl _, goes (E.can_val H R hu) hm, H.store h1 c.1 h2 hm, st.ground, R, st.log, st.evs, ?_⟩
          simp only [Trail.tight, Bool.and_eq_true]
          exact ⟨⟨word_scoped t.1.1 (sym_before t.1.1 (E.can_sym hu)), t.1.2⟩, t.2⟩
        · split at h
          · rename_i tv
            cases h
            obtain ⟨x, hx⟩ := E.there_val H R tv
            obtain ⟨m, hm⟩ := store_some H.flat x rd big
            have H1 := stored H (x := ⟨r, q, some (size w)⟩) (by simp only [Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]; exact ⟨⟨h1, c.1⟩, h2⟩) (by rw [at_nat H.lay h1 h2]; exact Nat.le_refl _)
              (by rw [at_nat H.lay h1 h2]; exact Nat.le_refl _) hm
            by_cases ew : w = .b8
            · subst ew
              rw [ite_eq_left rfl]
              obtain ⟨ε', G, H2, le⟩ := gives_named H1 (lose_scoped t.1.1) [(r, q)] fun y hy => by cases List.mem_singleton.1 hy; exact ⟨h1, h2⟩
              obtain ⟨l', v'⟩ := noted_grow G t.1.2 t.2 st.log st.evs
              obtain ⟨m1, m2⟩ := noted_mono le t.1.2 t.2
              exact ⟨ε', m, G, le, goes hx hm, H2, st.ground.grows G, R.grows G, l', v', by simp only [Trail.tight, Bool.and_eq_true]; exact ⟨⟨give_scoped (lose_scoped t.1.1), m1⟩, m2⟩⟩
            · rw [ite_eq_right ew]
              exact ⟨ε, m, .refl _ _, Nat.le_refl _, goes hx hm, H1, st.ground, R, st.log, st.evs, by simp only [Trail.tight, Bool.and_eq_true]; exact ⟨⟨lose_scoped t.1.1, t.1.2⟩, t.2⟩⟩
          · cases h
      · cases h
    · -- A sequence.
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨m, h1, b', h2, e⟩ := h
      cases e
      obtain ⟨_, _, ε2, g2, r1, -, r2, G, le, st2⟩ := two h1 h2 met
      exact ⟨ε2, g2, G, le, r1.seq r2, st2⟩
    · -- A loop.
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, h1, c, hc, h⟩ := h
      split at h
      · rename_i ec
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨b', h2, e⟩ := h
        cases e
        obtain ⟨_, _, ε2, g2, r1, st1, r2, G, le, st2⟩ := two h1 h2 met
        exact ⟨ε2, g2, G, le, r1.round ((Test.told_val st1.holds st1.reach hc).trans (congrArg some ec)) r2, st2⟩
      · rename_i ec
        cases h
        obtain ⟨ε1, g1, G, le, r1, st1⟩ := IH d _ h1 st met
        exact ⟨ε1, g1, G, le, r1.last ((Test.told_val st1.holds st1.reach hc).trans (congrArg some (Bool.eq_false_iff.2 ec))), st1⟩
    · -- A function.
      rename_i f
      split at h
      · -- The permutation.
        rename_i hf; subst hf
        split at h
        · rename_i c
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨b', hb, h⟩ := h
          split at h
          · rename_i rest
            cases h
            have h0 : 0 ∈ U := by
              unfold next at hb; dsimp only at hb
              rw [ite_eq_left rfl] at hb
              split at hb
              · assumption
              · cases hb
            obtain ⟨m, go⟩ := permute_goes (S := S) c.1 H.flat (R.roomy H.lay.heap h0 c.2 H.frame.rd)
            have tt : Trail.tight ⟨⟨a.sym, a.log, [.call fPermute]⟩, a.evs⟩ = true := st.tight
            obtain ⟨tb, le⟩ := next_tight hb tt
            obtain ⟨ε', m', G, H', l', v', r'⟩ := next_ok T Y hb H st.ground.long st.ground.low st.log st.evs go.runs
            rw [rest] at r'
            cases r'
            exact ⟨ε', m, G, le, go, H', st.ground.grows G, R.grows G, l', v', tb⟩
          · cases h
        · cases h
      split at h
      · rename_i hd
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨b', hb, h⟩ := h
        obtain ⟨ε1, g1, G, le, r1, st1⟩ := IH (d + 1) b' h st met
        exact ⟨ε1, g1, G, le, r1.called hd hb, st1⟩
      · cases h
    · rename_i t b'
      split at h
      · -- A check.
        rename_i ts hts
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨r, hr, h⟩ := h
        obtain ⟨k1, k2, k3⟩ := asked_goes H R st.scoped hr
        have ch : (Stm.unless t b').chain = some (t :: ts) := by simp only [Stm.chain, hts, Option.map_some]
        split at h
        · cases h
          exact ⟨ε, g, .refl _ _, Nat.le_refl _, chain_goes ch k1 (k2 fun _ h => by cases h), st⟩
        · rename_i l'
          have e : a.want l' = (b, l) := Option.some.inj h
          obtain ⟨q, st', e'⟩ := want_ok st (k3 _ rfl) fun x hx => met ε (.refl _ _) x (by rw [e] at hx; exact hx)
          rw [e] at st' e'
          exact ⟨ε, g, .refl _ _, Nat.le_of_eq e'.symm, chain_goes ch k1 (k2 fun l h => by cases h; exact q), st'⟩
      split at h
      · rename_i q; cases h
        exact ⟨ε, g, .refl _ _, Nat.le_refl _, .held (Test.told_val H R q), st⟩
      · rename_i q
        obtain ⟨ε1, g1, G, le, r1, st1⟩ := IH d _ h st met
        exact ⟨ε1, g1, G, le, .other (Test.told_val H R q) r1, st1⟩
      · -- A side that is picked.
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, h⟩ := h
        split at h
        · cases h
        · rename_i c ps hps
          have sta : Stood S ε U C { a with picks := ps } g := ⟨H, st.ground, R, st.log, st.evs, st.tight⟩
          have sc : ∀ f ∈ [(⟨t.op, x, y, c⟩ : Fact)], f.a.before a.sym.given = true ∧ f.b.before a.sym.given = true := fun f hf => by
            cases List.mem_singleton.1 hf; exact ⟨sym_before st.scoped (E.can_sym hx), sym_before st.scoped (E.can_sym hy)⟩
          have tv := Test.can_val H R hx hy
          generalize ew : ({ a with picks := ps } : Way).want [⟨t.op, x, y, c⟩] = w at h
          split at h
          · rename_i ec
            have e : w = (b, l) := Option.some.inj h
            subst e
            obtain ⟨⟨f, hf, q⟩, st', e'⟩ := want_ok sta sc fun x hx => met ε (.refl _ _) x (by rw [ew] at hx; exact hx)
            rw [ew] at st' e'
            cases List.mem_singleton.1 hf
            exact ⟨ε, g, .refl _ _, Nat.le_of_eq e'.symm, .held (tv.trans (congrArg some (q.trans ec))), st'⟩
          · rename_i ec
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨b1, h1, e⟩ := h
            cases e
            obtain ⟨⟨f, hf, q⟩, st', e'⟩ := want_ok sta sc fun x hx => met ε (.refl _ _) x (List.mem_append_left _ (by rw [ew] at hx; exact hx))
            rw [ew] at st' e'
            have e' : w.1.sym.given = a.sym.given := e'
            cases List.mem_singleton.1 hf
            obtain ⟨ε1, g1, G, le, r1, st1⟩ := IH d _ h1 st' fun ε' G x hx => met ε' (e' ▸ G) x (List.mem_append_right _ hx)
            rw [e'] at G le
            exact ⟨ε1, g1, G, le, .other (tv.trans (congrArg some (q.trans (Bool.eq_false_iff.2 ec)))) r1, st1⟩
    · -- A call of the runtime.
      rename_i name args
      split at h
      · rename_i all
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨us, hu, b', hb, e⟩ := h
        cases e
        have hv := args_val H R all hu
        obtain ⟨m, hm⟩ := met ε (.refl _ _) _ (List.mem_singleton_self _) st.log st.evs g H
        have go : Thru S d (.sys name args) g m := .sys hv hm
        obtain ⟨ε', G, le, st'⟩ := after_ok T Y hb st hv hm go.runs
        exact ⟨ε', m, G, le, go, st'⟩
      · cases h
end

/-! ## Where a handler begins -/

/-- How much of each region can be read: the heap, an account's header and as much data as it may grow by, the `l` bytes of the instruction's data, and the program's address. -/
def capOf (l r : Nat) : Nat := if r = rData then l else if r = rProg then 32 else room r

section
variable {S : Runtime} {g0 g : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {K : List Nat}

/-- The bytes before a word that can be read can be. -/
theorem below_readable (F : Flat g) {q p n : Nat} {y : UInt64} (h : wd g q = some y) (hq : q + 8 < 2 ^ 41) (e : p + n ≤ q + 8) (r : input ≤ p ∨ (heap ≤ p ∧ q + 8 ≤ input)) : Readable g (.ofNat p) n := fun k hk => by
  obtain ⟨x, hx⟩ := load_below F h hq (w := .b1) (p := p + k) (by simp only [size]; omega) (by omega)
  have := (load_some F hx).1 0 (by decide)
  rwa [show UInt64.ofNat (p + k) + .ofNat 0 = .ofNat p + .ofNat k by rw [ofNat_add, ofNat_add]; rfl] at this

theorem begins_reach (B : Began g0 g c A L D l) (W : Whole g D l) (lt : ∀ i ∈ K, i < c) : Reach ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regionsOf K who) (capOf l) := fun r hr p w hp => by
  have few := B.walked.few
  obtain ⟨y, hy⟩ := W.input
  obtain ⟨z, hz⟩ := W.heap
  have := B.walked.high; have := B.walked.low
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  show Readable g (.ofNat (baseOf A D l r + p)) _
  rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
  · have hp : p + size w ≤ 32768 := hp
    show Readable g (.ofNat (heap + p)) _
    exact below_readable B.flat hz (by omega) (by omega) (.inr (by omega))
  · have hp : p + size w ≤ l := hp
    show Readable g (.ofNat (D + p)) _
    exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))
  · have hp : p + size w ≤ 32 := hp
    show Readable g (.ofNat (D + l + p)) _
    exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))
  · have ci := lt i hi
    have := B.small ci
    have hp : p + size w ≤ room (i + 1) := by
      unfold capOf rData rProg at hp; rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at hp
    have rm : room (i + 1) = aData + growth := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [base_acct (by omega)]
    exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))

theorem begins_stands (B : Began g0 g c A L D l) (W : Whole g D l) (lt : ∀ i ∈ K, i < c) (q : SameOf K A who) (picks : List Bool) :
    Stood S ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ (regionsOf K who) (capOf l) ⟨begins K who, [], [], picks⟩ g := by
  have few := B.walked.few
  refine ⟨begins_holds B.flat B.walked lt q, ⟨fun r hr h1 h2 => ?_, fun r hr h1 h2 => ?_⟩, begins_reach B W lt, fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
  · rcases mem_regionsOf.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · have ci := lt i hi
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
    · have ci := lt i hi; show input ≤ baseOf A D l (i + 1); rw [base_acct (by omega)]; have := B.walked.walk.low i (by omega); omega
  · simp only [Trail.tight, Sym.scoped, begins, List.all_cons, List.all_nil, List.all_map, Bool.and_true, Bool.and_eq_true]
    exact ⟨rfl, rfl, List.all_eq_true.mpr fun _ _ => rfl⟩

/-- **A handler goes through** from where it begins, where what a way through it needs is so. -/
theorem begins_goes (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (lt : ∀ i ∈ K, i < c) (q : SameOf K A who) {n d : Nat} {h : Stm} {picks : List Bool} {b : Way} {ns : List Need}
    (e : walk (regionsOf K who) (capOf l) n d h ⟨begins K who, [], [], picks⟩ = some (b, ns))
    (met : ∀ ε, ε.base = baseOf A D l → ε.ext = extOf L → ε.g0 = g → Reach ε (regionsOf K who) (capOf l) → ∀ x ∈ ns, x.met S ε (regionsOf K who)) :
    ∃ ε g', ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Thru S d h g g' ∧ Stood S ε (regionsOf K who) (capOf l) b g' := by
  have st := begins_stands (S := S) B W lt q picks
  obtain ⟨ε', g', G, -, r, st'⟩ := walk_goes T Y n d h e st fun ε' G x hx => met ε' G.base G.ext G.g0 (st.reach.grows G) x hx
  exact ⟨ε', g', G.base, G.ext, G.g0, r, st'⟩
end

/-! ## What the runtime does for a program that asks it well -/

/-- The first `l` slices are these, and their bytes can be read. -/
structure Sliced (g : GuestMem) (l : List (UInt64 × UInt64)) : Prop where
  words : ∀ (i : Nat) (y : UInt64 × UInt64), l[i]? = some y → g.load .b8 (.ofNat slices + .ofNat (16 * i)) = some y.1 ∧ g.load .b8 (.ofNat slices + .ofNat (16 * i + 8)) = some y.2
  bytes : ∀ y ∈ l, Readable g y.1 y.2.toNat

/-- **The runtime answers.** Of a function of the runtime called with pointers to memory that the program may use, that it comes back with zero. Each of these is what Agave 4.3 does (`syscalls/src/lib.rs`), as long as
there are units left; that there may be none is said where the machine is (`Answers`). The memory is `Flat`: all of the heap and of the input can be written. -/
structure Serves (S : Runtime) : Prop where
  /-- `sol_try_find_program_address`: it goes through the bumps from 255 down and hashes the seeds, the bump and the program's address, all of them read from memory, so that what it finds depends on their bytes alone. That it
  finds any is not asked for all seeds, for of some nobody knows it: `Derived` says that for these seeds and this program there is one, and which. It takes no more than 16 seeds of 32 bytes; others have no address. -/
  finds : ∀ {g : GuestMem} {p : UInt64} {I x : Dg} {l : List (UInt64 × UInt64)}, Flat g → (∃ y, wd g (heap + 32760) = some y) → Readable g p 32 → dgOf g p = I → Sliced g l →
    Derived S I (l.map fun y => bytesAt g y.1 y.2.toNat) x → ∃ g', S sysFindPda [.ofNat slices, .ofNat l.length, p, .ofNat pdaAt, .ofNat bumpAt] g = some (0, g') ∧ dgOf g' (.ofNat pdaAt) = x
  /-- `sol_keccak256`: of up to 20,000 slices. -/
  hash : ∀ {g : GuestMem} {out : UInt64} {l : List (UInt64 × UInt64)}, Flat g → l.length ≤ 16 → Sliced g l → Readable g out 32 → 2 ^ 32 ≤ out.toNat →
    ∃ g', S sysKeccak [.ofNat slices, .ofNat l.length, out] g = some (0, g')
  /-- `sol_get_clock_sysvar` copies the 40 bytes of the bank's clock, which each bank has. -/
  clock : ∀ {g : GuestMem}, Flat g → (∃ y, wd g (heap + 32760) = some y) → ∃ g', S sysClock [.ofNat clockAt] g = some (0, g')
  /-- `sol_memcpy_`, of two places that have nothing in common, to one that is not the program's text. -/
  copy : ∀ {g : GuestMem} {a b n : UInt64}, Flat g → n = 0 ∨ 2 ^ 32 ≤ a.toNat → Readable g a n.toNat → Readable g b n.toNat → a.toNat + n.toNat ≤ b.toNat ∨ b.toNat + n.toNat ≤ a.toNat → ∃ g', S sysMemcpy [a, b, n] g = some (0, g')
  /-- `sol_memset_`. -/
  fill : ∀ {g : GuestMem} {a x n : UInt64}, Flat g → Readable g a n.toNat → 2 ^ 32 ≤ a.toNat → ∃ g', S sysMemset [a, x, n] g = some (0, g')

/-! ## Calls and facts of a kind -/

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {g : GuestMem}

theorem Reach.bytes (R : Reach ε U C) {r o n : Nat} (hr : r ∈ U) (h : o + n ≤ C r) : Readable ε.g0 (ε.at_ r o) n := fun k hk => by
  have := R r hr (o + k) .b1 (by simp only [size]; omega) 0 (by decide)
  rwa [show ε.at_ r (o + k) + .ofNat 0 = ε.at_ r o + .ofNat k by unfold Env.at_; rw [ofNat_add, ofNat_add]; congr 1; omega] at this

/-- A word that the list answers, where it can be read. -/
theorem Holds.word (H : Holds ε U s g) (R : Reach ε U C) {w : MemWidth} {r o : Nat} {v : V} (hr : r ∈ U) (ho : o + size w ≤ room r) (hc : o + size w ≤ C r) (hl : Sym.look w r o s.cells = some v) :
    g.load w (ε.at_ r o) = some (v.val ε) := by
  have rd : Readable g (ε.at_ r o) (size w) := by unfold Readable; rw [H.frame.rd]; exact R r hr o w hc
  have l := load_word H.flat rd
  rw [l]; exact congrArg some (H.reads w r o v hr ho hl _ l)

/-- One of the heap, by its address. -/
theorem Holds.hword (H : Holds ε U s g) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {p : Nat} {v : V} (a : heap ≤ p) (b : p + 8 ≤ heap + 32768) (hl : Sym.look .b8 0 (p - heap) s.cells = some v) : wd g p = some (v.val ε) := by
  have := H.word R (w := .b8) h0 (by show _ ≤ 32768; simp only [size]; omega) (by rw [c0]; simp only [size]; omega) hl
  rwa [show ε.at_ 0 (p - heap) = .ofNat p by unfold Env.at_; rw [H.lay.heap]; exact congrArg _ (by omega)] at this

theorem Reach.whole (R : Reach ε U C) (b0 : ε.base 0 = heap) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (F : Flat g) (rd : (memOf g).rd = (memOf ε.g0).rd) : ∃ y, wd g (heap + 32760) = some y := by
  have := R 0 h0 32760 .b8 (by rw [c0]; simp only [size]; omega)
  refine ⟨_, load_word F (w := .b8) ?_⟩
  unfold Readable; rw [rd]
  have e : ε.at_ 0 32760 = .ofNat (heap + 32760) := by unfold Env.at_; rw [b0]
  rw [← e]; exact this

/-- **An address that there is is found**, whatever the runtime was asked before. -/
theorem finds_ok (Sv : Serves S) {c : Call} {fs : List (List Fact)} (H : Holds ε U ⟨c.cells, fs, c.given⟩ g) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r1 r2 o n : Nat}
    (is : findsAt c name r1 r2 o n = true) (u1 : r1 ∈ U) (u2 : r2 ∈ U) (up : rProg ∈ U) (k1 : aKey + 32 ≤ C r1) (k2 : o + n ≤ C r2) (kp : 32 ≤ C rProg)
    (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (a2 : input ≤ ε.base r2 ∧ ε.base r2 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) (ho : o < 32768 ∧ n < 32768) {x : Dg}
    (h : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] x) :
    ∃ m, S c.name (c.args.map (V.val ε)) g = some (0, m) ∧ dgOf m (.ofNat pdaAt) = x := by
  simp only [findsAt, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i5⟩, i6⟩, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := is
  have Kg := H.only_heap i3
  have cs : slices = 12884902192 := rfl
  have ch : heap = 12884901888 := rfl
  have cn : nameAt 0 = 12884903640 := rfl
  have w : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 1760 → Sym.look .b8 0 (p - heap) c.cells = some v → wd g p = some (v.val ε) := fun a b l => H.hword R h0 c0 a (Nat.le_trans b (Nat.add_le_add_left (by decide) _)) l
  have same : ∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → ∀ (o n : Nat), o < 32768 → n < 32769 → bytesAt g (ε.at_ r o) n = bytesAt ε.g0 (ε.at_ r o) n := fun a o n ho hn => by
    rename_i r
    have e : (ε.at_ r o).toNat = ε.base r + o := lit_toNat (by omega)
    exact Kg.bytes (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
  have rd : ∀ {r o n : Nat}, r ∈ U → o + n ≤ C r → Readable g (ε.at_ r o) n := fun hr h => by unfold Readable; rw [H.frame.rd]; exact R.bytes hr h
  have hn : ε.at_ 0 (nameAt 0 - heap) = .ofNat (nameAt 0) := by unfold Env.at_; rw [H.lay.heap]; rfl
  have dp : dgOf g (ε.at_ rProg 0) = dgOf ε.g0 (ε.at_ rProg 0) := by
    have := same ap 0 32 (by decide) (by decide); rw [bytes_dg, bytes_dg] at this; exact dgB_inj this
  have := Sv.finds (g := g) (p := ε.at_ rProg 0) (x := x) (l := [(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), (ε.at_ r2 o, .ofNat n)]) H.flat (R.whole H.lay.heap h0 c0 H.flat H.frame.rd) (rd up (by omega)) dp ⟨fun i y hy => ?_, fun y hy => ?_⟩ ?_
  · rw [i1, i2]; exact this
  · rw [ofNat_add, ofNat_add]
    match i, hy with
    | 0, hy => cases hy; exact ⟨w (by omega) (by omega) s1, w (by omega) (by omega) s2⟩
    | 1, hy => cases hy; exact ⟨w (by omega) (by omega) s3, w (by omega) (by omega) s4⟩
    | 2, hy => cases hy; exact ⟨w (by omega) (by omega) s5, w (by omega) (by omega) s6⟩
    | i + 3, hy => simp at hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · show Readable g (.ofNat (nameAt 0)) 8
      rw [← hn]; exact rd h0 (by rw [c0]; decide)
    · exact rd u1 k1
    · show Readable g _ (UInt64.ofNat n).toNat
      rw [lit_toNat (by omega)]; exact rd u2 k2
  · have e : ([(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), (ε.at_ r2 o, .ofNat n)] : List (UInt64 × UInt64)).map (fun y => bytesAt g y.1 y.2.toNat) = [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load H.flat (w (p := nameAt 0) (by omega) (by omega) i6)]; rfl
      · rw [show (32 : UInt64).toNat = 32 from rfl, same a1 aKey 32 (by decide) (by decide), bytes_dg]
      · rw [lit_toNat (by omega)]; exact same a2 o n ho.1 (by omega)
    rw [e]; exact h

/-- The words that such a call was noted to give are the address. -/
theorem finds_gave (Sv : Serves S) (T : Tidy' S) {c : Call} (h : c.holds S ε U) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r1 r2 o n : Nat}
    (is : findsAt c name r1 r2 o n = true) (u1 : r1 ∈ U) (u2 : r2 ∈ U) (up : rProg ∈ U) (k1 : aKey + 32 ≤ C r1) (k2 : o + n ≤ C r2) (kp : 32 ≤ C rProg)
    (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (a2 : input ≤ ε.base r2 ∧ ε.base r2 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) (ho : o < 32768 ∧ n < 32768) {x : Dg}
    (d : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] x) : dg4 (fun j => ε.gave (c.given + j)) = x := by
  obtain ⟨g, m, H, e, k⟩ := h
  obtain ⟨m', e', hx⟩ := finds_ok Sv H R h0 c0 is u1 u2 up k1 k2 kp a1 a2 ap ho d
  rw [e] at e'; cases e'
  rw [← hx]
  simp only [findsAt, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i5⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := is
  rw [i1, i2] at e
  have Km := T.tidy sysFindPda _ [(3, 32), (4, 1)] g 0 m H.flat rfl e
  have cp : pdaAt = 12884902904 := rfl
  have ch : heap = 12884901888 := rfl
  have at_ : ∀ j, ε.at_ 0 (pdaAt - heap + 8 * j) = .ofNat (pdaAt + 8 * j) := fun j => by
    show UInt64.ofNat (ε.base 0 + _) = _; rw [H.lay.heap]; exact congrArg _ (by omega)
  refine (dgOf_load Km.flat (x := fun j => ε.gave (c.given + j)) fun j hj => ?_).symm
  have rd : Readable m (ε.at_ 0 (pdaAt - heap + 8 * j)) (size .b8) := by unfold Readable; rw [Km.rd, H.frame.rd]; exact R 0 h0 _ .b8 (by rw [c0]; simp only [size]; omega)
  have := k j 0 (pdaAt - heap + 8 * j) (by rw [i5, List.getElem?_map, List.getElem?_range hj]; rfl)
  rw [this, ofNat_add, ← at_, load_word Km.flat rd]; rfl

/-! What a way needs, by its kind. -/

/-- The four words at `o` of region `r` are those at `p` of region `q`. -/
def eqs (r o q p : Nat) : List (List Fact) := (List.range 4).map fun j => [⟨.eq, .old .b8 r (o + 8 * j), .old .b8 q (p + 8 * j), true⟩]
/-- They are not all. -/
def nes (r o q p : Nat) : List (List Fact) := [(List.range 4).map fun j => ⟨.ne, .old .b8 r (o + 8 * j), .old .b8 q (p + 8 * j), true⟩]

/-- A fact of what the memory was. -/
def Need.plain (fs : List (List Fact)) : Need → Bool
  | .fact l _ _ => l ∈ fs
  | _ => false
/-- An address is to be found, of a name of eight bytes, a key of region `r1`, and `n` bytes at `o` of region `r2`. -/
def Need.isFind (name : String) (r1 r2 o n : Nat) : Need → Bool
  | .call nm us s _ _ => findsAt ⟨nm, us, s.cells, s.given, (List.range 4).map fun j => (0, pdaAt - heap + 8 * j)⟩ name r1 r2 o n
  | _ => false
/-- And is the key of the account in place `r`. -/
def Need.isKey (r : Nat) (name : String) (r1 r2 o n : Nat) : Need → Bool
  | .fact l log _ => (List.range 4).any fun j => log.any fun c => findsAt c name r1 r2 o n && l = [⟨.eq, .old .b8 r (aKey + 8 * j), .new (c.given + j), true⟩]
  | _ => false
/-- The data of an account go to zero. -/
def Need.isWipe (r : Nat) : Need → Bool
  | .call nm us _ _ _ => nm = sysMemset && us = [.ptr r aData, .lit 0, .old .b8 r aLen]
  | _ => false
/-- The slot is asked. -/
def Need.isClock : Need → Bool
  | .call nm us _ _ _ => nm = sysClock && us = [.lit (.ofNat clockAt)]
  | _ => false

theorem plain_met {fs : List (List Fact)} (h : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {x : Need} (e : x.plain fs = true) : x.met S ε U := by
  cases x with
  | fact l => exact fun _ _ => h l (of_decide_eq_true e)
  | call => cases e

theorem clock_met (Sv : Serves S) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {x : Need} (e : x.isClock = true) : x.met S ε U := by
  cases x with
  | fact => cases e
  | call nm us s =>
    simp only [Need.isClock, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact fun _ _ g H => Sv.clock H.flat (R.whole H.lay.heap h0 c0 H.flat H.frame.rd)

/-- Of a region that can be read as far as the data in it go. -/
theorem wipe_met (Sv : Serves S) {r : Nat} (low : input ≤ ε.base r ∧ ε.base r < 2 ^ 41) (rd : Readable ε.g0 (ε.at_ r aData) ((V.old .b8 r aLen).val ε).toNat) {x : Need} (e : x.isWipe r = true) : x.met S ε U := by
  cases x with
  | fact => cases e
  | call nm us s =>
    simp only [Need.isWipe, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine fun _ _ g H => Sv.fill H.flat (by unfold Readable; rw [H.frame.rd]; exact rd) ?_
    show 2 ^ 32 ≤ (ε.at_ r aData).toNat
    have i0 : input = 17179869184 := rfl
    have ad : aData = 88 := rfl
    rw [show (ε.at_ r aData).toNat = ε.base r + aData from lit_toNat (by omega)]; omega

theorem find_met (Sv : Serves S) (T : Tidy' S) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r r1 r2 o n : Nat} (u1 : r1 ∈ U) (u2 : r2 ∈ U) (up : rProg ∈ U)
    (k1 : aKey + 32 ≤ C r1) (k2 : o + n ≤ C r2) (kp : 32 ≤ C rProg) (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (a2 : input ≤ ε.base r2 ∧ ε.base r2 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41)
    (ho : o < 32768 ∧ n < 32768) {k : Nat → UInt64} (hk : ∀ j, j < 4 → (V.old .b8 r (aKey + 8 * j)).val ε = k j)
    (d : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), bytesAt ε.g0 (ε.at_ r2 o) n] (dg4 k)) {x : Need}
    (e : (x.isFind name r1 r2 o n || x.isKey r name r1 r2 o n) = true) : x.met S ε U := by
  cases x with
  | call nm us s =>
    simp only [Need.isFind, Need.isKey, Bool.or_false] at e
    intro _ _ g H
    obtain ⟨m, h, -⟩ := finds_ok Sv (c := ⟨nm, us, s.cells, s.given, (List.range 4).map fun j => (0, pdaAt - heap + 8 * j)⟩) (fs := s.facts) H R h0 c0 e u1 u2 up k1 k2 kp a1 a2 ap ho d
    exact ⟨m, h⟩
  | fact l log =>
    simp only [Need.isFind, Need.isKey, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨j, hj, c, hc, is, rfl⟩ := e
    intro lg _
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := finds_gave Sv T (lg c hc) R h0 c0 is u1 u2 up k1 k2 kp a1 a2 ap ho d
    simp only [dg4, Dg.mk.injEq] at this
    obtain ⟨e0, e1, e2, e3⟩ := this
    show ((V.old .b8 r (aKey + 8 * j)).val ε == ε.gave (c.given + j)) = true
    rw [hk j hj, beq_iff_eq]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.toBitVec_inj.1 <;> symm <;> assumption

theorem one_holds {f : Fact} (h : f.holds ε) : ∀ l ∈ [[f]], ∃ f ∈ l, f.holds ε := fun l hl => by cases List.mem_singleton.1 hl; exact ⟨f, List.mem_singleton_self _, h⟩
theorem eqs_hold {r o q p : Nat} (h : ∀ j, j < 4 → (V.old .b8 r (o + 8 * j)).val ε = (V.old .b8 q (p + 8 * j)).val ε) : ∀ l ∈ eqs r o q p, ∃ f ∈ l, f.holds ε := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  exact ⟨_, List.mem_singleton_self _, by show (_ == _) = true; rw [beq_iff_eq]; exact h j (List.mem_range.1 hj)⟩
theorem nes_hold {r o q p : Nat} (h : ∃ j, j < 4 ∧ (V.old .b8 r (o + 8 * j)).val ε ≠ (V.old .b8 q (p + 8 * j)).val ε) : ∀ l ∈ nes r o q p, ∃ f ∈ l, f.holds ε := fun l hl => by
  cases List.mem_singleton.1 hl
  obtain ⟨j, hj, ne⟩ := h
  exact ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, by show (_ != _) = true; rw [bne_iff_ne]; exact ne⟩
end

/-! ## One statement after another -/

/-- They go through one after another. -/
def Thrus (S : Runtime) (d : Nat) : List Stm → GuestMem → GuestMem → Prop
  | [], g, g' => g' = g
  | s :: k, g, g' => ∃ m, Thru S d s g m ∧ Thrus S d k m g'

def walks (U : List Nat) (C : Nat → Nat) (n d : Nat) : List Stm → Way → Option (Way × List Need)
  | [], a => some (a, [])
  | s :: k, a => (walk U C n d s a).bind fun m => (walks U C n d k m.1).map fun b => (b.1, m.2 ++ b.2)

/-- The state with nothing known of the bytes `outs`. -/
def Way.loose (a : Way) (outs : List Span) (ps : List Bool) : Way := ⟨a.sym.lose outs, a.log, a.evs, ps⟩
/-- But for the words `ws` of the heap. -/
def Way.knows (a : Way) (outs : List Span) (ws : List (Nat × V)) (ps : List Bool) : Way :=
  ⟨{ a.sym.lose outs with cells := (ws.map fun x => .word .b8 0 x.1 x.2) ++ (a.sym.lose outs).cells }, a.log, a.evs, ps⟩

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {d : Nat} {g m g' : GuestMem}

theorem Thrus.append : ∀ {a b : List Stm} {g : GuestMem}, Thrus S d a g m → Thrus S d b m g' → Thrus S d (a ++ b) g g'
  | [], _, _, h, k => by cases h; exact k
  | _ :: _, _, _, ⟨u, h1, h2⟩, k => ⟨u, h1, h2.append k⟩

theorem Thru.of_list : ∀ {s : Stm} {g : GuestMem}, Thrus S d s.list g g' → Thru S d s g g'
  | .seq _ _, _, ⟨_, h1, h2⟩ => h1.seq (Thru.of_list h2)
  | .skip, _, ⟨_, h, e⟩ | .st .., _, ⟨_, h, e⟩ | .sys .., _, ⟨_, h, e⟩ | .refuse _, _, ⟨_, h, e⟩ | .unless .., _, ⟨_, h, e⟩ | .loop .., _, ⟨_, h, e⟩ | .call _, _, ⟨_, h, e⟩ | .raw _, _, ⟨_, h, e⟩ | .ask .., _, ⟨_, h, e⟩ | .ite .., _, ⟨_, h, e⟩ => by cases e; exact h

theorem walks_goes (T : Tidy' S) (Y : SystemDoes S) {n : Nat} : ∀ (ss : List Stm) {a b : Way} {l : List Need} {ε : Env} {g : GuestMem}, walks U C n d ss a = some (b, l) → Stood S ε U C a g →
    (∀ ε', ε.Grows ε' a.sym.given → ∀ x ∈ l, x.met S ε' U) → ∃ ε' g', ε.Grows ε' a.sym.given ∧ a.sym.given ≤ b.sym.given ∧ Thrus S d ss g g' ∧ Stood S ε' U C b g'
  | [], _, _, _, ε, g, h, st, _ => by cases h; exact ⟨ε, g, .refl _ _, Nat.le_refl _, rfl, st⟩
  | s :: k, a, b, l, ε, g, h, st, met => by
    simp only [walks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨m, h1, b', h2, e⟩ := h
    cases e
    obtain ⟨ε1, g1, G1, le1, r1, st1⟩ := walk_goes T Y n d s h1 st fun ε' G x hx => met ε' G x (List.mem_append_left _ hx)
    obtain ⟨ε2, g2, G2, le2, r2, st2⟩ := walks_goes T Y k h2 st1 fun ε' G x hx => met ε' (G1.trans G le1) x (List.mem_append_right _ hx)
    exact ⟨ε2, g2, G1.trans G2 le1, Nat.le_trans le1 le2, ⟨g1, r1, r2⟩, st2⟩

theorem Stood.pick {a : Way} (st : Stood S ε U C a g) (ps : List Bool) : Stood S ε U C { a with picks := ps } g := ⟨st.holds, st.ground, st.reach, st.log, st.evs, st.tight⟩

/-- After something that wrote no more than `outs`. -/
theorem Stood.wrote {a : Way} (st : Stood S ε U C a g) {outs : List Span} (H : Holds ε U (a.sym.lose outs) g') (ps : List Bool) : Stood S ε U C (a.loose outs ps) g' := by
  have t := st.tight; simp only [Trail.tight, Bool.and_eq_true] at t
  exact ⟨H, st.ground, st.reach, st.log, st.evs, by simp only [Trail.tight, Bool.and_eq_true]; exact ⟨⟨lose_scoped t.1.1, t.1.2⟩, t.2⟩⟩

theorem Holds.learn {s : Sym} (H : Holds ε U s g) : ∀ {ws : List (Nat × V)}, (∀ x ∈ ws, ∀ y, g.load .b8 (ε.at_ 0 x.1) = some y → y = x.2.val ε) → Holds ε U { s with cells := (ws.map fun x => .word .b8 0 x.1 x.2) ++ s.cells } g
  | [], _ => H
  | x :: ws, h => (Holds.learn H (ws := ws) fun y hy => h y (List.mem_cons_of_mem _ hy)).know (h x List.mem_cons_self)

/-- **A piece that writes no more than `outs`**, from a state `s0` that has what `a` has but for some of those bytes, to one that says nothing of them but the words `ws`. -/
theorem knows_goes (T : Tidy' S) (Y : SystemDoes S) {n : Nat} {ss : List Stm} {a s0 b : Way} {outs : List Span} {ps : List Bool} {ws : List (Nat × V)} {ns : List Need} (fit : outs.all (·.fits U) = true)
    (same : s0.log = a.log ∧ s0.evs = a.evs ∧ s0.sym.facts = a.sym.facts ∧ s0.sym.given = a.sym.given) (ta : Trail.tight ⟨⟨a.sym, a.log, []⟩, a.evs⟩ = true) (e : walks U C n d ss { s0 with picks := ps } = some (b, ns))
    (w : within outs a.sym.cells b.sym.cells = true) (h0 : ws = [] ∨ 0 ∈ U) (kn : (ws.all fun x => decide (x.1 + 8 ≤ 32768) && x.2.before a.sym.given && decide (Sym.look .b8 0 x.1 b.sym.cells = some x.2)) = true)
    (st : Stood S ε U C s0 g) (met : ∀ ε', ε.Grows ε' a.sym.given → ∀ x ∈ ns, x.met S ε' U) :
    ∃ ε' g', ε.Grows ε' a.sym.given ∧ Thrus S d ss g g' ∧ Stood S ε' U C (a.knows outs ws []) g' := by
  obtain ⟨s1, s2, s3, s4⟩ := same
  obtain ⟨ε', g', G, -, r, st'⟩ := walks_goes T Y ss e (st.pick ps) fun ε' G => met ε' (by rw [← s4]; exact G)
  have G : ε.Grows ε' a.sym.given := by rw [← s4]; exact G
  have t := ta; simp only [Trail.tight, Bool.and_eq_true] at t
  obtain ⟨l, v⟩ := noted_grow (n := a.sym.given) G t.1.2 t.2 (by rw [← s1]; exact st.log) (by rw [← s2]; exact st.evs)
  have H := absorbs (s := a.sym) st'.holds fit w (Holds.facts_scoped (s := a.sym) t.1.1 G (by rw [← s3]; exact st.holds.facts))
  have all : ∀ x ∈ ws, x.1 + 8 ≤ 32768 ∧ x.2.before a.sym.given = true ∧ Sym.look .b8 0 x.1 b.sym.cells = some x.2 := fun x hx => by
    have := List.all_eq_true.mp kn x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨ε', g', G, r, H.learn fun x hx y hy => ?_, st.ground.grows G, st.reach.grows G, l, v, ?_⟩
  · have m0 : 0 ∈ U := h0.resolve_left fun h => by rw [h] at hx; cases hx
    exact st'.holds.reads .b8 0 x.1 x.2 m0 (all x hx).1 (all x hx).2.2 y hy
  · have sl : (a.sym.lose outs).scoped = true := lose_scoped t.1.1
    simp only [Trail.tight, Bool.and_eq_true]
    refine ⟨⟨?_, t.1.2⟩, t.2⟩
    have : ∀ (ws : List (Nat × V)), (∀ x ∈ ws, x.2.before a.sym.given = true) → ({ a.sym.lose outs with cells := (ws.map fun x => .word .b8 0 x.1 x.2) ++ (a.sym.lose outs).cells } : Sym).scoped = true := by
      intro ws
      induction ws with
      | nil => intro _; exact sl
      | cons x ws ih => intro h; exact word_scoped (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)
    exact this ws fun x hx => (all x hx).2.1

/-- The same, where nothing is known of them at either end. -/
theorem loose_goes (T : Tidy' S) (Y : SystemDoes S) {n : Nat} {ss : List Stm} {a b : Way} {outs : List Span} {ps : List Bool} {ns : List Need} (fit : outs.all (·.fits U) = true) (e : walks U C n d ss (a.loose outs ps) = some (b, ns))
    (w : within outs a.sym.cells b.sym.cells = true) (st : Stood S ε U C (a.loose outs []) g) (met : ∀ ε', ε.Grows ε' a.sym.given → ∀ x ∈ ns, x.met S ε' U) :
    ∃ ε' g', ε.Grows ε' a.sym.given ∧ Thrus S d ss g g' ∧ Stood S ε' U C (a.loose outs []) g' := by
  have t := st.tight; simp only [Trail.tight, Sym.scoped, Way.loose, Sym.lose, List.all_append, Bool.and_eq_true] at t
  exact knows_goes T Y (a := a) (s0 := a.loose outs []) (ps := ps) (ws := []) fit ⟨rfl, rfl, rfl, rfl⟩ (by simp only [Trail.tight, Sym.scoped, Bool.and_eq_true]; exact ⟨⟨⟨t.1.1.1.2, t.1.1.2⟩, t.1.2⟩, t.2⟩) e w (.inl rfl) rfl st met

/-- One after another is all of them. -/
theorem Thru.of_all : ∀ {ss : List Stm} {g : GuestMem}, Thrus S d ss g g' → Thru S d (.all ss) g g'
  | [], _, h => by cases h; exact .now fun _ => rfl
  | [_], _, ⟨_, h, e⟩ => by cases e; exact h
  | _ :: _ :: _, _, ⟨_, h1, h2⟩ => h1.seq (Thru.of_all h2)

/-! A hash of some slices. -/

/-- The `k` bytes from this place on can be read. -/
def V.spans (U : List Nat) (C : Nat → Nat) (k : Nat) : V → Bool
  | .ptr r o => U.contains r && decide (o + k ≤ C r)
  | .lit v => decide (heap ≤ v.toNat ∧ v.toNat + k ≤ heap + 32768)
  | _ => false

def sliceAt (s : Sym) (i : Nat) : Option (V × V) := (Sym.look .b8 0 (slices + 16 * i - heap) s.cells).bind fun p => (Sym.look .b8 0 (slices + 16 * i + 8 - heap) s.cells).map (p, ·)

def Need.isHash (U : List Nat) (C : Nat → Nat) : Need → Bool
  | .call nm us s _ _ => match us with
    | [.lit p, .lit n, .lit q] => nm = sysKeccak && p = .ofNat slices && decide (n.toNat ≤ 8 ∧ heap ≤ q.toNat ∧ q.toNat + 32 ≤ heap + 32768) &&
      (List.range n.toNat).all fun i => match sliceAt s i with | some (v, .lit k) => v.spans U C k.toNat | _ => false
    | _ => false
  | _ => false

theorem V.spans_ok {v : V} {k : Nat} (h : v.spans U C k = true) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (b0 : ε.base 0 = heap) : Readable ε.g0 (v.val ε) k := by
  cases v with
  | ptr r o => simp only [V.spans, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h; exact R.bytes h.1 h.2
  | lit v =>
    simp only [V.spans, decide_eq_true_eq] at h
    have := R.bytes (r := 0) (o := v.toNat - heap) (n := k) h0 (by rw [c0]; omega)
    rwa [show ε.at_ 0 (v.toNat - heap) = v by unfold Env.at_; rw [b0, show heap + (v.toNat - heap) = v.toNat by omega, UInt64.ofNat_toNat]] at this
  | _ => cases h

theorem hash_met (Sv : Serves S) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {x : Need} (e : x.isHash U C = true) : x.met S ε U := by
  cases x with
  | fact => cases e
  | call nm us s =>
    simp only [Need.isHash] at e
    split at e
    · rename_i p n q
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at e
      obtain ⟨⟨⟨rfl, rfl⟩, n8, q1, q2⟩, all⟩ := e
      intro _ _ g H
      have cs : slices = 12884902192 := rfl
      have ch : heap = 12884901888 := rfl
      have rd : ∀ {a : UInt64} {k : Nat}, Readable ε.g0 a k → Readable g a k := fun h => by unfold Readable; rw [H.frame.rd]; exact h
      have each : ∀ i, i < n.toNat → ∃ v k, sliceAt s i = some (v, .lit k) ∧ v.spans U C k.toNat = true := fun i hi => by
        have := all i hi
        split at this
        · rename_i v k h; exact ⟨v, k, h, this⟩
        · cases this
      have := Sv.hash (g := g) (out := q) (l := (List.range n.toNat).map fun i => (((sliceAt s i).getD default).1.val ε, ((sliceAt s i).getD default).2.val ε)) H.flat (by simp; omega) ⟨fun i y hy => ?_, fun y hy => ?_⟩
        (rd (V.spans_ok (v := .lit q) (by simp only [V.spans, decide_eq_true_eq]; exact ⟨q1, q2⟩) R h0 c0 H.lay.heap)) (by omega)
      · rw [List.length_map, List.length_range, UInt64.ofNat_toNat] at this; exact this
      · have hi : i < n.toNat := by have := (List.getElem?_eq_some_iff.1 hy).1; simpa using this
        obtain ⟨v, k, h, -⟩ := each i hi
        rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, h] at hy
        cases hy
        simp only [sliceAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨v', h1, k', h2, rfl, rfl⟩ := h
        rw [ofNat_add, ofNat_add]
        exact ⟨H.hword R h0 c0 (by omega) (by omega) h1, H.hword R h0 c0 (by omega) (by omega) h2⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        obtain ⟨v, k, h, sp⟩ := each i (List.mem_range.1 hi)
        rw [h]; exact rd (V.spans_ok sp R h0 c0 H.lay.heap)
    · cases e
end

/-! ## An address whose number is a word of the heap -/

/-- The third of three seeds: the first `n` bytes of the word `v`, which is at `q` in the heap; or the address of the account in place `r`. -/
inductive Third where
  | word (q n : Nat) (v : V)
  | key (r : Nat)
  deriving DecidableEq, Repr

/-- The slice of it, and its bytes. -/
def Third.slice (ε : Env) : Third → UInt64 × UInt64
  | .word q n _ => (.ofNat q, .ofNat n)
  | .key r => (ε.at_ r aKey, 32)
def Third.bytes (ε : Env) : Third → List UInt8
  | .word _ n v => leB n (v.val ε)
  | .key r => dgB (dgOf ε.g0 (ε.at_ r aKey))
/-- The slice is in the memory. -/
def Third.told (cells : List Cell) : Third → Bool
  | .word q n v => decide (heap ≤ q ∧ q + 8 ≤ heap + 32768 ∧ n ≤ 8) && Sym.look .b8 0 (q - heap) cells = some v &&
    Sym.look .b8 0 (slices + 32 - heap) cells = some (.lit (.ofNat q)) && Sym.look .b8 0 (slices + 40 - heap) cells = some (.lit (.ofNat n))
  | .key r => Sym.look .b8 0 (slices + 32 - heap) cells = some (.ptr r aKey) && Sym.look .b8 0 (slices + 40 - heap) cells = some (.lit 32)
/-- An account's address can be read. -/
def Third.fine (ε : Env) (U : List Nat) (C : Nat → Nat) : Third → Prop
  | .word .. => True
  | .key r => r ∈ U ∧ aKey + 32 ≤ C r ∧ input ≤ ε.base r ∧ ε.base r < 2 ^ 41

/-- The address of a name, a key of region `r1` and such a seed was asked for. -/
def findsWord (c : Call) (name : String) (r1 : Nat) (w : Third) : Bool :=
  c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap &&
  c.notes = findNotes ++ [(0, bumpAt - heap)] && seedsWord c.cells name r1 w
where
  /-- The three seeds. -/
  seedsWord (cells : List Cell) (name : String) (r1 : Nat) (w : Third) : Bool :=
    Sym.look .b8 0 (nameAt 0 - heap) cells = some (.lit (word name)) &&
    Sym.look .b8 0 (slices - heap) cells = some (.lit (.ofNat (nameAt 0))) && Sym.look .b8 0 (slices + 8 - heap) cells = some (.lit 8) &&
    Sym.look .b8 0 (slices + 16 - heap) cells = some (.ptr r1 aKey) && Sym.look .b8 0 (slices + 24 - heap) cells = some (.lit 32) && w.told cells

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {g : GuestMem}

theorem bytes_take (g : GuestMem) (a : UInt64) {n m : Nat} (h : n ≤ m) : bytesAt g a n = (bytesAt g a m).take n := by
  simp only [bytesAt, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- The three slices, as the memory has them, and their bytes. -/
theorem seeds_ok (H : Holds ε U s g) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r1 : Nat} {w : Third} (is : findsWord.seedsWord s.cells name r1 w = true) (u1 : r1 ∈ U) (k1 : aKey + 32 ≤ C r1) (fw : w.fine ε U C)
    (Kg : Keeps [(heap, 32768)] ε.g0 g) (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) : Sliced g [(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), w.slice ε] ∧
      [(.ofNat (nameAt 0), 8), (ε.at_ r1 aKey, 32), w.slice ε].map (fun y : UInt64 × UInt64 => bytesAt g y.1 y.2.toNat) = [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] := by
  simp only [findsWord.seedsWord, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨i6, s1⟩, s2⟩, s3⟩, s4⟩, tw⟩ := is
  have cs : slices = 12884902192 := rfl
  have ch : heap = 12884901888 := rfl
  have cn : nameAt 0 = 12884903640 := rfl
  have ck : aKey = 8 := rfl
  have wo : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 1760 → Sym.look .b8 0 (p - heap) s.cells = some v → wd g p = some (v.val ε) := fun a b l => H.hword R h0 c0 a (Nat.le_trans b (Nat.add_le_add_left (by decide) _)) l
  have hr : ∀ {p n : Nat}, heap ≤ p → p + n ≤ heap + 32768 → Readable g (.ofNat p) n := fun a b => heap_there (R.roomy H.lay.heap h0 c0 H.frame.rd) (by rw [lit_toNat (by omega)]; exact ⟨a, b⟩)
  have key : ∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → dgOf g (ε.at_ r aKey) = dgOf ε.g0 (ε.at_ r aKey) := fun {r} a => by
    have e : (ε.at_ r aKey).toNat = ε.base r + aKey := lit_toNat (by omega)
    exact Kg.dg (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
  obtain ⟨t1, t2, t3⟩ : (wd g (slices + 32) = some (w.slice ε).1 ∧ wd g (slices + 40) = some (w.slice ε).2) ∧ Readable g (w.slice ε).1 (w.slice ε).2.toNat ∧ bytesAt g (w.slice ε).1 (w.slice ε).2.toNat = w.bytes ε := by
    cases w with
    | word q n v =>
      simp only [Third.told, Bool.and_eq_true, decide_eq_true_eq] at tw
      obtain ⟨⟨⟨⟨q1, q2, q3⟩, iv⟩, s5⟩, s6⟩ := tw
      have wq := H.hword R h0 c0 q1 q2 iv
      refine ⟨⟨wo (by omega) (by omega) s5, wo (by omega) (by omega) s6⟩, ?_, ?_⟩
      · show Readable g _ (UInt64.ofNat n).toNat
        rw [lit_toNat (by omega)]; exact hr q1 (by omega)
      · show bytesAt g _ (UInt64.ofNat n).toNat = _
        rw [lit_toNat (by omega)]
        show bytesAt g (.ofNat q) n = leB n (v.val ε)
        rw [bytes_take g _ q3, bytes_word, wAt_load H.flat wq]
        simp only [leB, ← List.map_take, List.take_range, Nat.min_eq_left q3]
    | key r =>
      simp only [Third.told, Bool.and_eq_true, decide_eq_true_eq] at tw
      obtain ⟨u, k, a⟩ := fw
      refine ⟨⟨wo (by omega) (by omega) tw.1, wo (by omega) (by omega) tw.2⟩, ?_, ?_⟩
      · show Readable g (ε.at_ r aKey) 32
        unfold Readable; rw [H.frame.rd]; exact R.bytes u k
      · show bytesAt g (ε.at_ r aKey) 32 = dgB _
        rw [bytes_dg, key a]
  refine ⟨⟨fun i y hy => ?_, fun y hy => ?_⟩, ?_⟩
  · rw [ofNat_add, ofNat_add]
    match i, hy with
    | 0, hy => cases hy; exact ⟨wo (by omega) (by omega) s1, wo (by omega) (by omega) s2⟩
    | 1, hy => cases hy; exact ⟨wo (by omega) (by omega) s3, wo (by omega) (by omega) s4⟩
    | 2, hy => cases hy; exact t1
    | i + 3, hy => simp at hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hr (n := 8) (by omega) (by omega)
    · unfold Readable; rw [H.frame.rd]; exact R.bytes u1 k1
    · exact t2
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, t3⟩
    · rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load H.flat (wo (p := nameAt 0) (by omega) (by omega) i6)]; rfl
    · rw [show (32 : UInt64).toNat = 32 from rfl, bytes_dg, key a1]

/-- **An address that there is is found**, and the call was noted with its bump. -/
theorem finds_word (Sv : Serves S) {c : Call} {fs : List (List Fact)} (H : Holds ε U ⟨c.cells, fs, c.given⟩ g) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r1 : Nat} {w : Third}
    (is : findsWord c name r1 w = true) (fw : w.fine ε U C) (u1 : r1 ∈ U) (up : rProg ∈ U) (k1 : aKey + 32 ≤ C r1) (kp : 32 ≤ C rProg) (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) {x : Dg}
    (h : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] x) :
    ∃ (l : List (UInt64 × UInt64)) (m : GuestMem), l.length = 3 ∧ dgOf g (ε.at_ rProg 0) = dgOf ε.g0 (ε.at_ rProg 0) ∧ Sliced g l ∧ l.map (fun y => bytesAt g y.1 y.2.toNat) = [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] ∧
      S sysFindPda [.ofNat slices, .ofNat l.length, ε.at_ rProg 0, .ofNat pdaAt, .ofNat bumpAt] g = some (0, m) ∧ S c.name (c.args.map (V.val ε)) g = some (0, m) ∧ dgOf m (.ofNat pdaAt) = x := by
  simp only [findsWord, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨i1, i2⟩, i3⟩, -⟩, sw⟩ := is
  have Kg := H.only_heap i3
  have dsame : ∀ {r : Nat}, input ≤ ε.base r ∧ ε.base r < 2 ^ 41 → ∀ (o : Nat), o < 32768 → dgOf g (ε.at_ r o) = dgOf ε.g0 (ε.at_ r o) := fun {r} a o ho => by
    have e : (ε.at_ r o).toNat = ε.base r + o := lit_toNat (by omega)
    exact Kg.dg (by rw [e]; exact off_heap (by omega)) (by rw [e]; omega)
  obtain ⟨sl, bs⟩ := seeds_ok (s := ⟨c.cells, fs, c.given⟩) H R h0 c0 sw u1 k1 fw Kg a1
  have dp := dsame ap 0 (by decide)
  obtain ⟨m, hm, hx⟩ := Sv.finds (p := ε.at_ rProg 0) (x := x) H.flat (R.whole H.lay.heap h0 c0 H.flat H.frame.rd) (by unfold Readable; rw [H.frame.rd]; exact R.bytes up (by omega)) dp sl (by rw [bs]; exact h)
  exact ⟨_, m, rfl, dp, sl, bs, hm, by rw [i1, i2]; exact hm, hx⟩

/-- The names that such a call was noted to give are the address, and the bump that was found with it. -/
theorem word_gave (Sv : Serves S) (T : Tidy' S) {c : Call} (h : c.holds S ε U) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r1 : Nat} {w : Third}
    (is : findsWord c name r1 w = true) (fw : w.fine ε U C) (u1 : r1 ∈ U) (up : rProg ∈ U) (k1 : aKey + 32 ≤ C r1) (kp : 32 ≤ C rProg) (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) {x : Dg}
    (d : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] x) : dg4 (fun j => ε.gave (c.given + j)) = x ∧
      ∃ (u u' : GuestMem) (l : List (UInt64 × UInt64)), l.length = 3 ∧ dgOf u (ε.at_ rProg 0) = dgOf ε.g0 (ε.at_ rProg 0) ∧ Sliced u l ∧ l.map (fun y => bytesAt u y.1 y.2.toNat) = [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] ∧
        S sysFindPda [.ofNat slices, .ofNat l.length, ε.at_ rProg 0, .ofNat pdaAt, .ofNat bumpAt] u = some (0, u') ∧ dgOf u' (.ofNat pdaAt) = x ∧ wAt u' (.ofNat bumpAt) = ε.gave (c.given + 4) := by
  obtain ⟨u, m, H, e, k⟩ := h
  obtain ⟨l, m', l3, dp, sl, bs, e1, e2, hx⟩ := finds_word Sv H R h0 c0 is fw u1 up k1 kp a1 ap d
  rw [e] at e2; cases e2
  simp only [findsWord, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, i5⟩, -⟩ := is
  have Km := T.tidy sysFindPda _ [(3, 32), (4, 1)] u 0 m H.flat rfl e1
  have cp : pdaAt = 12884902904 := rfl
  have cb : bumpAt = 12884902896 := rfl
  have ch : heap = 12884901888 := rfl
  have word : ∀ {j o p : Nat}, (findNotes ++ [(0, bumpAt - heap)])[j]? = some (0, o) → heap + o = p → p + 8 ≤ heap + 32768 → m.load .b8 (.ofNat p) = some (ε.gave (c.given + j)) := fun {j o p} hj ep hp => by
    have at_ : ε.at_ 0 o = .ofNat p := by unfold Env.at_; rw [H.lay.heap, ep]
    have rd : Readable m (ε.at_ 0 o) (size .b8) := by unfold Readable; rw [Km.rd, H.frame.rd]; exact R 0 h0 _ .b8 (by rw [c0]; simp only [size]; omega)
    have := k j 0 o (by rw [i5]; exact hj)
    rw [this, ← at_, load_word Km.flat rd]; rfl
  refine ⟨?_, u, m, l, l3, dp, sl, bs, e1, hx, wAt_load Km.flat (word (j := 4) rfl (by omega) (by omega))⟩
  rw [← hx]
  refine (dgOf_load Km.flat (x := fun j => ε.gave (c.given + j)) fun j hj => ?_).symm
  rw [ofNat_add]
  refine word (o := pdaAt - heap + 8 * j) ?_ (by omega) (by omega)
  rw [List.getElem?_append_left (by simp [findNotes]; exact hj)]
  unfold findNotes; rw [List.getElem?_map, List.getElem?_range hj]; rfl
end

/-! ## What the System program does when it is asked well -/

/-- The System program is among the accounts: its address is 32 zeros. -/
def SystemThere (g : GuestMem) : Prop := ∃ s, input ≤ s ∧ s < 2 ^ 42 ∧ ∀ j, j < 4 → wd g (s + (aKey + 8 * j)) = some 0

/-- The header at `a` is of an account that nobody has written: the System program's, without data, given as writable. -/
structure Plain (g : GuestMem) (a : Nat) : Prop where
  owner : ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some 0
  empty : wd g (a + aLen) = some 0
  writable : g.load .b1 (.ofNat (a + aWritable)) = some 1

/-- An account that has the seeds of a program's address, as `createF` gives them to the runtime to sign with: those of a call that found the address, and the bump that this call found. -/
structure SignedBy (S : Runtime) (I : Dg) (g : GuestMem) (t : Nat) : Prop where
  is : ∃ (u u' : GuestMem) (q : UInt64) (l l' : List (UInt64 × UInt64)), dgOf u q = I ∧ Sliced u l ∧ S sysFindPda [.ofNat slices, .ofNat l.length, q, .ofNat pdaAt, .ofNat bumpAt] u = some (0, u') ∧
    dgOf u' (.ofNat pdaAt) = dgOf g (.ofNat (t + aKey)) ∧ wd g signersAt = some (.ofNat slices) ∧ wd g (signersAt + 8) = some (.ofNat l'.length) ∧ Sliced g l' ∧
    l'.map (fun y => bytesAt g y.1 y.2.toNat) = l.map (fun y => bytesAt u y.1 y.2.toNat) ++ [bytesAt u' (.ofNat bumpAt) 1]

/-- **The System program does what it is asked**, by the program with the address `I`. This is Agave 4.3 as `SystemDoes` has it, for the other direction: `system_processor.rs` refuses a transfer from an account that does not sign, that has data
or not the lamports; an account that is made has to sign, to be the System program's and empty, and to be no longer than 10 MiB; `cpi.rs` that an account may grow by 10,240 bytes, which the input has room for behind each, that the program invoked is among
the accounts, and that who signs and is written in the invocation was given so, or is an address of the program whose seeds are shown (`SignedBy`). It also wants the caller to be no deeper than
the fourth of a chain of calls, which no memory says: this is of a program that a transaction calls itself. `CreateAccountAllowPrefund` is behind a feature of its name: `create` and
`createFree` are so where that is active. -/
structure Pays (S : Runtime) (I : Dg) : Prop where
  transfer : ∀ {g : GuestMem} {a b : Nat} {n x y : UInt64}, Flat g → (∃ y, wd g (heap + 32760) = some y) → SystemThere g → wd g ixAt = some (.ofNat systemId) → ToSystem g ixAt metasAt ixData 2 12 → Named g metasAt infosAt 0 a 1 → Named g metasAt infosAt 1 b 0 →
    Apart a b → Says g .b4 ixData 2 → Says g .b8 (ixData + 4) n → Plain g a → g.load .b1 (.ofNat (a + aSigner)) = some 1 → g.load .b1 (.ofNat (b + aWritable)) = some 1 →
    (∃ z, wd g (b + aLen) = some z ∧ Readable g (.ofNat b) (aData + z.toNat)) → wd g (a + aLamports) = some x → wd g (b + aLamports) = some y → n.toNat ≤ x.toNat → y.toNat + n.toNat < 2 ^ 64 →
    ∃ g', S sysInvoke [.ofNat ixAt, .ofNat infosAt, 2, .ofNat signersAt, 0] g = some (0, g')
  create : ∀ {g : GuestMem} {t p : Nat} {n sp x y : UInt64} {o : Nat → UInt64}, Flat g → (∃ y, wd g (heap + 32760) = some y) → SystemThere g → wd g ixAt = some (.ofNat systemId) → ToSystem g ixAt metasAt ixData 2 52 → Named g metasAt infosAt 0 t 1 →
    Named g metasAt infosAt 1 p 1 → p + aData ≤ t ∨ t + aData + sp.toNat ≤ p → Says g .b4 ixData 13 → Says g .b8 (ixData + 4) n → Says g .b8 (ixData + 12) sp → (∀ j, j < 4 → Says g .b8 (ixData + (20 + 8 * j)) (o j)) → sp.toNat ≤ growth →
    Plain g t → SignedBy S I g t → Readable g (.ofNat t) (aData + sp.toNat) → Plain g p → g.load .b1 (.ofNat (p + aSigner)) = some 1 → wd g (p + aLamports) = some x → wd g (t + aLamports) = some y → n.toNat ≤ x.toNat → y.toNat + n.toNat < 2 ^ 64 →
    ∃ g', S sysInvoke [.ofNat ixAt, .ofNat infosAt, 2, .ofNat signersAt, 1] g = some (0, g')
  createFree : ∀ {g : GuestMem} {t : Nat} {sp : UInt64} {o : Nat → UInt64}, Flat g → (∃ y, wd g (heap + 32760) = some y) → SystemThere g → wd g ixAt = some (.ofNat systemId) → ToSystem g ixAt metasAt ixData 1 52 → Named g metasAt infosAt 0 t 1 →
    Says g .b4 ixData 13 → Says g .b8 (ixData + 4) 0 → Says g .b8 (ixData + 12) sp → (∀ j, j < 4 → Says g .b8 (ixData + (20 + 8 * j)) (o j)) → sp.toNat ≤ growth → Plain g t → SignedBy S I g t →
    Readable g (.ofNat t) (aData + sp.toNat) → ∃ g', S sysInvoke [.ofNat ixAt, .ofNat infosAt, 1, .ofNat signersAt, 1] g = some (0, g')

/-- **What an account costs**: `sol_get_rent_sysvar` copies the bank's rent, which is the lamports a byte for a year, `rate`, and the years that make an account exempt, `years`, a float that has been 2.0 and is 1.0 with
twice the rate (SIMD-0194). -/
structure Rents (S : Runtime) (rate years : UInt64) : Prop where
  known : years = 0x3FF0000000000000 ∨ years = 0x4000000000000000
  answers : ∀ {g : GuestMem}, Flat g → (∃ y, wd g (heap + 32760) = some y) → ∃ g', S sysRent [.ofNat rentAt] g = some (0, g') ∧ wd g' rentAt = some rate ∧ wd g' (rentAt + 8) = some years

/-- What a byte costs an account that stays. -/
def perByte (rate years : UInt64) : UInt64 := if years = 0x4000000000000000 then rate + rate else rate

/-! ## An account made, and a transfer -/

def Need.isMake (U : List Nat) (p t : Nat) (name : String) (r1 : Nat) (w : Third) (ok : List Call → V → Bool → Bool) : Need → Bool
  | .call nm us s log _ => match toMake U s.cells with
    | some (p', t', pay, _, two) => p' = p && t' = t && ok log pay two && nm = sysInvoke && us = [.lit (.ofNat ixAt), .lit (.ofNat infosAt), .lit (if two then 2 else 1), .lit (.ofNat signersAt), .lit 1] && s.cells.all Cell.inHeap &&
      findsWord.seedsWord s.cells name r1 w && Sym.look .b8 0 (slices + 48 - heap) s.cells = some (.lit (.ofNat bumpAt)) && Sym.look .b8 0 (slices + 56 - heap) s.cells = some (.lit 1) &&
      Sym.look .b8 0 (signersAt - heap) s.cells = some (.lit (.ofNat slices)) && Sym.look .b8 0 (signersAt + 8 - heap) s.cells = some (.lit 4) &&
      log.any fun c => findsWord c name r1 w && Sym.look .b8 0 (bumpAt - heap) s.cells = some (.new (c.given + 4))
    | none => false
  | _ => false

/-- The words of the header at `r` that the runtime asks about are as they were. -/
def oldHeader (r : Nat) (cells : List Cell) : Bool := Sym.look .b1 r aSigner cells = some (.old .b1 r aSigner) && Sym.look .b1 r aWritable cells = some (.old .b1 r aWritable) && Sym.look .b8 r aLen cells = some (.old .b8 r aLen) &&
  (List.range 4).all fun j => Sym.look .b8 r (aOwner + 8 * j) cells = some (.old .b8 r (aOwner + 8 * j)) && Sym.look .b8 r (aKey + 8 * j) cells = some (.old .b8 r (aKey + 8 * j))

/-- `z`: the place of the System program. -/
def Need.isSend (U : List Nat) (p t z : Nat) (ok : List Call → V → V → V → Bool) : Need → Bool
  | .call nm us s log _ => nm = sysInvoke && us = [.lit (.ofNat ixAt), .lit (.ofNat infosAt), .lit 2, .lit (.ofNat signersAt), .lit 0] && oldHeader p s.cells && oldHeader t s.cells && oldHeader z s.cells &&
    match toMove U s.cells, Sym.look .b8 p aLamports s.cells, Sym.look .b8 t aLamports s.cells with
    | some (p', t', v), some x, some y => p' = p && t' = t && ok log v x y
    | _, _, _ => false
  | _ => false

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {g : GuestMem}

theorem Plain.of {g g0 : GuestMem} {a : Nat} (k : ∀ w o, o + size w ≤ aData → g.load w (.ofNat (a + o)) = g0.load w (.ofNat (a + o))) (h : Plain g0 a) : Plain g a :=
  ⟨fun j hj => (k .b8 (aOwner + 8 * j) (by have : aOwner = 40 := rfl; have : aData = 88 := rfl; simp only [size]; omega)).trans (h.owner j hj), (k .b8 aLen (by decide)).trans h.empty, (k .b1 aWritable (by decide)).trans h.writable⟩

/-- **An account is made**, where what the invocation was given is as `createF` writes it, who pays can, and the seeds sign (`who`). -/
theorem make_does {I : Dg} (Py : Pays S I) (R : Reach ε U C) (gd : Ground ε U) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {p t z : Nat} (ct : C t = room t) (bt : ε.base t < 2 ^ 41) (bp : ε.base p < 2 ^ 41)
    (sys : input ≤ ε.base z ∧ ε.base z < 2 ^ 41 ∧ ∀ j, j < 4 → wd ε.g0 (ε.base z + (aKey + 8 * j)) = some 0) (pt : Plain ε.g0 (ε.base t)) (pp : Plain ε.g0 (ε.base p)) (sg : ε.g0.load .b1 (.ofNat (ε.base p + aSigner)) = some 1)
    {x y : UInt64} (hx : wd ε.g0 (ε.base p + aLamports) = some x) (hy : wd ε.g0 (ε.base t + aLamports) = some y) {pay : V} {len : UInt64} {two : Bool} (hm : toMake U s.cells = some (p, t, pay, len, two))
    (pay : if two = true then (pay.val ε).toNat ≤ x.toNat ∧ y.toNat + (pay.val ε).toNat < 2 ^ 64 else pay.val ε = 0) (ih : s.cells.all Cell.inHeap = true) (H : Holds ε U s g) (who : SignedBy S I g (ε.base t)) :
    ∃ m, S sysInvoke [.ofNat ixAt, .ofNat infosAt, if two then 2 else 1, .ofNat signersAt, 1] g = some (0, m) := by
  have i0 : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have a5 : aData = 88 := rfl
  have Kg := H.only_heap ih
  have kept : ∀ {w : MemWidth} {a : Nat}, input ≤ a → a < 2 ^ 42 → g.load w (.ofNat a) = ε.g0.load w (.ofNat a) := fun h h' => Kg.load H.flat0 (by rw [lit_toNat (by omega)]; exact off_heap h)
  unfold toMake at hm
  dsimp only at hm
  split at hm
  · rename_i p1' t1' n1 len1 v1 wp wt wn wl wv
    split at hm
    · rename_i cd
      cases hm
      obtain ⟨ne, p1, p2, t1, t2, small, ⟨u0, ui, upp, ut⟩, hn, lp, lt, words⟩ := cd
      have lowp := gd.low _ upp p1 p2; have lowt := gd.low _ ut t1 t2
      have rm : ∀ {a}, 1 ≤ a → a ≤ 32 → room a = 10328 := fun h h' => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      have wdp := H.lay.wide _ upp; have wdt := H.lay.wide _ ut
      rw [rm p1 p2] at wdp; rw [rm t1 t2] at wdt
      have apt := H.lay.apart _ upp _ ut ne p2
      obtain ⟨ins, nt, np, s13, sn, ssp, sow⟩ := make_laid H (n := n1.toNat) h0 upp ut ⟨p1, p2⟩ ⟨t1, t2⟩ lowp lowt (fun x hx => by
        have := List.all_eq_true.mp words x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this) wv lp lt
      rw [UInt64.ofNat_toNat] at ins
      have plain : ∀ {a}, input ≤ a → a < 2 ^ 41 → Plain ε.g0 a → Plain g a := fun h h' => Plain.of fun w o ho => kept (by omega) (by omega)
      have there : SystemThere g := ⟨_, sys.1, by omega, fun j hj => (kept (w := .b8) (by omega) (by have : aKey = 8 := rfl; omega)).trans (sys.2.2 j hj)⟩
      have ak : aKey = 8 := rfl
      have hw : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) s.cells = some v → wd g p = some (v.val ε) := fun a b l => H.hword R h0 c0 a b l
      have whole := R.whole H.lay.heap h0 c0 H.flat H.frame.rd
      have a3 : aLamports = 72 := rfl
      have id_ : wd g ixAt = some (.ofNat systemId) := hw (p := ixAt) (v := .lit (.ofNat systemId)) (by decide) (by decide) (by
        have := List.all_eq_true.mp words (.b8, ixAt, .lit (.ofNat systemId)) (List.mem_of_getElem? (i := 0) rfl)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1)
      have grows : Readable g (.ofNat (ε.base t)) (aData + len.toNat) := by
        have gr : growth = 10240 := rfl
        unfold Readable; rw [H.frame.rd]
        exact R.bytes (r := t) (o := 0) (n := aData + len.toNat) ut (by rw [ct, rm t1 t2]; omega)
      rcases hn with rfl | rfl
      · rw [ite_eq_left (by decide)] at pay
        exact Py.create H.flat whole there id_ ins nt np (by have gr : growth = 10240 := rfl; omega) s13 sn ssp sow small (plain lowt bt pt) who grows (plain lowp bp pp) ((kept (by omega) (by have : aSigner = 1 := rfl; omega)).trans sg)
          ((kept (w := .b8) (by omega) (by omega)).trans hx) ((kept (w := .b8) (by omega) (by omega)).trans hy) pay.1 pay.2
      · rw [ite_eq_right (by decide)] at pay
        rw [pay] at sn
        exact Py.createFree H.flat whole there id_ ins nt s13 sn ssp sow small (plain lowt bt pt) who grows
    · cases hm
  · cases hm

/-- **The account is made**, where it is nobody's at an address of this program's, and who pays has what it costs. -/
theorem make_met {I : Dg} (Py : Pays S I) (Sv : Serves S) (T : Tidy' S) (R : Reach ε U C) (gd : Ground ε U) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {p t z r1 : Nat} {w : Third} (fw : w.fine ε U C) (u1 : r1 ∈ U) (up : rProg ∈ U)
    (k1 : aKey + 32 ≤ C r1) (kp : 32 ≤ C rProg) (ct : C t = room t) (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) (bt : ε.base t < 2 ^ 41) (bp : ε.base p < 2 ^ 41)
    (hI : dgOf ε.g0 (ε.at_ rProg 0) = I) (d : Derived S I [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] (dgOf ε.g0 (.ofNat (ε.base t + aKey))))
    (sys : input ≤ ε.base z ∧ ε.base z < 2 ^ 41 ∧ ∀ j, j < 4 → wd ε.g0 (ε.base z + (aKey + 8 * j)) = some 0) (pt : Plain ε.g0 (ε.base t)) (pp : Plain ε.g0 (ε.base p)) (sg : ε.g0.load .b1 (.ofNat (ε.base p + aSigner)) = some 1)
    {x y : UInt64} (hx : wd ε.g0 (ε.base p + aLamports) = some x) (hy : wd ε.g0 (ε.base t + aLamports) = some y) {ok : List Call → V → Bool → Bool}
    (pays : ∀ log pay two, ok log pay two = true → (∀ c ∈ log, c.holds S ε U) → if two = true then (pay.val ε).toNat ≤ x.toNat ∧ y.toNat + (pay.val ε).toNat < 2 ^ 64 else pay.val ε = 0) {m : Need} (e : m.isMake U p t name r1 w ok = true) : m.met S ε U := by
  cases m with
  | fact => cases e
  | call nm us s log evs =>
    simp only [Need.isMake] at e
    split at e
    · rename_i p' t' pay len two hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at e
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hok⟩, rfl⟩, rfl⟩, ih⟩, sw⟩, b1⟩, b2⟩, g1⟩, g2⟩, c, hc, fd, bu⟩ := e
      intro lg _ g H
      have i0 : input = 17179869184 := rfl
      have ch : heap = 12884901888 := rfl
      have cs : slices = 12884902192 := rfl
      have cb : bumpAt = 12884902896 := rfl
      have cg : signersAt = 12884902800 := rfl
      have ak : aKey = 8 := rfl
      have Kg := H.only_heap ih
      have lowt : input ≤ ε.base t' := by
        unfold toMake at hm; dsimp only at hm
        split at hm
        · split at hm
          · rename_i cd; cases hm; obtain ⟨-, -, -, t1, t2, -, ⟨-, -, -, ut⟩, -⟩ := cd; exact gd.low _ ut t1 t2
          · cases hm
        · cases hm
      have dkey : ∀ {a}, input ≤ a → a < 2 ^ 42 → dgOf g (.ofNat a) = dgOf ε.g0 (.ofNat a) := fun h h' => Kg.dg (by rw [lit_toNat (by omega)]; exact off_heap h) (by rw [lit_toNat (by omega)]; omega)
      have hw : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) s.cells = some v → wd g p = some (v.val ε) := fun a b l => H.hword R h0 c0 a b l
      have who : SignedBy S I g (ε.base t') := by
        obtain ⟨-, u, u', l, l3, dp, sl, bs, e1, hx', bump⟩ := word_gave Sv T (lg c hc) R h0 c0 fd fw u1 up k1 kp a1 ap (by rw [hI]; exact d)
        obtain ⟨sl', bs'⟩ := seeds_ok H R h0 c0 sw u1 k1 fw Kg a1
        have wb := hw (p := bumpAt) (by omega) (by omega) bu
        obtain ⟨l4, h4⟩ : ∃ l4 : List (UInt64 × UInt64), l4 = [((.ofNat (nameAt 0) : UInt64), (8 : UInt64)), (ε.at_ r1 aKey, 32), w.slice ε] ++ [((.ofNat bumpAt : UInt64), (1 : UInt64))] := ⟨_, rfl⟩
        have n4 : l4.length = 4 := by rw [h4]; rfl
        refine ⟨u, u', _, l, l4, dp.trans hI, sl, e1, by rw [hx', dkey (by omega) (by have : aKey = 8 := rfl; omega)], hw (by omega) (by omega) g1, by rw [n4]; exact hw (by omega) (by omega) g2,
          ⟨fun i y hy => ?_, fun y hy => ?_⟩, ?_⟩
        · rw [h4] at hy
          by_cases hi : i < 3
          · rw [List.getElem?_append_left (by simpa using hi)] at hy; exact sl'.words i y hy
          · have : i = 3 := by have := (List.getElem?_eq_some_iff.1 hy).1; simp at this; omega
            subst this
            cases hy
            rw [ofNat_add, ofNat_add]
            exact ⟨hw (p := slices + 48) (by omega) (by omega) b1, hw (p := slices + 56) (by omega) (by omega) b2⟩
        · rw [h4] at hy
          rcases List.mem_append.1 hy with hy | hy
          · exact sl'.bytes y hy
          · cases List.mem_singleton.1 hy
            exact heap_there (R.roomy H.lay.heap h0 c0 H.frame.rd) (by rw [lit_toNat (by omega)]; show _ ∧ _ + 1 ≤ _; omega)
        · rw [h4, List.map_append, bs', bs]
          refine congrArg _ (congrArg (fun x => [x]) ?_)
          show bytesAt g (.ofNat bumpAt) 1 = _
          rw [bytes_take g _ (m := 8) (by decide), bytes_take u' _ (m := 8) (by decide), bytes_word, bytes_word, bump, wAt_load H.flat wb]; rfl
      have := make_does Py R gd h0 c0 ct bt bp sys pt pp sg hx hy hm (pays _ _ _ hok lg) ih H who
      cases two <;> exact this
    · cases e

/-- The words of a header, where it is as it was. -/
theorem header_ok (H : Holds ε U s g) (R : Reach ε U C) {r : Nat} (hr : r ∈ U) (r1 : 1 ≤ r ∧ r ≤ 32) (cr : C r = room r) (h : oldHeader r s.cells = true) :
    (∀ x, ε.g0.load .b1 (.ofNat (ε.base r + aSigner)) = some x → g.load .b1 (.ofNat (ε.base r + aSigner)) = some x) ∧ (∀ x, ε.g0.load .b1 (.ofNat (ε.base r + aWritable)) = some x → g.load .b1 (.ofNat (ε.base r + aWritable)) = some x) ∧
      (∀ x, wd ε.g0 (ε.base r + aLen) = some x → wd g (ε.base r + aLen) = some x) ∧ ∀ j, j < 4 → (∀ x, wd ε.g0 (ε.base r + (aOwner + 8 * j)) = some x → wd g (ε.base r + (aOwner + 8 * j)) = some x) ∧
        ∀ x, wd ε.g0 (ε.base r + (aKey + 8 * j)) = some x → wd g (ε.base r + (aKey + 8 * j)) = some x := by
  simp only [oldHeader, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have rm : room r = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have go : ∀ {w : MemWidth} {o : Nat}, o + size w ≤ 10328 → Sym.look w r o s.cells = some (.old w r o) → ∀ x, ε.g0.load w (.ofNat (ε.base r + o)) = some x → g.load w (.ofNat (ε.base r + o)) = some x := fun {w o} ho hl x hx => by
    have := H.word R hr (by rw [rm]; exact ho) (by rw [cr, rm]; exact ho) hl
    refine this.trans ?_
    show some ((ε.g0.load w (.ofNat (ε.base r + o))).getD 0) = _
    rw [hx]; rfl
  have k : aKey = 8 := rfl
  have o : aOwner = 40 := rfl
  exact ⟨go (by decide) h1, go (by decide) h2, go (w := .b8) (by decide) h3, fun j hj => ⟨go (w := .b8) (by simp only [size]; omega) (h4 j hj).1, go (w := .b8) (by simp only [size]; omega) (h4 j hj).2⟩⟩

/-- **A transfer is made**, where who gives signs and has the lamports. -/
theorem send_met {I : Dg} (Py : Pays S I) (R : Reach ε U C) (gd : Ground ε U) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {p t z : Nat} (hp : p ∈ U ∧ 1 ≤ p ∧ p ≤ 32 ∧ C p = room p) (ht : t ∈ U ∧ 1 ≤ t ∧ t ≤ 32 ∧ C t = room t) (hz : z ∈ U ∧ 1 ≤ z ∧ z ≤ 32 ∧ C z = room z)
    (sys : ∀ j, j < 4 → wd ε.g0 (ε.base z + (aKey + 8 * j)) = some 0) (pp : Plain ε.g0 (ε.base p)) (sg : ε.g0.load .b1 (.ofNat (ε.base p + aSigner)) = some 1)
    (wt : ε.g0.load .b1 (.ofNat (ε.base t + aWritable)) = some 1) {len : UInt64} (lt : wd ε.g0 (ε.base t + aLen) = some len) (sl : len.toNat ≤ growth) {ok : List Call → V → V → V → Bool}
    (pays : ∀ log v x y, ok log v x y = true → (∀ c ∈ log, c.holds S ε U) → (v.val ε).toNat ≤ (x.val ε).toNat ∧ (y.val ε).toNat + (v.val ε).toNat < 2 ^ 64) {m : Need} (e : m.isSend U p t z ok = true) : m.met S ε U := by
  cases m with
  | fact => cases e
  | call nm us s log evs =>
    simp only [Need.isSend, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, op⟩, ot⟩, oz⟩, e⟩ := e
    split at e
    · rename_i p' t' v x y hm hx hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨⟨rfl, rfl⟩, hok⟩ := e
      intro lg _ g H
      obtain ⟨n1, n2⟩ := pays _ _ _ _ hok lg
      obtain ⟨p1, p2, p3, p4⟩ := header_ok H R hp.1 ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2 op
      obtain ⟨-, t2, t3, -⟩ := header_ok H R ht.1 ⟨ht.2.1, ht.2.2.1⟩ ht.2.2.2 ot
      obtain ⟨-, -, -, z4⟩ := header_ok H R hz.1 ⟨hz.2.1, hz.2.2.1⟩ hz.2.2.2 oz
      have i0 : input = 17179869184 := rfl
      have b0 : ε.base 0 = heap := H.lay.heap
      have r0 : room 0 = 32768 := rfl
      have a5 : aData = 88 := rfl
      have gr : growth = 10240 := rfl
      have a3 : aLamports = 72 := rfl
      have rm : ∀ {a}, 1 ≤ a ∧ a ≤ 32 → room a = 10328 := fun h => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      unfold toMove at hm
      split at hm
      · split at hm
        · rename_i c
          cases hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          obtain ⟨tr, -, up, ut, -, -, -, -, ne⟩ := c
          simp only [transfers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at tr
          obtain ⟨⟨⟨-, words⟩, lp⟩, lt'⟩ := tr
          have lowp := gd.low _ hp.1 hp.2.1 hp.2.2.1; have lowt := gd.low _ ht.1 ht.2.1 ht.2.2.1; have lowz := gd.low _ hz.1 hz.2.1 hz.2.2.1
          have sp := H.lay.small _ hp.1; have st := H.lay.small _ ht.1; have sz := H.lay.small _ hz.1
          have wdp := H.lay.wide _ hp.1; have wdt := H.lay.wide _ ht.1
          rw [rm ⟨hp.2.1, hp.2.2.1⟩] at wdp; rw [rm ⟨ht.2.1, ht.2.2.1⟩] at wdt
          have apt := H.lay.apart _ hp.1 _ ht.1 ne hp.2.2.1
          have say : ∀ {w : MemWidth} {a : Nat} {u : V}, (w, a, u) ∈ transferWords p' t' v → Says g w a (u.val ε) := fun {w a u} hm => by
            obtain ⟨h1, h2, h3⟩ := words _ hm
            dsimp only at h1 h2 h3
            exact H.says (r := 0) (o := a - heap) h0 (by rw [r0]; omega) h1 (by rw [b0]; omega)
          have one1 : lowOf .b1 1 = 1 := by decide +kernel
          have zero1 : lowOf .b1 0 = 0 := by decide +kernel
          have two4 : lowOf .b4 2 = 2 := by decide +kernel
          have ins : ToSystem g ixAt metasAt ixData 2 12 := by
            refine ⟨⟨systemId, say (u := .lit _) (List.mem_of_getElem? (i := 0) rfl), fun j hj => say (u := .lit 0) ?_⟩, say (u := .lit _) (List.mem_of_getElem? (i := 1) rfl),
              say (u := .lit 2) (List.mem_of_getElem? (i := 2) rfl), say (u := .lit _) (List.mem_of_getElem? (i := 3) rfl), say (u := .lit 12) (List.mem_of_getElem? (i := 4) rfl)⟩
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
          have nam : ∀ i a sg, (i = 0 ∧ a = p' ∧ sg = 1) ∨ (i = 1 ∧ a = t' ∧ sg = 0) → Named g metasAt infosAt i (ε.base a) sg := by
            intro i a sg hia
            have ia : input ≤ ε.base a ∧ ε.base a < 2 ^ 42 := by rcases hia with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
            have au : a ∈ U ∧ room a = 10328 ∧ Sym.look .b8 a aLen s.cells = some (.old .b8 a aLen) := by
              rcases hia with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
              · exact ⟨hp.1, rm ⟨hp.2.1, hp.2.2.1⟩, lp⟩
              · exact ⟨ht.1, rm ⟨ht.2.1, ht.2.2.1⟩, lt'⟩
            have go : ∀ {x : MemWidth × Nat × V}, x ∈ ([(.b8, metasAt + 16 * i, .ptr a aKey), (.b1, metasAt + 16 * i + 8, .low .b1 (.lit 1)), (.b1, metasAt + 16 * i + 9, .low .b1 (.lit sg)),
                (.b8, infosAt + 56 * i, .ptr a aKey), (.b8, infosAt + 56 * i + 8, .ptr a aLamports), (.b8, infosAt + 56 * i + 16, .old .b8 a aLen), (.b8, infosAt + 56 * i + 24, .ptr a aData),
                (.b8, infosAt + 56 * i + 32, .ptr a aOwner)] : List (MemWidth × Nat × V)) → x ∈ transferWords p' t' v := fun hx => by
              rcases hia with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact List.mem_append_left _ (List.mem_append_right _ hx)
              · exact List.mem_append_right _ hx
            have sv : lowOf .b1 sg = sg := by rcases hia with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | exact one1 | exact zero1
            have ptr : ∀ {q r o : Nat}, (.b8, q, V.ptr r o) ∈ transferWords p' t' v → Says g .b8 q (.ofNat (ε.base r + o)) := fun h => say h
            refine ⟨ia, ptr (go (List.mem_of_getElem? (i := 0) rfl)), ?_, ?_, ⟨ptr (go (List.mem_of_getElem? (i := 3) rfl)), ptr (go (List.mem_of_getElem? (i := 4) rfl)), ptr (go (List.mem_of_getElem? (i := 6) rfl)),
              ptr (go (List.mem_of_getElem? (i := 7) rfl))⟩, ⟨_, say (go (List.mem_of_getElem? (i := 5) rfl)), H.says (r := a) (o := aLen) au.1 (by rw [au.2.1]; decide) au.2.2 rfl⟩⟩
            · have := say (u := .low .b1 (.lit 1)) (go (List.mem_of_getElem? (i := 1) rfl)); rwa [show (V.low .b1 (.lit 1)).val ε = lowOf .b1 1 from rfl, one1] at this
            · have := say (u := .low .b1 (.lit sg)) (go (List.mem_of_getElem? (i := 2) rfl)); rwa [show (V.low .b1 (.lit sg)).val ε = lowOf .b1 sg from rfl, sv] at this
          have s2 : Says g .b4 ixData 2 := by
            have := say (u := .low .b4 (.lit 2)) (List.mem_of_getElem? (i := 5) rfl); rwa [show (V.low .b4 (.lit 2)).val ε = lowOf .b4 2 from rfl, two4] at this
          have lamw : ∀ {r : Nat} {u : V}, r ∈ U → 1 ≤ r ∧ r ≤ 32 → C r = room r → Sym.look .b8 r aLamports s.cells = some u → wd g (ε.base r + aLamports) = some (u.val ε) := fun hr r1 cr l =>
            H.word R (w := .b8) hr (by rw [rm r1]; decide) (by rw [cr, rm r1]; decide) l
          refine Py.transfer H.flat (R.whole H.lay.heap h0 c0 H.flat H.frame.rd) ⟨_, lowz, by omega, fun j hj => (z4 j hj).2 _ (sys j hj)⟩
            (H.hword (v := .lit (.ofNat systemId)) R h0 c0 (by decide) (by decide) (words _ (List.mem_of_getElem? (i := 0) rfl)).1) ins (nam 0 p' 1 (.inl ⟨rfl, rfl, rfl⟩)) (nam 1 t' 0 (.inr ⟨rfl, rfl, rfl⟩))
            (by unfold Apart; omega) s2 (say (List.mem_of_getElem? (i := 6) rfl)) ⟨fun j hj => (p4 j hj).1 _ (pp.owner j hj), p3 _ pp.empty, p2 _ pp.writable⟩ (p1 _ sg) (t2 _ wt) ⟨len, t3 _ lt, ?_⟩
            (lamw hp.1 ⟨hp.2.1, hp.2.2.1⟩ hp.2.2.2 hx) (lamw ht.1 ⟨ht.2.1, ht.2.2.1⟩ ht.2.2.2 hy) n1 n2
          unfold Readable; rw [H.frame.rd]
          have := R.bytes (r := t') (o := 0) (n := aData + len.toNat) ht.1 (by rw [ht.2.2.2, rm ⟨ht.2.1, ht.2.2.1⟩]; omega)
          exact this
        · cases hm
      · cases hm
    · cases e
end

/-! Needs of the calls that `deposit` makes. -/

/-- An address is to be found whose number is a word of the heap; or its words are to be the key of the account in place `r`. -/
def Need.isWordFind (r : Nat) (name : String) (r1 : Nat) (w : Third) : Need → Bool
  | .call nm us s _ _ => findsWord ⟨nm, us, s.cells, s.given, findNotes ++ [(0, bumpAt - heap)]⟩ name r1 w
  | .fact l log _ => (List.range 4).any fun j => log.any fun c => findsWord c name r1 w && l = [⟨.eq, .old .b8 r (aKey + 8 * j), .new (c.given + j), true⟩]
/-- Nothing is to be copied. -/
def Need.isNoCopy : Need → Bool
  | .call nm us _ _ _ => nm = sysMemcpy && match us with | [_, _, .lit n] => n = 0 | _ => false
  | _ => false
def Need.isRent : Need → Bool
  | .call nm us _ _ _ => nm = sysRent && us = [.lit (.ofNat rentAt)]
  | _ => false
/-- One of `fs`, after the call `nm` of `us` was noted at these places, the first of them number `k`. -/
def Need.toldBy (nm : UInt32) (us : List V) (k : Nat) (notes : List (Nat × Nat)) (fs : List (List Fact)) : Need → Bool
  | .fact l log _ => l ∈ fs && log.any fun c => c.name = nm && c.args = us && c.given = k && c.notes = notes
  | _ => false

section
variable {S : Runtime} {ε : Env} {U : List Nat} {C : Nat → Nat} {s : Sym} {g : GuestMem}

theorem word_met (Sv : Serves S) (T : Tidy' S) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {name : String} {r r1 : Nat} {w : Third} (fw : w.fine ε U C) (u1 : r1 ∈ U) (up : rProg ∈ U) (k1 : aKey + 32 ≤ C r1) (kp : 32 ≤ C rProg)
    (a1 : input ≤ ε.base r1 ∧ ε.base r1 < 2 ^ 41) (ap : input ≤ ε.base rProg ∧ ε.base rProg < 2 ^ 41) {k : Nat → UInt64} (hk : ∀ j, j < 4 → (V.old .b8 r (aKey + 8 * j)).val ε = k j)
    (d : Derived S (dgOf ε.g0 (ε.at_ rProg 0)) [tagB name, dgB (dgOf ε.g0 (ε.at_ r1 aKey)), w.bytes ε] (dg4 k)) {x : Need} (e : x.isWordFind r name r1 w = true) : x.met S ε U := by
  cases x with
  | call nm us s =>
    intro _ _ g H
    obtain ⟨-, m, -, -, -, -, -, h, -⟩ := finds_word Sv (c := ⟨nm, us, s.cells, s.given, findNotes ++ [(0, bumpAt - heap)]⟩) (fs := s.facts) H R h0 c0 e fw u1 up k1 kp a1 ap d
    exact ⟨m, h⟩
  | fact l log =>
    simp only [Need.isWordFind, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨j, hj, c, hc, is, rfl⟩ := e
    intro lg _
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := (word_gave Sv T (lg c hc) R h0 c0 is fw u1 up k1 kp a1 ap d).1
    simp only [dg4, Dg.mk.injEq] at this
    obtain ⟨e0, e1, e2, e3⟩ := this
    show ((V.old .b8 r (aKey + 8 * j)).val ε == ε.gave (c.given + j)) = true
    rw [hk j hj, beq_iff_eq]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> apply UInt64.toBitVec_inj.1 <;> symm <;> assumption

theorem no_copy_met (Sv : Serves S) {x : Need} (e : x.isNoCopy = true) : x.met S ε U := by
  cases x with
  | fact => cases e
  | call nm us s =>
    simp only [Need.isNoCopy, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, e⟩ := e
    split at e
    · rename_i a b n
      have e := of_decide_eq_true e; subst e
      exact fun _ _ g H => Sv.copy H.flat (.inl rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _)) (by show _ + 0 ≤ _ ∨ _ + 0 ≤ _; omega)
    · cases e

theorem rent_met {rate years : UInt64} (Rn : Rents S rate years) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) {x : Need} (e : x.isRent = true) : x.met S ε U := by
  cases x with
  | fact => cases e
  | call nm us s =>
    simp only [Need.isRent, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact fun _ _ g H => by obtain ⟨m, h, -⟩ := Rn.answers H.flat (R.whole H.lay.heap h0 c0 H.flat H.frame.rd); exact ⟨m, h⟩

theorem told_met {nm : UInt32} {us : List V} {k : Nat} {notes : List (Nat × Nat)} {fs : List (List Fact)}
    (h : ∀ g m, Flat g → (memOf g).rd = (memOf ε.g0).rd → S nm (us.map (V.val ε)) g = some (0, m) → (∀ j r o, notes[j]? = some (r, o) → ε.gave (k + j) = (m.load .b8 (ε.at_ r o)).getD 0) → ∀ l ∈ fs, ∃ f ∈ l, f.holds ε)
    {x : Need} (e : x.toldBy nm us k notes fs = true) : x.met S ε U := by
  cases x with
  | call => cases e
  | fact l log =>
    simp only [Need.toldBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨hl, ⟨nm', us', cs, k', ns'⟩, hc, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := e
    intro lg _
    obtain ⟨u, m, H, e, gv⟩ := lg _ hc
    exact h u m H.flat H.frame.rd e gv l hl

/-- What the rent call told. -/
theorem rent_gave {rate years : UInt64} (Rn : Rents S rate years) (R : Reach ε U C) (h0 : 0 ∈ U) (c0 : C 0 = 32768) (b0 : ε.base 0 = heap) {u m : GuestMem} (F : Flat u) (rd : (memOf u).rd = (memOf ε.g0).rd) {k : Nat}
    (e : S sysRent [.ofNat rentAt] u = some (0, m)) (gv : ∀ j r o, [(0, rentAt - heap), (0, rentAt - heap + 8)][j]? = some (r, o) → ε.gave (k + j) = (m.load .b8 (ε.at_ r o)).getD 0) : ε.gave k = rate ∧ ε.gave (k + 1) = years := by
  obtain ⟨m', e', h1, h2⟩ := Rn.answers F (R.whole b0 h0 c0 F rd)
  rw [e] at e'; cases e'
  have a1 : ε.at_ 0 (rentAt - heap) = .ofNat rentAt := by unfold Env.at_; rw [b0]; rfl
  have a2 : ε.at_ 0 (rentAt - heap + 8) = .ofNat (rentAt + 8) := by unfold Env.at_; rw [b0]; rfl
  exact ⟨(gv 0 0 _ rfl).trans (by rw [a1, show m.load .b8 (.ofNat rentAt) = some rate from h1]; rfl), (gv 1 0 _ rfl).trans (by rw [a2, show m.load .b8 (.ofNat (rentAt + 8)) = some years from h2]; rfl)⟩
end

#assert_std_axioms store_some walk_goes begins_goes finds_ok finds_gave find_met walks_goes loose_goes hash_met finds_word word_gave make_met send_met word_met told_met rent_gave
end SolanaLift.Vault

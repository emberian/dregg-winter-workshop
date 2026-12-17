-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Sym

/-!
# A lift does not read the stack below the words it reaches

`lift_extend`: lifting in `exec` (no execution read) from a symbolic state whose stack has more
words below gives the same tree, and where the lift runs out of fuel, the same stop with the
extra words still below the stack, as long as the deeper stack leaves room for every word the
lift may push (`σ.stack.length + ext.length + fuel ≤ 1024`: each instruction leaves at most one
word more than it found). An instruction that finds too few words stops the lift (`Stuck.Why.stack`)
and is no fuel stop, so the statement is about lifts whose every instruction had its operands.

This is what makes a segment template a function of the code and the start pc: the template is
lifted at the depth the block reaches and serves every frame state with at least that many words
(`Seg.seg_cut_deep`, `Seg.seg_ends_deep`).
-/

namespace Dreggference.Evm.Sym

open Jaune

set_option autoImplicit false

/-- The symbolic state with the words `ext` below its stack. -/
def SymState.extend (σ : SymState) (ext : List Expr) : SymState := { σ with stack := σ.stack ++ ext }

/-- A stop with the words `ext` below the stack of its state. -/
def Stuck.extend (st : Stuck) (ext : List Expr) : Stuck := { st with state := st.state.extend ext }

@[simp] theorem SymState.extend_pc (σ : SymState) (ext : List Expr) : (σ.extend ext).pc = σ.pc := rfl
@[simp] theorem SymState.extend_stack (σ : SymState) (ext : List Expr) :
    (σ.extend ext).stack = σ.stack ++ ext := rfl
@[simp] theorem Stuck.extend_pre (st : Stuck) (ext : List Expr) : (st.extend ext).pre = st.pre := rfl
@[simp] theorem Stuck.extend_state (st : Stuck) (ext : List Expr) :
    (st.extend ext).state = st.state.extend ext := rfl
@[simp] theorem Stuck.extend_why (st : Stuck) (ext : List Expr) : (st.extend ext).why = st.why := rfl

theorem takeN_append (ext : List Expr) : ∀ (n : Nat) (s args rest : List Expr),
    takeN n s = some (args, rest) → takeN n (s ++ ext) = some (args, rest ++ ext) ∧ rest.length + n = s.length
  | 0, s, args, rest, h => by
    simp only [takeN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [takeN]
  | n + 1, [], _, _, h => by simp [takeN] at h
  | n + 1, x :: s, args, rest, h => by
    simp only [takeN] at h
    cases hs : takeN n s with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨a, r⟩ := p
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := takeN_append ext n s a r hs
      simp only [List.cons_append, takeN, h1, List.length_cons]
      exact ⟨by simp, by omega⟩

theorem swap_append {l l' : List Expr} {n : Nat} (ext : List Expr) (h : List.swap l n = some l') :
    List.swap (l ++ ext) n = some (l' ++ ext) := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.swap] at h
    cases hy : xs[n]? with
    | none => rw [hy] at h; cases h
    | some y =>
      rw [hy] at h
      cases h
      have hn : n < xs.length := (List.getElem?_eq_some_iff.1 hy).1
      simp only [List.cons_append, List.swap, List.getElem?_append_left hn, hy,
        List.set_append_left _ _ hn]
      rfl

theorem swap_length' {l l' : List Expr} {n : Nat} (h : List.swap l n = some l') :
    l'.length = l.length := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.swap] at h
    cases hy : xs[n]? with
    | none => rw [hy] at h; cases h
    | some y => rw [hy] at h; cases h; simp

theorem getElem?_append_of_some {l : List Expr} {n : Nat} {e : Expr} (ext : List Expr)
    (h : l[n]? = some e) : (l ++ ext)[n]? = some e := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem takeN_append_eq {n : Nat} {s args rest : List Expr} (ext : List Expr)
    (h : takeN n s = some (args, rest)) : takeN n (s ++ ext) = some (args, rest ++ ext) :=
  (takeN_append ext n s args rest h).1

theorem takeN_length {n : Nat} {s args rest : List Expr}
    (h : takeN n s = some (args, rest)) : rest.length + n = s.length :=
  (takeN_append [] n s args rest h).2

theorem effSpec_le {op : PlainOp} {n m : Nat} (h : effSpec op = some (n, m)) : m ≤ 1 := by
  unfold effSpec at h
  split at h <;> cases h <;> omega

/-- **One plain instruction** below which the stack has the words `ext`: the same node, the same
next state with `ext` still below, and the instruction leaves at most one word more than it found. -/
theorem plainStep_extend {cfg : Cfg} {ev : Option Steps} {σ σ' : SymState} {op : PlainOp}
    {node : Tree → Tree} (ext : List Expr) (h : plainStep cfg ev σ op = .ok (node, σ'))
    (hroom : σ.stack.length + ext.length < 1024) :
    plainStep cfg ev (σ.extend ext) op = .ok (node, σ'.extend ext) ∧
      σ'.stack.length ≤ σ.stack.length + 1 := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  simp only [SymState.extend] at hroom ⊢
  unfold plainStep at h ⊢
  dsimp only at h hroom ⊢
  split at h <;> (repeat' split at h) <;> (try cases h)
  all_goals
    first
    | (simp_all [swap_append, getElem?_append_of_some, takeN_append_eq]; done)
    | (simp_all [swap_append, getElem?_append_of_some, takeN_append_eq] <;> omega)
    | (have := swap_length' ‹_›; simp_all [swap_append]; done)
    | (simp only [List.cons_append]
       rw [takeN_append_eq ext ‹takeN _ _ = some _›]
       have := takeN_length ‹takeN _ _ = some _›
       simp_all <;> omega)
    | (simp only [‹effSpec _ = some (_, _)›]
       rw [takeN_append_eq ext ‹takeN _ _ = some _›]
       have := takeN_length ‹takeN _ _ = some _›
       have := effSpec_le ‹effSpec _ = some (_, _)›
       simp only [List.length_append]
       rw [if_pos (by omega)]
       simp_all
       omega)

/-- **A halt** below which the stack has the words `ext` ends the same. -/
theorem haltStep_extend {σ : SymState} {l : HaltOp} {t : Tree} (ext : List Expr)
    (h : haltStep σ l = .ok t) : haltStep (σ.extend ext) l = .ok t := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  simp only [SymState.extend]
  unfold haltStep at h ⊢
  dsimp only at h ⊢
  split at h <;> (repeat' split at h) <;> (try cases h) <;> simp_all

/-- **A message call** below which the stack has the words `ext`. -/
theorem callStep_extend {ev : Option Steps} {σ σ' : SymState} {op : MessageOp} {m : Nat}
    {node : Tree → Tree} (ext : List Expr) (h : callStep ev σ op m = .ok (node, σ')) :
    callStep ev (σ.extend ext) op m = .ok (node, σ'.extend ext) ∧
      σ'.stack.length ≤ σ.stack.length + 1 := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  simp only [SymState.extend]
  unfold callStep at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i args rest ht
    rw [takeN_append_eq ext ht]
    have := takeN_length ht
    split at h <;> (try cases h)
    simp_all
    omega

/-- **A creation** below which the stack has the words `ext`. -/
theorem createStep_extend {σ σ' : SymState} {op : MessageOp} {m : Nat}
    {node : Tree → Tree} (ext : List Expr) (h : createStep σ op m = .ok (node, σ')) :
    createStep (σ.extend ext) op m = .ok (node, σ'.extend ext) ∧
      σ'.stack.length ≤ σ.stack.length + 1 := by
  obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
  simp only [SymState.extend]
  unfold createStep at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i args rest ht
    rw [takeN_append_eq ext ht]
    have := takeN_length ht
    split at h <;> (try cases h)
    simp_all
    omega

theorem lens_ne_fuel (stack : List Expr) (n : Nat) (ps : List Nat) : Stuck.Why.lens stack n ps ≠ .fuel := by
  unfold Stuck.Why.lens
  split
  · simp
  · split <;> simp

theorem plainStep_why {cfg : Cfg} {ev : Option Steps} {σ : SymState} {op : PlainOp} {e : Stuck}
    (h : plainStep cfg ev σ op = .error e) : e.why ≠ .fuel := by
  unfold plainStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;>
    simp [SymState.stuck, lens_ne_fuel]

theorem haltStep_why {σ : SymState} {l : HaltOp} {e : Stuck} (h : haltStep σ l = .error e) :
    e.why ≠ .fuel := by
  unfold haltStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> simp [SymState.stuck, lens_ne_fuel]

theorem callStep_why {ev : Option Steps} {σ : SymState} {op : MessageOp} {m : Nat} {e : Stuck}
    (h : callStep ev σ op m = .error e) : e.why ≠ .fuel := by
  unfold callStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> simp [SymState.stuck, lens_ne_fuel]

theorem createStep_why {σ : SymState} {op : MessageOp} {m : Nat} {e : Stuck}
    (h : createStep σ op m = .error e) : e.why ≠ .fuel := by
  unfold createStep at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> (try cases h) <;> simp [SymState.stuck, lens_ne_fuel]

/-! ## The lift -/

/-- The lift from the deeper state against the lift from `σ`: the same tree, and at a fuel stop the
same stop with `ext` below its stack. -/
def ExtR (ext : List Expr) : Except Stuck Tree → Except Stuck Tree → Prop
  | .ok t, r => r = .ok t
  | .error st, r => st.why = .fuel → r = .error (st.extend ext)

theorem ExtR.wrap {ext : List Expr} {r r' : Except Stuck Tree} (f : Tree → Tree) (h : ExtR ext r r') :
    ExtR ext (Sym.wrap f r) (Sym.wrap f r') := by
  cases r with
  | ok t => simp only [ExtR] at h; subst h; rfl
  | error st => intro hf; simp only [ExtR] at h; rw [h hf]; rfl

theorem ExtR.of_why {ext : List Expr} {e : Stuck} (h : e.why ≠ .fuel) (f : Tree → Tree)
    (r : Except Stuck Tree) : ExtR ext (Sym.wrap f (.error e)) r := fun hf => absurd hf h

theorem ExtR.andThen {ext : List Expr} {K : SymState → Except Stuck Tree} {n : Nat}
    {f : Tree → Tree} {σ' σ'' : SymState} (hσ : σ'' = σ'.extend ext)
    (h : ExtR ext (K σ') (K (σ'.extend ext))) :
    ExtR ext (Sym.andThen none n σ' K f) (Sym.andThen none n σ'' K f) := by
  subst hσ
  exact ExtR.wrap _ h

theorem conc_none : ∀ (ps : List Nat) (σ : SymState), conc none ps σ = (id, σ)
  | [], _ => rfl
  | p :: ps, σ => by
    simp only [conc, wordAt, Option.map_none]
    cases hp : σ.stack[p]? with
    | none => simp [conc_none ps σ]
    | some e =>
      cases e with
      | lit n =>
        have hset : σ.stack.set p (.lit n) = σ.stack := by
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hp
          rw [← heq]; exact List.set_getElem_self hlt
        simp [litOf, hset, conc_none ps σ]
      | _ => simp [litOf, conc_none ps σ]

@[simp] theorem SymState.extend_obs (σ : SymState) (ext : List Expr) : (σ.extend ext).obs = σ.obs := rfl

/-- **The stack-extension lemma.** In `exec`, from a symbolic state with the words `ext` below its
stack, the lift gives the same tree, and where the lift from `σ` runs out of fuel the same stop
with `ext` below the stop's stack: provided the deeper stack has room for a word per unit of fuel
(an instruction leaves at most one word more than it found, and the lift checks the 1024-word
limit on the deeper stack). Universal in the code (any `getOp`, `jumpOk`), the configuration and
the state. -/
theorem lift_extend (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (ext : List Expr) :
    ∀ (fuel : Nat) (σ : SymState), σ.stack.length + ext.length + fuel ≤ 1024 →
      ExtR ext (lift cfg getOp jumpOk none fuel σ) (lift cfg getOp jumpOk none fuel (σ.extend ext)) := by
  intro fuel
  induction fuel with
  | zero => intro σ _ _; rfl
  | succ fuel ih =>
    intro σ hroom
    simp only [lift, SymState.extend_pc]
    cases hop : getOp σ.pc with
    | none => rfl
    | some o =>
      rcases o with l | n | j
      · simp only [conc_none]
        cases hh : haltStep σ l with
        | ok t => rw [haltStep_extend ext hh]; rfl
        | error e => exact ExtR.of_why (haltStep_why hh) _ _
      · cases n with
        | plain op =>
          simp only [conc_none]
          cases hp : plainStep cfg none σ op with
          | ok r =>
            obtain ⟨node, σ'⟩ := r
            obtain ⟨hd, hl⟩ := plainStep_extend ext hp (by omega)
            simp only [hd, SymState.extend_obs]
            exact ExtR.andThen rfl (ih _ (by omega))
          | error e => exact ExtR.of_why (plainStep_why hp) _ _
        | push bs le =>
          simp only
          split
          · intro hf; simp [SymState.stuck] at hf
          · split
            · rename_i hlt
              rw [if_pos (by simp; omega)]
              exact ExtR.andThen rfl (ih _ (by simp; omega))
            · intro hf; simp [SymState.stuck] at hf
        | message x =>
          simp only
          cases hx : callArity x with
          | some m =>
            simp only [conc_none]
            cases hp : callStep none σ x m with
            | ok r =>
              obtain ⟨node, σ'⟩ := r
              obtain ⟨hd, hl⟩ := callStep_extend ext hp
              simp only [hd, SymState.extend_obs]
              exact ExtR.andThen rfl (ih _ (by omega))
            | error e => exact ExtR.of_why (callStep_why hp) _ _
          | none =>
            simp only
            cases hy : createArity x with
            | none => intro hf; simp [SymState.stuck] at hf
            | some m =>
              simp only [conc_none]
              cases hp : createStep σ x m with
              | ok r =>
                obtain ⟨node, σ'⟩ := r
                obtain ⟨hd, hl⟩ := createStep_extend ext hp
                simp only [hd, SymState.extend_obs]
                exact ExtR.andThen rfl (ih _ (by omega))
              | error e => exact ExtR.of_why (createStep_why hp) _ _
        | dupn _ => intro hf; simp [SymState.stuck] at hf
        | swapn _ => intro hf; simp [SymState.stuck] at hf
        | exchange _ => intro hf; simp [SymState.stuck] at hf
      · cases j with
        | jumpdest =>
          simp only [SymState.extend_obs]
          exact ExtR.andThen rfl (ih _ (by simp; omega))
        | jump =>
          simp only [SymState.extend_stack]
          cases hs : σ.stack with
          | nil => intro hf; simp [SymState.stuck] at hf
          | cons dx rest =>
            simp only [List.cons_append, wordAt, Option.map_none]
            split
            · split
              · exact ExtR.andThen rfl (ih _ (by simp [hs] at hroom ⊢; omega))
              · intro hf; simp [SymState.stuck] at hf
            · intro hf; simp [SymState.stuck] at hf
        | jumpi =>
          obtain ⟨pc, stk, mem, msize, store, obs, rd, called⟩ := σ
          simp only [SymState.extend] at hroom hop ⊢
          rcases stk with _ | ⟨dx, _ | ⟨c, rest⟩⟩
          · intro hf; simp [SymState.stuck] at hf
          · intro hf; simp [SymState.stuck] at hf
          simp only [List.cons_append, wordAt, Option.map_none]
          simp only [List.length_cons] at hroom
          split
          · exact ExtR.andThen rfl (ih _ (by simp; omega))
          · split
            · split
              · exact ExtR.andThen rfl (ih _ (by simp; omega))
              · intro hf; simp [SymState.stuck] at hf
            · intro hf; simp [SymState.stuck] at hf
          · cases dx with
            | lit d =>
              simp only
              split
              · have hA := ExtR.andThen (n := obs) (f := id) (K := lift cfg getOp jumpOk none fuel)
                  (σ' := ⟨d % W, rest, mem, msize, store, obs, rd, called⟩)
                  (σ'' := ⟨d % W, rest ++ ext, mem, msize, store, obs, rd, called⟩) (ext := ext) rfl
                  (ih _ (by simp; omega))
                have hB := ExtR.andThen (n := obs) (f := id) (K := lift cfg getOp jumpOk none fuel)
                  (σ' := ⟨pc + 1, rest, mem, msize, store, obs, rd, called⟩)
                  (σ'' := ⟨pc + 1, rest ++ ext, mem, msize, store, obs, rd, called⟩) (ext := ext) rfl
                  (ih _ (by simp; omega))
                generalize andThen none obs ⟨d % W, rest, mem, msize, store, obs, rd, called⟩
                  (lift cfg getOp jumpOk none fuel) id = A at hA ⊢
                generalize andThen none obs ⟨pc + 1, rest, mem, msize, store, obs, rd, called⟩
                  (lift cfg getOp jumpOk none fuel) id = B at hB ⊢
                generalize andThen none obs ⟨d % W, rest ++ ext, mem, msize, store, obs, rd, called⟩
                  (lift cfg getOp jumpOk none fuel) id = A' at hA ⊢
                generalize andThen none obs ⟨pc + 1, rest ++ ext, mem, msize, store, obs, rd, called⟩
                  (lift cfg getOp jumpOk none fuel) id = B' at hB ⊢
                cases A with
                | error e =>
                  intro hf
                  simp only [ExtR] at hA
                  rw [hA (by simpa [Sym.wrap] using hf)]
                  rfl
                | ok nz =>
                  simp only [ExtR] at hA
                  subst hA
                  cases B with
                  | ok z => simp only [ExtR] at hB; subst hB; rfl
                  | error e =>
                    intro hf
                    simp only [ExtR] at hB
                    rw [hB (by simpa [Sym.wrap] using hf)]
                    rfl
              · intro hf; simp [SymState.stuck] at hf
            | _ => intro hf; simp [SymState.stuck] at hf

end Dreggference.Evm.Sym

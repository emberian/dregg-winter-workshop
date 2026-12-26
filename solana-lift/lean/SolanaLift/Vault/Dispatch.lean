-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CrossingSound
import SolanaLift.Vault.Walk
import SolanaLift.Vault.Emitted
import Dsig.Tooth

/-!
# From the deployed file to a handler

`vault_runs`: when the program in the file ends with success, the instruction's first byte names one of its handlers, and that handler went through, from the memory that the walk of the
accounts left. With `fill_accepts`, `land_accepts` and the others, what is proved of a handler is so of the file.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

section
variable {S : Runtime}

/-- It stores and compares, and no more. -/
def Stm.plain : Stm → Bool
  | .sys .. | .ask .. | .call _ | .raw _ => false
  | .seq a b | .ite _ a b => a.plain && b.plain
  | .unless _ s | .loop s _ => s.plain
  | _ => true

/-- Stores leave the memory laid out as it was. -/
theorem plain_flat {fs : List Stm} : ∀ (n d : Nat) (s : Stm), s.plain = true → ∀ {g g' : GuestMem}, Flat g → s.eval S fs n d g = .ok g' → Flat g'
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, d, s, p, g, g', F, h => by
    have again := plain_flat (fs := fs) n d
    change s.evalWith S fs (Stm.eval S fs n) d g = .ok g' at h
    induction s generalizing g g' with
    | skip => cases h; exact F
    | refuse => cases h
    | sys | ask | call | raw => cases p
    | st w a o v =>
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      exact (store_keeps F h).flat
    | seq a b iha ihb =>
      simp only [Stm.plain, Bool.and_eq_true] at p
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      exact ihb p.2 _ _ (iha p.1 _ _ F h1) h2
    | «unless» t s ih =>
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · cases h; exact F
      · exact ih p _ _ F h
    | ite t a b iha ihb =>
      simp only [Stm.plain, Bool.and_eq_true] at p
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · exact iha p.1 _ _ F h
      · exact ihb p.2 _ _ F h
    | loop s t ih =>
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := ih p _ _ F h1
      split at h2
      · cases h2
      · exact again (.loop s t) p k h2
      · cases h2; exact k

/-- A list of tests leaves the memory. -/
theorem need_same {fs : List Stm} {n d r : Nat} : ∀ {ts : List Test} {g g' : GuestMem}, (need r ts).eval S fs (n + 1) d g = .ok g' → g' = g
  | [], _, _, h => by cases h
  | _ :: _, _, _, h => by
    rcases unless_ok h with ⟨-, e⟩ | ⟨-, h⟩
    · exact e
    · exact need_same h

/-- The entries after the one of the tag do nothing, as long as the tag is there. -/
theorem passed {fs : List Stm} {n d first : Nat} {tag : UInt64} : ∀ (l : List (Nat × Stm)) (k : Nat), (∀ x ∈ l, tag ≠ .ofNat x.1) → ∀ (ts : List Test) {g g' : GuestMem}, (at_ tagAt).val g = some tag →
    (Stm.all ((l.zipIdx k).map (fun ((op, _), i) => Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++ [need 8 ts])).eval S fs (n + 1) d g = .ok g' → g' = g
  | [], _, _, _, _, _, _, h => need_same h
  | (op, s) :: l, k, no, ts, g, g', t, h => by
    have cut : ∃ m, (Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + k))).eval S fs (n + 1) d g = .ok m ∧
        (Stm.all ((l.zipIdx (k + 1)).map (fun ((op, _), i) => Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++ [need 8 ts])).eval S fs (n + 1) d m = .ok g' := by
      cases l with
      | nil => exact Res.bind_ok h
      | cons x l => exact Res.bind_ok h
    obtain ⟨m, h1, h2⟩ := cut
    have e : m = g := by
      rcases unless_ok h1 with ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · obtain ⟨x, p1, p2⟩ := ne_false e
        rw [t] at p1; cases p1; cases p2
        exact absurd rfl (no _ List.mem_cons_self)
    subst e
    exact passed l (k + 1) (fun x hx => no x (List.mem_cons_of_mem _ hx)) ts t h2

/-- The entries of the table, tried one after another: the one of the tag is called, and before it nothing is written. -/
theorem dispatch {fs : List Stm} {n d first : Nat} (hd : d < 63) {tag : UInt64} : ∀ (l : List (Nat × Stm)) (k : Nat), (∀ (j : Nat) (x : Nat × Stm), l[j]? = some x → fs[first + (k + j)]? = some x.2 ∧ x.1 < 256) →
    (l.map (·.1)).Nodup → (∀ x ∈ l, x.1 < 256) → ∀ (ts : List Test) {g g' : GuestMem}, (at_ tagAt).val g = some tag →
    (Stm.all ((l.zipIdx k).map (fun ((op, _), i) => Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++ [need 8 ts])).eval S fs (n + 1) d g = .ok g' →
    (∀ x ∈ l, tag ≠ .ofNat x.1) ∨ ∃ x ∈ l, tag = .ofNat x.1 ∧ ∃ m, x.2.eval S fs n (d + 1) g = .ok m ∧ ((at_ tagAt).val m = some tag → g' = m)
  | [], _, _, _, _, _, _, _, _, _ => .inl fun _ h => by cases h
  | (op, s) :: l, k, at_', nd, sm, ts, g, g', ht, h => by
    have cut : ∃ m, (Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + k))).eval S fs (n + 1) d g = .ok m ∧
        (Stm.all ((l.zipIdx (k + 1)).map (fun ((op, _), i) => Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++ [need 8 ts])).eval S fs (n + 1) d m = .ok g' := by
      cases l with
      | nil => exact Res.bind_ok h
      | cons x l => exact Res.bind_ok h
    obtain ⟨m, h1, h2⟩ := cut
    have tv : (Kit.ne (at_ tagAt) (lit op)).val g = some (tag != .ofNat op) := by
      show ((at_ tagAt).val g).bind (fun a => some (evalJcc64 .ne a (.ofNat op))) = _
      rw [ht]; rfl
    change (match (Kit.ne (at_ tagAt) (lit op)).val g with
      | none => Res.no | some true => .ok g | some false => (Stm.call (first + k)).evalWith S fs (Stm.eval S fs n) d g) = .ok m at h1
    rw [tv] at h1
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases c : tag = .ofNat op
    · have : (tag != .ofNat op) = false := by simp [c]
      rw [this] at h1
      refine .inr ⟨_, List.mem_cons_self, c, ?_⟩
      simp only [Stm.evalWith, hd, ite_true] at h1
      rw [show fs[first + k]? = some s from (at_' 0 _ rfl).1] at h1
      refine ⟨m, h1, fun t => passed l (k + 1) (fun x hx e => nd.1 ?_) ts t h2⟩
      have a := sm (op, s) List.mem_cons_self; have b := sm x (List.mem_cons_of_mem _ hx)
      have e := congrArg UInt64.toNat (c.symm.trans e)
      rw [lit_toNat (by simp only at a; omega), lit_toNat (by omega)] at e
      exact e ▸ List.mem_map_of_mem hx
    · have : (tag != .ofNat op) = true := by simpa using c
      rw [this] at h1; cases h1
      rcases dispatch hd l (k + 1) (fun j x hx => by
        have := at_' (j + 1) x (by simpa using hx)
        rwa [show k + (j + 1) = k + 1 + j by omega] at this) nd.2 (fun x hx => sm x (List.mem_cons_of_mem _ hx)) ts ht h2 with a | ⟨x, hx, e, r⟩
      · exact .inl fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ c) (a x)
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e, r⟩

/-- The entry of a program with the table `hs`, whose handlers are its functions from number `first` on. -/
def mainOf (hs : List (Nat × Stm)) (first : Nat) : Stm := .all <| [accounts, must 7 (Kit.ne ixl 0), put tagAt (w1 ixd)] ++
  (hs.zipIdx.map fun ((op, _), i) => .unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++
  [need 8 (hs.map fun (op, _) => Kit.eq (at_ tagAt) (lit op))]

theorem all_cut {fs : List Stm} {n d : Nat} {a : Stm} {g g' : GuestMem} : ∀ {l : List Stm}, l ≠ [] → (Stm.all (a :: l)).eval S fs (n + 1) d g = .ok g' → ∃ m, a.eval S fs (n + 1) d g = .ok m ∧ (Stm.all l).eval S fs (n + 1) d m = .ok g'
  | [], h, _ => absurd rfl h
  | _ :: _, _, h => Res.bind_ok h

/-- What such an entry means: its handlers, by the instruction's first byte. `m0` is the memory after the walk of the accounts. -/
theorem table_runs {fs : List Stm} {hs : List (Nat × Stm)} {first : Nat} (places : ∀ (j : Nat) (x : Nat × Stm), hs[j]? = some x → fs[first + (0 + j)]? = some x.2) (nd : (hs.map (·.1)).Nodup)
    (small : ∀ x ∈ hs, x.1 < 256) {n : Nat} {g g' : GuestMem} (F : Flat g) (h : (mainOf hs first).eval S fs (n + 1) 0 g = .ok g') :
  ∃ m0 m1 tag, Flat m1 ∧ accounts.eval S fs (n + 1) 0 g = .ok m0 ∧ (w1 ixd).val m0 = some tag ∧ Keeps [(tagAt, 8)] m0 m1 ∧ (at_ tagAt).val m1 = some tag ∧
      ∃ x ∈ hs, tag = .ofNat x.1 ∧ ∃ m, x.2.eval S fs n 1 m1 = .ok m ∧ ((at_ tagAt).val m = some tag → g' = m) := by
  obtain ⟨m0, h1, h2⟩ := Res.bind_ok (show (accounts.eval S fs (n + 1) 0 g).bind (fun g => (Stm.all _).eval S fs (n + 1) 0 g) = .ok g' from h)
  obtain ⟨m0', h3, h4⟩ := Res.bind_ok (show ((must 7 (Kit.ne ixl 0)).eval S fs (n + 1) 0 m0).bind (fun g => (Stm.all _).eval S fs (n + 1) 0 g) = .ok g' from h2)
  have e0 : m0' = m0 := by
    have k := must_held h3
    change (match (Kit.ne ixl 0).val m0 with | none => Res.no | some true => .ok m0 | some false => .no) = _ at h3
    rw [k] at h3; cases h3; rfl
  subst e0
  obtain ⟨m1, h5, h6⟩ := all_cut (a := put tagAt (w1 ixd)) (l := (hs.zipIdx.map fun ((op, _), i) => .unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++ [need 8 (hs.map fun (op, _) => Kit.eq (at_ tagAt) (lit op))])
    (by simp) h4
  have t0 : tagAt = 12884903064 := rfl
  have tn : (UInt64.ofNat tagAt).toNat = tagAt := lit_toNat (by omega)
  obtain ⟨tag, e1, e2, k⟩ := put_ok (plain_flat _ _ accounts (by decide +kernel) F h1) h5
  rw [show off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at e2 k
  rw [tn] at k
  have ht : (at_ tagAt).val m1 = some tag := by
    show m1.load .b8 (.ofNat tagAt + off (.ofNat 0)) = _
    rw [show off (.ofNat 0) = 0 from by decide, UInt64.add_zero]; exact e2
  refine ⟨m0', m1, tag, k.flat, h1, e1, k, ht, ?_⟩
  rcases dispatch (by decide) hs 0 (fun j x hx => ⟨places j x hx, small x (List.mem_of_getElem? hx)⟩) nd small _ ht h6 with a | a
  · -- None is its: the last check says no.
    exfalso
    have last : ∀ (l : List Stm) (r : Stm) {u u' : GuestMem}, (Stm.all (l ++ [r])).eval S fs (n + 1) 0 u = .ok u' → (∀ s ∈ l, ∀ v v', (at_ tagAt).val v = some tag → s.eval S fs (n + 1) 0 v = .ok v' → v' = v) →
        (at_ tagAt).val u = some tag → r.eval S fs (n + 1) 0 u = .ok u' := by
      intro l r
      induction l with
      | nil => intro u u' h _ _; exact h
      | cons s l ih =>
        intro u u' h q t
        have : ∃ m, s.eval S fs (n + 1) 0 u = .ok m ∧ (Stm.all (l ++ [r])).eval S fs (n + 1) 0 m = .ok u' := by
          cases l with
          | nil => exact Res.bind_ok h
          | cons x l => exact Res.bind_ok h
        obtain ⟨m, a1, a2⟩ := this
        have := q s List.mem_cons_self u m t a1
        subst this
        exact ih a2 (fun s hs => q s (List.mem_cons_of_mem _ hs)) t
    have l := last _ _ h6 (fun s hs v v' t e => by
      obtain ⟨⟨⟨op, b⟩, i⟩, hi, rfl⟩ := List.mem_map.1 hs
      have hm := List.fst_mem_of_mem_zipIdx hi
      have ne : (tag != .ofNat op) = true := by simpa using a _ hm
      have tv : (Kit.ne (at_ tagAt) (lit op)).val v = some (tag != .ofNat op) := by
        show ((at_ tagAt).val v).bind (fun a => some (evalJcc64 .ne a (.ofNat op))) = _
        rw [t]; rfl
      change (match (Kit.ne (at_ tagAt) (lit op)).val v with
        | none => Res.no | some true => .ok v | some false => _) = .ok v' at e
      rw [tv, ne] at e; cases e; rfl) ht
    obtain ⟨t, hm, e⟩ := need_held l
    obtain ⟨⟨op, b⟩, ho, rfl⟩ := List.mem_map.1 hm
    obtain ⟨x, p1, p2⟩ := eq_held e
    rw [ht] at p1; cases p1; cases p2
    exact a _ ho rfl
  · exact a

/-- What `main` means. -/
theorem main_runs {n : Nat} {g g' : GuestMem} (F : Flat g) (h : main.eval S statements (n + 1) 0 g = .ok g') :
  ∃ m0 m1 tag, Flat m1 ∧ accounts.eval S statements (n + 1) 0 g = .ok m0 ∧ (w1 ixd).val m0 = some tag ∧ Keeps [(tagAt, 8)] m0 m1 ∧ (at_ tagAt).val m1 = some tag ∧
      ∃ x ∈ handlers, tag = .ofNat x.1 ∧ ∃ m, x.2.eval S statements n 1 m1 = .ok m ∧ ((at_ tagAt).val m = some tag → g' = m) :=
  table_runs (first := fHandlers) (hs := handlers) (fun j x hx => by
    rw [show statements = [main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions ++ handlers.map (·.2) from rfl,
      List.getElem?_append_right (by show 82 ≤ fHandlers + (0 + j); simp only [fHandlers]; omega), List.getElem?_map,
      show fHandlers + (0 + j) - ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions).length = j from by
        show fHandlers + (0 + j) - 82 = j; simp only [fHandlers]; omega, hx]; rfl) (by decide)
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx)) F h

/-- **A success of the deployed program is a handler's.** `m0` is the memory after the walk of the accounts; the handler starts from it, with the first byte of the data written down. -/
theorem vault_runs {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (V : Entry vm) (F : Flat vm.mem) {k : Nat}
    (e : Accepts out.prog h k vm v) : ∃ n m0 m1 tag, Flat m1 ∧ accounts.eval S statements (n + 1) 0 vm.mem = .ok m0 ∧ (w1 ixd).val m0 = some tag ∧ Keeps [(tagAt, 8)] m0 m1 ∧ (at_ tagAt).val m1 = some tag ∧
      ∃ x ∈ handlers, tag = .ofNat x.1 ∧ ∃ m, x.2.eval S statements n 1 m1 = .ok m ∧ ((at_ tagAt).val m = some tag → v.mem = m) := by
  have r := vault_accepted b hS V e
  cases k with
  | zero => cases r
  | succ n => exact ⟨n, main_runs F r⟩

/-- A handler is known by its number. -/
theorem handler_unique {l : List (Nat × Stm)} (nd : (l.map (·.1)).Nodup) (small : ∀ x ∈ l, x.1 < 256) {x y : Nat × Stm} (hx : x ∈ l) (hy : y ∈ l) (e : UInt64.ofNat x.1 = .ofNat y.1) :
    x = y := by
  have e : x.1 = y.1 := by
    have := congrArg UInt64.toNat e
    have a := small x hx; have b := small y hy
    rw [lit_toNat (by omega), lit_toNat (by omega)] at this
    exact this
  induction l with
  | nil => cases hx
  | cons z l ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    have away : ∀ w ∈ l, w.1 ≠ z.1 := fun w hw q => nd.1 (q ▸ List.mem_map_of_mem hw)
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · exact ex.trans ey.symm
    · exact absurd (e.symm.trans (congrArg Prod.fst ex)) (away _ hy')
    · exact absurd (e.trans (congrArg Prod.fst ey)) (away _ hx')
    · exact ih nd.2 (fun w hw => small w (List.mem_cons_of_mem _ hw)) hx' hy'

theorem handler_is {x y : Nat × Stm} (hx : x ∈ handlers) (hy : y ∈ handlers) (e : UInt64.ofNat x.1 = .ofNat y.1) : x = y :=
  handler_unique (by decide) (fun x hx => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx)) hx hy e

/-- **What a handler starts from.** The accounts are at `A` with `L` bytes each, the instruction's data at `D`, the program's address after them; all of it as the runtime wrote it, for only words
of the heap are written before. -/
structure Began (g0 g : GuestMem) (c : Nat) (A L : Nat → Nat) (D l : Nat) : Prop where
  flat : Flat g
  walked : Walked g c A L D l
  kept : Keeps own_ g0 g

/-- The data pointer and length are those of the actual account walk. Its first byte,
read from the original input, selects a handler and is the word at dispatch. -/
structure InputOpcode (S : Runtime) (g0 m : GuestMem) (D l : Nat) : Prop where
  walk : ∃ n m0, accounts.eval S statements (n + 1) 0 g0 = .ok m0 ∧
    wd m0 dataAt = some (.ofNat D) ∧ wd m0 lenAt = some (.ofNat l) ∧
    (w1 ixd).val m0 = g0.load .b1 (.ofNat D) ∧ Keeps [(tagAt, 8)] m0 m
  nonempty : 0 < l
  tag : (at_ tagAt).val m = g0.load .b1 (.ofNat D)
  listed : ∃ x ∈ handlers, g0.load .b1 (.ofNat D) = some (.ofNat x.1)

/-- A FILL input cannot be paired with a heap that selects EXPIRE. -/
#tooth tooth_fill_as_expire : ∀ {g0 m : GuestMem} {D l : Nat},
    g0.load .b1 (.ofNat D) = some (.ofNat OrderFill.opFill) →
    (at_ tagAt).val m = some (.ofNat OrderFill.opExpire) → ¬ InputOpcode S g0 m D l := by
  intro g0 m D l fill expire op
  exact absurd (expire.symm.trans (op.tag.trans fill)) (by decide)

/-- The length check after the account walk rules out reading the first byte of
the program address as an opcode for an empty instruction. -/
theorem main_has_data {n c D l : Nat} {A L : Nat → Nat} {g g' m : GuestMem}
    (h : main.eval S statements (n + 1) 0 g = .ok g')
    (walk : accounts.eval S statements (n + 1) 0 g = .ok m) (w : Walked m c A L D l) : 0 < l := by
  obtain ⟨m0, h0, rest⟩ := Res.bind_ok (show (accounts.eval S statements (n + 1) 0 g).bind
    (fun u => (Stm.all _).eval S statements (n + 1) 0 u) = .ok g' from h)
  rw [walk] at h0
  cases h0
  obtain ⟨_, test, -⟩ := Res.bind_ok (show ((must 7 (Kit.ne ixl 0)).eval S statements (n + 1) 0 m).bind
    (fun u => (Stm.all _).eval S statements (n + 1) 0 u) = .ok g' from rest)
  obtain ⟨x, y, hx, hy, ne⟩ := ne_held (must_held test)
  rw [ixl, at_val, w.long] at hx
  cases hx
  cases hy
  exact Nat.pos_of_ne_zero fun e => ne (by rw [e])

/-- A success of the deployed program is a handler's, from the accounts that the runtime gave it. Nothing is asked of its input. -/
theorem vault_began {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (V : Entry vm) (F : Flat vm.mem) {k : Nat}
    (e : Accepts out.prog h k vm v) : ∃ n m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      ∃ x ∈ handlers, vm.mem.load .b1 (.ofNat D) = some (.ofNat x.1) ∧ ∃ m', x.2.eval S statements n 1 m = .ok m' ∧ ((at_ tagAt).val m' = some (.ofNat x.1) → v.mem = m') := by
  have run := vault_accepted b hS V e
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by cases k with
    | zero => cases run
    | succ n => exact ⟨n, rfl⟩
  obtain ⟨m0, m1, tag, F1, h0, read, K1, t, x, hx, rfl, r⟩ := main_runs F run
  obtain ⟨c, A, L, D, l, K0, w⟩ := walked F h0
  have t0 : tagAt = heap + 1176 := rfl
  have byte : (w1 ixd).val m0 = vm.mem.load .b1 (.ofNat D) := by
    rw [w1, ixd, ld_at w.data, off_zero, UInt64.add_zero]
    have := w.high
    have := w.low
    exact K0.load F (by
      rw [lit_toNat (by omega)]
      intro y hy
      cases List.mem_singleton.1 hy
      right
      simp only [heap, input] at *
      omega)
  have first := byte.symm.trans read
  have opIn : InputOpcode S vm.mem m1 D l :=
    ⟨⟨n, m0, h0, w.data, w.long, byte, K1⟩, main_has_data run h0 w, t.trans first.symm, x, hx, first⟩
  refine ⟨n, m1, c, A, L, D, l, ⟨F1, w.keeps K0.flat K1 ?_, K0.trans (K1.widen ?_)⟩, opIn, x, hx, first, r⟩
  · intro x hx; cases List.mem_singleton.1 hx; simp only [t0, heap, input]; omega
  · intro x hx; cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩

/-- The handler selected by the original input byte went through, and its memory is
the final memory whenever it leaves the opcode word unchanged. -/
theorem vault_ran {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (V : Entry vm) (F : Flat vm.mem) {k : Nat}
    (e : Accepts out.prog h k vm v) : ∃ m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      ∀ op s, (op, s) ∈ handlers → vm.mem.load .b1 (.ofNat D) = some (.ofNat op) →
      ∃ n m', s.eval S statements (n + 1) 1 m = .ok m' ∧ ((at_ tagAt).val m' = some (.ofNat op) → v.mem = m') := by
  obtain ⟨n, m, c, A, L, D, l, B, opIn, x, hx, t, m', r, fin⟩ := vault_began b hS V F e
  refine ⟨m, c, A, L, D, l, B, opIn, fun op s hs t' => ?_⟩
  have : x = (op, s) := handler_is hx hs (Option.some.inj (t.symm.trans t'))
  subst this
  cases n with
  | zero => cases r
  | succ n => exact ⟨n, m', r, fin⟩

/-- The count of the accounts, where a handler asks it. -/
theorem counted {fs : List Stm} {n d : Nat} (T : Tidy S) {s : Stm} (q : s.quiet = true) {g0 g g' : GuestMem} {c D l r N : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l)
    (h : s.eval S fs (n + 1) d g = .ok g') (hN : N < 2 ^ 64) (mem : must r (Kit.eq (at_ countAt) (lit N)) ∈ s.atoms) : c = N := by
  have cc : (UInt64.ofNat countAt).toNat = countAt := lit_toNat (by decide)
  have t := OrderFill.must_given T q B.flat h (t := Kit.eq (at_ countAt) (lit N)) ⟨trivial, fun x e => by
    cases e; rw [off_zero, UInt64.add_zero]; exact .inr (by rw [cc]; decide)⟩ trivial mem
  obtain ⟨x, h1, h2⟩ := eq_held t
  rw [at_val, B.walked.count] at h1; cases h1
  have few := B.walked.few
  have e := congrArg UInt64.toNat (Option.some.inj h2)
  rw [lit_toNat hN, lit_toNat (n := c) (by omega)] at e
  exact e.symm

/-- **The deployed program fills only orders of its own vault, by the deposit they name, in time.** The instruction's data is at `D`, the vault the second account, and the program's address after the
data. -/
theorem vault_fills {K : List UInt8 → Nat → UInt64} (T : Tidy S) (H : Hashes S K) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (V : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) : ∃ m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat OrderFill.opFill) → c = 5 ∧ OrderFill.Filled S K m (.ofNat D) (.ofNat (A 1)) (.ofNat (D + l))) := by
  obtain ⟨m, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS V F e
  refine ⟨m, c, A, L, D, l, B, opIn, fun t => ?_⟩
  obtain ⟨n, m', r, -⟩ := r _ OrderFill.fill (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨u, h1, -⟩ := Res.bind_ok (show (OrderFill.fillChecks.eval S statements (n + 1) 1 m).bind (fun g => (OrderFill.record ++ OrderFill.deposit).eval S statements (n + 1) 1 g) = .ok m' from r)
  have c5 := counted (r := 70) (N := 5) T OrderFill.fillChecks_quiet B h1 (by decide) (by decide +kernel)
  exact ⟨c5, OrderFill.fill_accepts T H B.flat B.walked.data_points (B.walked.acct_points (i := 1) (by omega)) B.walked.prog_points r⟩

/-- **And has only such an order expire whose time is over.** -/
theorem vault_expires {K : List UInt8 → Nat → UInt64} (T : Tidy S) (H : Hashes S K) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (V : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) : ∃ m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat OrderFill.opExpire) → c = 4 ∧ OrderFill.Expired S K m (.ofNat D) (.ofNat (A 1)) (.ofNat (D + l))) := by
  obtain ⟨m, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS V F e
  refine ⟨m, c, A, L, D, l, B, opIn, fun t => ?_⟩
  obtain ⟨n, m', r, -⟩ := r _ OrderFill.expire (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨u, h1, -⟩ := Res.bind_ok (show (OrderFill.expireChecks.eval S statements (n + 1) 1 m).bind (fun g => OrderFill.record.eval S statements (n + 1) 1 g) = .ok m' from r)
  have c4 := counted (r := 70) (N := 4) T OrderFill.expireChecks_quiet B h1 (by decide) (by decide +kernel)
  exact ⟨c4, OrderFill.expire_accepts T H B.flat B.walked.data_points (B.walked.acct_points (i := 1) (by omega)) B.walked.prog_points r⟩

#assert_std_axioms table_runs main_runs vault_runs tooth_fill_as_expire main_has_data vault_began vault_ran vault_fills vault_expires

end
end SolanaLift.Vault

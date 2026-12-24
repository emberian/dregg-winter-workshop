-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Dispatch

/-!
# From a handler that goes through to a run of the file that succeeds

`Dispatch.vault_runs` says of a success of the deployed program which handler ran. `file_takes` is the converse: where the walk of the accounts goes through, the data has a first byte, that byte is a handler's number
and the handler goes through from there, the file ends with success and the memory is the handler's; or the runtime had no units left, which is the one thing not counted here.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g m : GuestMem}

theorem all_cons_goes {s : Stm} {l : List Stm} {r : Stm} (h : s.eval S fs (n + 1) d g = .ok m) : (Stm.all (s :: (l ++ [r]))).eval S fs (n + 1) d g = (Stm.all (l ++ [r])).eval S fs (n + 1) d m := by
  have seq : ∀ a b : Stm, (Stm.seq a b).eval S fs (n + 1) d g = (a.eval S fs (n + 1) d g).bind (b.eval S fs (n + 1) d) := fun _ _ => rfl
  cases l with
  | nil => show (Stm.seq s r).eval S fs (n + 1) d g = _; rw [seq, h]; rfl
  | cons x l => show (Stm.seq s (Stm.all (x :: (l ++ [r])))).eval S fs (n + 1) d g = _; rw [seq, h]; rfl

/-- One of the tests holds, and each has an answer. -/
theorem need_goes {r : Nat} : ∀ {ts : List Test}, (∀ t ∈ ts, ∃ c, t.val g = some c) → (∃ t ∈ ts, t.val g = some true) → (need r ts).eval S fs (n + 1) d g = .ok g
  | [], _, ⟨_, h, _⟩ => by cases h
  | t :: ts, all, ⟨u, hu, e⟩ => by
    show (match t.val g with | none => Res.no | some true => .ok g | some false => (need r ts).eval S fs (n + 1) d g) = _
    obtain ⟨c, hc⟩ := all t List.mem_cons_self
    rw [hc]
    cases c with
    | true => rfl
    | false =>
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [hc] at e; cases e
      · exact need_goes (fun t h => all t (List.mem_cons_of_mem _ h)) ⟨u, hu, e⟩

theorem number_ne {op tag : Nat} (ht : (at_ tagAt).val g = some (.ofNat tag)) (a : op < 256) (b : tag < 256) : (Kit.ne (at_ tagAt) (lit op)).val g = some (decide (tag ≠ op)) := by
  have e : (Kit.ne (at_ tagAt) (lit op)).val g = some ((UInt64.ofNat tag) != .ofNat op) := by
    show ((at_ tagAt).val g).bind (fun a => some (evalJcc64 .ne a (.ofNat op))) = _
    rw [ht]; rfl
  rw [e]
  congr 1
  by_cases h : tag = op
  · subst h; simp
  · have : UInt64.ofNat tag ≠ .ofNat op := fun q => h (by
      have := congrArg UInt64.toNat q
      rwa [lit_toNat (by omega), lit_toNat (by omega)] at this)
    simp [h, this]

/-- The step of `main` for the handler number `i`. -/
def turnOf (x : (Nat × Stm) × Nat) : Stm := .unless (Kit.ne (at_ tagAt) (lit x.1.1)) (.call (fHandlers + x.2))

/-- The last test of `main`: the number is this handler's. -/
def numberIs (x : Nat × Stm) : Test := Kit.eq (at_ tagAt) (lit x.1)

theorem all_three (a b c r : Stm) (l : List Stm) : Stm.all ([a, b, c] ++ l ++ [r]) = .seq a (.seq b (.seq c (.all (l ++ [r])))) := by cases l <;> rfl

seal handlers in
/-- `main`: the walk, two statements, and a step for each handler. -/
theorem main_is : main = .seq accounts (.seq (must 7 (Kit.ne ixl 0)) (.seq (put tagAt (w1 ixd)) (.all (handlers.zipIdx.map turnOf ++ [need 8 (handlers.map numberIs)])))) := by
  have f : (fun x : (Nat × Stm) × Nat => match x with | ((op, _), i) => Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) = turnOf := funext fun ⟨⟨_, _⟩, _⟩ => rfl
  have e : (fun x : Nat × Stm => match x with | (op, _) => Kit.eq (at_ tagAt) (lit op)) = numberIs := funext fun ⟨_, _⟩ => rfl
  rw [← all_three, ← f, ← e]
  rfl

/-- Those whose number is another leave the memory. -/
theorem others_pass {r : Stm} {tag : Nat} (b : tag < 256) (ht : (at_ tagAt).val g = some (.ofNat tag)) : ∀ (l : List ((Nat × Stm) × Nat)), (∀ x ∈ l, x.1.1 < 256 ∧ x.1.1 ≠ tag) →
    (Stm.all (l.map turnOf ++ [r])).eval S fs (n + 1) d g = r.eval S fs (n + 1) d g
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨a, ne⟩ := h x List.mem_cons_self
    have held : (turnOf x).eval S fs (n + 1) d g = .ok g := by
      show (match (Kit.ne (at_ tagAt) (lit x.1.1)).val g with | none => Res.no | some true => .ok g | some false => _) = _
      rw [number_ne ht a b, decide_eq_true (Ne.symm ne)]
    rw [List.map_cons, List.cons_append, all_cons_goes held]
    exact others_pass b ht l fun y hy => h y (List.mem_cons_of_mem _ hy)
end

section
variable {S : Runtime} {g m0 m g' : GuestMem}

/-- **`main` goes through**, where its handler does. `m0` is the memory after the walk of the accounts, and `m` the same with the instruction's number written down. -/
theorem main_goes {x : Nat × Stm} (hx : x ∈ handlers) (walk : ∃ N, ∀ n, N ≤ n → accounts.eval S statements n 0 g = .ok m0) (some_ : (Kit.ne ixl 0).val m0 = some true)
    (noted : ∀ n, (put tagAt (w1 ixd)).eval S statements (n + 1) 0 m0 = .ok m) (tag : (at_ tagAt).val m = some (.ofNat x.1)) (run : ∃ N, ∀ n, N ≤ n → x.2.eval S statements n 1 m = .ok g')
    (kept : (at_ tagAt).val g' = some (.ofNat x.1)) : ∃ n, main.eval S statements n 0 g = .ok g' := by
  obtain ⟨N, walk⟩ := walk
  obtain ⟨M, run⟩ := run
  refine ⟨N + M + 1, ?_⟩
  have small : ∀ y ∈ handlers, y.1 < 256 := fun y hy => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) y hy)
  have once : (handlers.map (·.1)).Nodup := by decide
  -- Where its handler is among them.
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  have at_i : handlers[i]? = some x := by rw [List.getElem?_eq_getElem hi, e]
  have fn : statements[fHandlers + i]? = some x.2 := by
    rw [show statements = [main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions ++ handlers.map (·.2) from rfl,
      List.getElem?_append_right (by show 82 ≤ fHandlers + i; simp only [fHandlers]; omega), List.getElem?_map,
      show fHandlers + i - ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions).length = i from by
        show fHandlers + i - 82 = i; simp only [fHandlers]; omega, at_i]; rfl
  have cut : handlers.zipIdx = (handlers.take i).zipIdx ++ (x, i) :: (handlers.drop (i + 1)).zipIdx (i + 1) := by
    have : handlers = handlers.take i ++ x :: handlers.drop (i + 1) := by
      conv => lhs; rw [← List.take_append_drop i handlers, List.drop_eq_getElem_cons hi, e]
    conv => lhs; rw [this]
    rw [List.zipIdx_append, List.zipIdx_cons, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.zero_add]
  have away : ∀ y ∈ handlers.take i ++ handlers.drop (i + 1), y.1 < 256 ∧ y.1 ≠ x.1 := by
    have nd : ((handlers.take i ++ x :: handlers.drop (i + 1)).map (·.1)).Nodup := by
      have : handlers.take i ++ x :: handlers.drop (i + 1) = handlers := by
        rw [← e, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
      rw [this]; exact once
    intro y hy
    refine ⟨small y ?_, fun q => ?_⟩
    · rcases List.mem_append.1 hy with h | h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · rw [List.map_append, List.map_cons] at nd
      refine (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 nd)).1 ?_
      rw [← q, ← List.map_append]
      exact List.mem_map_of_mem hy
  have ends : (need 8 (handlers.map numberIs)).eval S statements (N + M + 1) 0 g' = .ok g' := by
    refine need_goes (fun t ht => ?_) ⟨numberIs x, List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht
      refine ⟨_, show ((at_ tagAt).val g').bind (fun a => some (evalJcc64 .eq a (.ofNat y.1))) = some _ from by rw [kept]; rfl⟩
    · show ((at_ tagAt).val g').bind (fun a => some (evalJcc64 .eq a (.ofNat x.1))) = _
      rw [kept]; simp [evalJcc64]
  have called : (turnOf (x, i)).eval S statements (N + M + 1) 0 m = .ok g' := by
    have call : (Stm.call (fHandlers + i)).eval S statements (N + M + 1) 0 m = x.2.eval S statements (N + M) 1 m := by
      show (if 0 < 63 then (match statements[fHandlers + i]? with | some b => b.eval S statements (N + M) (0 + 1) m | none => Res.no) else Res.no) = _
      rw [fn]; rfl
    have t : (Kit.ne (at_ tagAt) (lit x.1)).val m = some false := by rw [number_ne tag (small x hx) (small x hx)]; simp
    show (match (Kit.ne (at_ tagAt) (lit x.1)).val m with | none => Res.no | some true => .ok m | some false => (Stm.call (fHandlers + i)).eval S statements (N + M + 1) 0 m) = _
    rw [t]
    show (Stm.call (fHandlers + i)).eval S statements (N + M + 1) 0 m = _
    rw [call]
    exact run _ (by omega)
  have text := main_is
  -- The handlers before it, itself, and those after it.
  generalize need 8 (handlers.map numberIs) = last at ends text
  have turns : (Stm.all (handlers.zipIdx.map turnOf ++ [last])).eval S statements (N + M + 1) 0 m = .ok g' := by
    rw [cut, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    have after : (Stm.all (turnOf (x, i) :: (((handlers.drop (i + 1)).zipIdx (i + 1)).map turnOf ++ [last]))).eval S statements (N + M + 1) 0 m = .ok g' := by
      rw [all_cons_goes called, others_pass (small x hx) kept _ fun y hy => away y.1 (List.mem_append_right _ (List.fst_mem_of_mem_zipIdx hy))]
      exact ends
    have before : ∀ l : List ((Nat × Stm) × Nat), (∀ y ∈ l, y.1.1 < 256 ∧ y.1.1 ≠ x.1) →
        (Stm.all (l.map turnOf ++ (turnOf (x, i) :: (((handlers.drop (i + 1)).zipIdx (i + 1)).map turnOf ++ [last])))).eval S statements (N + M + 1) 0 m = .ok g' := by
      intro l
      induction l with
      | nil => intro _; exact after
      | cons y l ih =>
        intro h
        obtain ⟨a, ne⟩ := h y List.mem_cons_self
        have held : (turnOf y).eval S statements (N + M + 1) 0 m = .ok m := by
          show (match (Kit.ne (at_ tagAt) (lit y.1.1)).val m with | none => Res.no | some true => .ok m | some false => _) = _
          rw [number_ne tag a (small x hx), decide_eq_true (Ne.symm ne)]
        rw [List.map_cons, List.cons_append, ← List.cons_append (a := turnOf (x, i)), ← List.append_assoc, all_cons_goes held, List.append_assoc, List.cons_append]
        exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact before _ fun y hy => away y.1 (List.mem_append_left _ (List.fst_mem_of_mem_zipIdx hy))
  have seq : ∀ (a b : Stm) (u : GuestMem), (Stm.seq a b).eval S statements (N + M + 1) 0 u = (a.eval S statements (N + M + 1) 0 u).bind (b.eval S statements (N + M + 1) 0) := fun _ _ _ => rfl
  have asks : (must 7 (Kit.ne ixl 0)).eval S statements (N + M + 1) 0 m0 = .ok m0 := by
    show (match (Kit.ne ixl 0).val m0 with | none => Res.no | some true => .ok m0 | some false => (Stm.refuse 7).eval S statements (N + M + 1) 0 m0) = _
    rw [some_]
  have bind : ∀ (u : GuestMem) (f : GuestMem → Res), (Res.ok u).bind f = f u := fun _ _ => rfl
  rw [text, seq, walk _ (by omega), bind, seq, asks, bind, seq, noted (N + M), bind]
  exact turns

/-- **The file takes what its handler takes**: it ends with success and with the handler's memory, or for want of units. -/
theorem file_takes {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm : VmState} (V : Entry vm) {x : Nat × Stm} (hx : x ∈ handlers)
    (walk : ∃ N, ∀ n, N ≤ n → accounts.eval S statements n 0 vm.mem = .ok m0) (some_ : (Kit.ne ixl 0).val m0 = some true) (noted : ∀ n, (put tagAt (w1 ixd)).eval S statements (n + 1) 0 m0 = .ok m)
    (tag : (at_ tagAt).val m = some (.ofNat x.1)) (run : ∃ N, ∀ n, N ≤ n → x.2.eval S statements n 1 m = .ok g') (kept : (at_ tagAt).val g' = some (.ofNat x.1)) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts out.prog h k vm v ∧ v.mem = g' :=
  let ⟨_, e⟩ := main_goes hx walk some_ noted tag run kept
  vault_taken b hS V e k
end

#assert_std_axioms main_goes file_takes
end SolanaLift.Vault

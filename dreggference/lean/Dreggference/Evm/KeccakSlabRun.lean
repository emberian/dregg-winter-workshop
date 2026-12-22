-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabBinding

/-!
# The register programs of `KeccakSlabFront`, by weakest precondition over a memory of words

The constraint phases read and write memory only in aligned words. `X` and `S` are the expressions and statements they
are written in; `stmt` gives back the `EvmStmt`, so a function's body is `S.stmt` of a program by `rfl`. `X.ev` and `S.wp`
read them over a memory `Nat → Nat` of words (`view`). `S.sound`: when `S.wp s Q` holds of the memory, running `s.stmt`
under Jaune's semantics from it halts, reverts, or goes on in a memory with `Q`. A call uses the callee's `Spec`; `Valid`
says that the table of specifications is met by the functions below the caller. What remains to prove about a function
is about numbers.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight Dreggference.Evm.KeccakSlab Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.KeccakSlab.Binding (Fin fin_halt fin_rev need_sound)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.P3WideTimes (word word_length)
set_option autoImplicit false

/-! ## Memory as words -/

abbrev Mem := Nat → Nat

/-- Word `i` of the memory: the bytes `32 i .. 32 i + 31`. -/
def view (F : Nat → UInt8) : Mem := fun i => val F (32 * i)

def put (m : Mem) (i v : Nat) : Mem := fun j => if j = i then v else m j

@[simp] theorem put_same (m : Mem) (i v : Nat) : put m i v i = v := ite_eq_left rfl
theorem put_ne (m : Mem) {i j : Nat} (v : Nat) (h : j ≠ i) : put m i v j = m j := ite_eq_right h

/-- `n` words from `i` set to zero. -/
def wipe (m : Mem) (i n : Nat) : Mem := fun j => if i ≤ j ∧ j < i + n then 0 else m j

theorem view_lt (F : Nat → UInt8) (i : Nat) : view F i < 2 ^ 256 := val_lt _ _

theorem view_put (F : Nat → UInt8) (i : Nat) {v : Nat} (hv : v < 2 ^ 256) : view (upd F (32 * i) (word v)) = put (view F) i v := by
  funext j
  unfold view put
  split
  · next h => rw [h, val_word _ _ hv]
  · next h => exact val_upd_apart _ _ (word_length _) (by omega)

theorem view_wipe (F : Nat → UInt8) (i n : Nat) : view (upd F (32 * i) (List.replicate (32 * n) 0)) = wipe (view F) i n := by
  funext j
  unfold view wipe
  split
  · next h =>
    have : rd (upd F (32 * i) (List.replicate (32 * n) 0)) (32 * j) 32 = List.replicate 32 0 := by
      apply List.ext_getElem
      · simp [rd]
      · intro k h1 h2
        have hk : k < 32 := by simpa using h2
        simp only [rd, upd, List.getElem_map, List.getElem_range, List.length_replicate, List.getElem_replicate]
        rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
    show Bytes.toNat _ = 0
    rw [this]; decide
  · next h =>
    exact val_congr fun k h1 h2 => upd_apart _ _ _ (by rw [List.length_replicate]; omega)

/-! ## Expressions -/

inductive X where
  | k (n : Nat)
  /-- Word `i`. -/
  | r (i : Nat)
  /-- The word at a byte address. -/
  | m (a : X)
  | cd (a : X)
  | size
  | isz (a : X)
  | add (a b : X) | sub (a b : X) | mul (a b : X) | lt (a b : X) | gt (a b : X) | eq (a b : X)
  | and (a b : X) | or (a b : X) | xor (a b : X)
  /-- `shl v s = v <<< s`. -/
  | shl (v s : X)
  | shr (v s : X)

def X.stmt : X → EvmStmt
  | k n => pushNat n
  | r i => ld (32 * i)
  | m a => eMload a.stmt
  | cd a => eCalldataLoad a.stmt
  | size => eCalldataSize
  | isz a => eIsZero a.stmt
  | add a b => eAdd a.stmt b.stmt
  | sub a b => eSub a.stmt b.stmt
  | mul a b => eMul a.stmt b.stmt
  | lt a b => eLt a.stmt b.stmt
  | gt a b => eGt a.stmt b.stmt
  | eq a b => eEq a.stmt b.stmt
  | and a b => eAnd a.stmt b.stmt
  | or a b => eOr a.stmt b.stmt
  | xor a b => eXor a.stmt b.stmt
  | shl v s => eShl v.stmt s.stmt
  | shr v s => eShr v.stmt s.stmt

section
variable (data : Bytes)

/-- The word an expression pushes. -/
def X.ev (μ : Mem) : X → Nat
  | k n => n % 2 ^ 256
  | r i => μ i
  | m a => μ (a.ev μ / 32)
  | cd a => Binding.wordAt' data (a.ev μ)
  | size => data.length % 2 ^ 256
  | isz a => if a.ev μ = 0 then 1 else 0
  | add a b => (a.ev μ + b.ev μ) % 2 ^ 256
  | sub a b => (2 ^ 256 + a.ev μ - b.ev μ) % 2 ^ 256
  | mul a b => (a.ev μ * b.ev μ) % 2 ^ 256
  | lt a b => if a.ev μ < b.ev μ then 1 else 0
  | gt a b => if b.ev μ < a.ev μ then 1 else 0
  | eq a b => if a.ev μ = b.ev μ then 1 else 0
  | and a b => a.ev μ &&& b.ev μ
  | or a b => a.ev μ ||| b.ev μ
  | xor a b => a.ev μ ^^^ b.ev μ
  | shl v s => (v.ev μ <<< s.ev μ) % 2 ^ 256
  | shr v s => v.ev μ >>> s.ev μ

/-- Its loads are aligned. -/
def X.ok (μ : Mem) : X → Prop
  | k _ | size => True
  | r i => i < 2 ^ 64
  | m a => a.ok μ ∧ a.ev data μ % 32 = 0
  | cd a | isz a => a.ok μ
  | add a b | sub a b | mul a b | lt a b | gt a b | eq a b | and a b | or a b | xor a b | shl a b | shr a b => a.ok μ ∧ b.ok μ

theorem X.ev_lt {μ : Mem} (hμ : ∀ i, μ i < 2 ^ 256) : ∀ x : X, x.ev data μ < 2 ^ 256
  | k _ | size | add _ _ | sub _ _ | mul _ _ | shl _ _ => Nat.mod_lt _ (by decide)
  | r i => hμ i
  | m a => hμ _
  | cd a => Binding.wordAt_lt _ _
  | isz _ | lt _ _ | gt _ _ | eq _ _ => by unfold X.ev; split <;> decide
  | and a b => Nat.lt_of_le_of_lt Nat.and_le_left (a.ev_lt hμ)
  | or a b => Nat.or_lt_two_pow (a.ev_lt hμ) (b.ev_lt hμ)
  | xor a b => Nat.xor_lt_two_pow (a.ev_lt hμ) (b.ev_lt hμ)
  | shr a b => Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (a.ev_lt hμ)

theorem bin_run {op : UInt8} {a b : EvmStmt} {F : Nat → UInt8} {x y v : Nat} {st : List Nat} (ha : ∀ st, prun data a (F, st) = some (F, x :: st))
    (hb : ∀ st, prun data b (F, st) = some (F, y :: st)) (h : prun data (.prim (.coreOp op)) (F, x :: y :: st) = some (F, v :: st)) :
    prun data (binOp op a b) (F, st) = some (F, v :: st) := by
  show (prun data b (F, st)).bind (fun σ => (prun data a σ).bind _) = _
  rw [hb]; show (prun data a (F, y :: st)).bind _ = _; rw [ha]; exact h

theorem un_run {op : UInt8} {a : EvmStmt} {F : Nat → UInt8} {x v : Nat} {st : List Nat} (ha : ∀ st, prun data a (F, st) = some (F, x :: st))
    (h : prun data (.prim (.coreOp op)) (F, x :: st) = some (F, v :: st)) : prun data (unOp op a) (F, st) = some (F, v :: st) := by
  show (prun data a (F, st)).bind _ = _; rw [ha]; exact h

/-- Expressions are straight-line code that pushes `X.ev`. -/
theorem X.run {F : Nat → UInt8} : ∀ (x : X), x.ok data (view F) → ∀ st, prun data x.stmt (F, st) = some (F, x.ev data (view F) :: st)
  | k n, _, st => prun_pushNat data n F st
  | r i, h, st => un_run data (fun st => prun_pushNat data (32 * i) F st) (by
      show some (F, val F (32 * i % 2 ^ 256) :: st) = _
      have h : i < 2 ^ 64 := h
      rw [Nat.mod_eq_of_lt (by omega)]; rfl)
  | m a, h, st => un_run data (a.run h.1) (by
      show some (F, val F (a.ev data (view F)) :: st) = some (F, val F (32 * (a.ev data (view F) / 32)) :: st)
      have := h.2; rw [show 32 * (a.ev data (view F) / 32) = a.ev data (view F) by omega])
  | cd a, h, st => un_run data (a.run h) rfl
  | size, _, st => rfl
  | isz a, h, st => un_run data (a.run h) rfl
  | add a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | sub a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | mul a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | lt a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | gt a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | eq a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | and a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | or a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | xor a b, h, st => bin_run data (a.run h.1) (b.run h.2) rfl
  | shl v s, h, st => by
    show (prun data v.stmt (F, st)).bind (fun σ => (prun data s.stmt σ).bind _) = _
    rw [v.run h.1]; show (prun data s.stmt (F, _ :: st)).bind _ = _; rw [s.run h.2]; rfl
  | shr v s, h, st => by
    show (prun data v.stmt (F, st)).bind (fun σ => (prun data s.stmt σ).bind _) = _
    rw [v.run h.1]; show (prun data s.stmt (F, _ :: st)).bind _ = _; rw [s.run h.2]; rfl

end

/-! ## Statements -/

inductive S where
  | skip
  | seq (a b : S)
  /-- Word `i` becomes `v`. -/
  | set (i : Nat) (v : X)
  /-- The word at a byte address becomes `v`. -/
  | store (a v : X)
  | ite (c : X) (a b : S)
  | loop (c : X) (b : S)
  | call (i : Nat)
  /-- Go on when `c` is not zero, else revert with the code. -/
  | need (c : X) (code : Nat)
  /-- `n` words at the byte address in word `i` become zero. -/
  | zero (i n : Nat)
  /-- Straight-line stack code that acts on the memory as `g`. -/
  | raw (s : EvmStmt) (g : Mem → Mem)

def S.stmt : S → EvmStmt
  | skip => .skip
  | seq a b => .seq a.stmt b.stmt
  | set i v => sw (32 * i) v.stmt
  | store a v => mstore a.stmt v.stmt
  | ite c a b => .seq c.stmt (.ifNz a.stmt b.stmt)
  | loop c b => .whileNz c.stmt b.stmt
  | call i => .callFn i
  | need c code => needF c.stmt code
  | zero i n => zeroWords (32 * i) n
  | raw s _ => s

def S.block : List S → S
  | [] => .skip
  | [s] => s
  | s :: l => .seq s (S.block l)

/-- What a function does to the memory it is called with, when `pre` holds of it. -/
structure Spec where
  pre : Mem → Prop := fun _ => True
  post : Mem → Mem → Prop

section
variable (data : Bytes) (Γ : Nat → Option Spec) (rank : Nat)

/-- **Weakest precondition.** A loop is given an invariant. -/
def S.wp : S → (Mem → Prop) → Mem → Prop
  | skip, Q, μ => Q μ
  | seq a b, Q, μ => a.wp (b.wp Q) μ
  | set i v, Q, μ => i < 2 ^ 64 ∧ v.ok data μ ∧ Q (put μ i (v.ev data μ))
  | store a v, Q, μ => a.ok data μ ∧ v.ok data μ ∧ a.ev data μ % 32 = 0 ∧ Q (put μ (a.ev data μ / 32) (v.ev data μ))
  | ite c a b, Q, μ => c.ok data μ ∧ (c.ev data μ ≠ 0 → a.wp Q μ) ∧ (c.ev data μ = 0 → b.wp Q μ)
  | loop c b, Q, μ => ∃ I : Mem → Prop, I μ ∧ ∀ ν, (∀ i, ν i < 2 ^ 256) → I ν → c.ok data ν ∧ (c.ev data ν ≠ 0 → b.wp I ν) ∧ (c.ev data ν = 0 → Q ν)
  | call i, Q, μ => ∃ sp, Γ i = some sp ∧ sp.pre μ ∧ ∀ ν, (∀ i, ν i < 2 ^ 256) → sp.post μ ν → Q ν
  | need c code, Q, μ => fnReject < rank ∧ code < 2 ^ 256 ∧ c.ok data μ ∧ (c.ev data μ ≠ 0 → Q μ)
  | zero i n, Q, μ => i < 2 ^ 64 ∧ n < 2 ^ 64 ∧ μ i % 32 = 0 ∧ Q (wipe μ (μ i / 32) n)
  | raw s g, Q, μ => (∀ F : Nat → UInt8, ∃ G, prun data s (F, []) = some (G, []) ∧ view G = g (view F)) ∧ Q (g μ)

theorem S.wp_mono : ∀ (s : S) {Q Q' : Mem → Prop} {μ : Mem}, (∀ ν, Q ν → Q' ν) → s.wp data Γ rank Q μ → s.wp data Γ rank Q' μ
  | skip, _, _, _, h, p => h _ p
  | seq a b, _, _, _, h, p => a.wp_mono (fun _ q => b.wp_mono h q) p
  | set _ _, _, _, _, h, p => ⟨p.1, p.2.1, h _ p.2.2⟩
  | store _ _, _, _, _, h, p => ⟨p.1, p.2.1, p.2.2.1, h _ p.2.2.2⟩
  | ite _ a b, _, _, _, h, p => ⟨p.1, fun c => a.wp_mono h (p.2.1 c), fun c => b.wp_mono h (p.2.2 c)⟩
  | loop _ _, _, _, _, h, ⟨I, i, p⟩ => ⟨I, i, fun ν hν q => ⟨(p ν hν q).1, (p ν hν q).2.1, fun c => h _ ((p ν hν q).2.2 c)⟩⟩
  | call _, _, _, _, h, ⟨sp, e, pr, p⟩ => ⟨sp, e, pr, fun ν hν q => h _ (p ν hν q)⟩
  | need _ _, _, _, _, h, p => ⟨p.1, p.2.1, p.2.2.1, fun c => h _ (p.2.2.2 c)⟩
  | zero _ _, _, _, _, h, p => ⟨p.1, p.2.1, p.2.2.1, h _ p.2.2.2⟩
  | raw _ _, _, _, _, h, p => ⟨p.1, h _ p.2⟩
end

/-! ## Soundness -/

section
variable {fns : Array EvmFn} {ctx : CallContext} {w : World} {C : Prop} {Γ : Nat → Option Spec} {rank : Nat}

/-- Running `s` from a memory with view `μ` halts, reverts, or goes on in one with `Q`. -/
def Does (fns : Array EvmFn) (ctx : CallContext) (w : World) (C : Prop) (rank : Nat) (μ : Mem) (s : EvmStmt) (Q : Mem → Prop) : Prop :=
  ∀ (hidden : Nat) (F : Nat → UInt8), view F = μ → EvmHoare fns ctx rank hidden (Line w F []) (fun t => ∃ G, Q (view G) ∧ Line w G [] t) (Fin C) s

/-- The specifications hold of the functions, all below `rank`. -/
def Valid (fns : Array EvmFn) (ctx : CallContext) (w : World) (C : Prop) (rank : Nat) (Γ : Nat → Option Spec) : Prop :=
  ∀ i sp, Γ i = some sp → i < rank ∧ ∃ fn, fns[i]? = some fn ∧ ∀ μ, sp.pre μ → Does fns ctx w C i μ fn.body (sp.post μ)

theorem takeD_nil : ∀ n : Nat, List.takeD n ([] : List UInt8) 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [List.takeD, takeD_nil n, List.replicate_succ]

theorem fin_error (e : Fault) : Fin C (.error e) := trivial

theorem straight {hidden : Nat} {F : Nat → UInt8} {G : Nat → UInt8} {s : EvmStmt} {Q : Mem → Prop} (h : prun ctx.calldata s (F, []) = some (G, [])) (q : Q (view G)) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun t => ∃ G, Q (view G) ∧ Line w G [] t) (Fin C) s :=
  hoare_weaken (fun _ h => h) (fun _ ht => ⟨G, q, ht⟩) (fun _ h => h) (prun_sound fin_halt s h)

theorem store_run {data : Bytes} {a v : EvmStmt} {F : Nat → UInt8} {x y : Nat} (ha : ∀ st, prun data a (F, st) = some (F, x :: st))
    (hv : ∀ st, prun data v (F, st) = some (F, y :: st)) : prun data (mstore a v) (F, []) = some (upd F x (word y), []) := by
  show (prun data v (F, [])).bind (fun σ => (prun data a σ).bind _) = _
  rw [hv]; show (prun data a (F, [y])).bind _ = _; rw [ha]; rfl

theorem stable_mem (Q : Mem → Prop) : Stable (fun t => ∃ G, Q (view G) ∧ Line w G [] t) :=
  fun s t ⟨G, q, h⟩ k e => ⟨G, q, line_stable w G [] s t h k e⟩

/-- **`wp` is sound.** -/
theorem S.sound (hv : Valid fns ctx w C rank Γ) (hrej : fns[fnReject]? = some fReject) (hl : ctx.calldata.length < 2 ^ 256) : ∀ (s : S) {Q : Mem → Prop} {μ : Mem},
    s.wp ctx.calldata Γ rank Q μ → Does fns ctx w C rank μ s.stmt Q
  | skip, _, _, p, _, F, e => hoare_skip fun _ h => ⟨F, e ▸ p, h⟩
  | seq a b, _, _, p, hidden, F, e => by
    refine hoare_seq (a.sound hv hrej hl p hidden F e) ?_
    refine P3OrdinaryRun.hoare_ex fun G => fun t ⟨q, ht⟩ => ?_
    exact b.sound hv hrej hl q hidden G rfl t ht
  | set i v, _, μ, ⟨h1, h2, q⟩, hidden, F, e => by
    subst e
    refine straight (store_run (fun st => prun_pushNat _ _ _ _) (v.run ctx.calldata h2)) ?_
    rw [Nat.mod_eq_of_lt (by omega), view_put _ _ (v.ev_lt _ (view_lt F))]; exact q
  | store a v, _, μ, ⟨h1, h2, h3, q⟩, hidden, F, e => by
    subst e
    refine straight (store_run (a.run ctx.calldata h1) (v.run ctx.calldata h2)) ?_
    rw [show a.ev ctx.calldata (view F) = 32 * (a.ev ctx.calldata (view F) / 32) by omega, view_put _ _ (v.ev_lt _ (view_lt F))]; exact q
  | ite c a b, Q, μ, ⟨h1, h2, h3⟩, hidden, F, e => by
    subst e
    refine hoare_seq (prun_sound fin_halt _ (c.run ctx.calldata h1 [])) ?_
    refine hoare_weaken (P := Branch (fun t => c.ev ctx.calldata (view F) ≠ 0 ∧ Line w F [] t) (fun t => c.ev ctx.calldata (view F) = 0 ∧ Line w F [] t))
      (fun s hs => P3WideRead.branch_st (fun hc t ht => ⟨hc, ht⟩) (fun hc t ht => ⟨hc, ht⟩) hs) (fun _ h => h) (fun _ h => h)
      (hoare_if fin_halt (stable_mem Q) (fun t ⟨hc, ht⟩ => a.sound hv hrej hl (h2 hc) hidden F rfl t ht) (fun t ⟨hc, ht⟩ => b.sound hv hrej hl (h3 hc) hidden F rfl t ht))
  | loop c b, Q, μ, ⟨I, i, h⟩, hidden, F, e => by
    subst e
    refine hoare_weaken (P := fun t => ∃ G, I (view G) ∧ Line w G [] t) (fun t ht => ⟨F, i, ht⟩) (fun _ h => h) (fun _ h => h) ?_
    refine hoare_while (Ib := fun t => ∃ G, (I (view G) ∧ c.ev ctx.calldata (view G) ≠ 0) ∧ Line w G [] t) fin_halt fin_error (stable_mem I) ?_ ?_
    · refine P3OrdinaryRun.hoare_ex fun G => fun s ⟨q, hs⟩ => ?_
      have hI := h (view G) (view_lt G) q
      have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) (R := Fin C) fin_halt _ (c.run ctx.calldata hI.1 []) s hs
      revert spec
      cases evalStmt fns ctx rank c.stmt hidden s with
      | halt out => exact id
      | cont s' =>
        intro spec
        exact P3OrdinaryRun.branch_of_line (fun hc t ht => ⟨G, ⟨q, hc⟩, ht⟩) (fun hc t ht => ⟨G, hI.2.2 hc, ht⟩) spec
    · refine P3OrdinaryRun.hoare_ex fun G => fun s ⟨q, hs⟩ => ?_
      exact b.sound hv hrej hl ((h (view G) (view_lt G) q.1).2.1 q.2) hidden G rfl s hs
  | call i, Q, μ, ⟨sp, hs, hp, h⟩, hidden, F, e => by
    obtain ⟨hr, fn, hf, hb⟩ := hv i sp hs
    refine hoare_weaken (fun _ h => h) (fun t ⟨G, q, ht⟩ => ⟨G, h _ (view_lt G) q, ht⟩) (fun _ h => h)
      (hoare_callFn_ex (Pg := fun G => sp.post μ (view G)) fin_halt hr hf fun hid => hb μ hp hid F e)
  | need c code, Q, μ, ⟨h1, h2, h3, h4⟩, hidden, F, e => by
    subst e
    exact hoare_weaken (fun _ h => h) (fun t ⟨q, ht⟩ => ⟨F, h4 q, ht⟩) (fun _ h => h)
      (need_sound hrej h1 (fun st => c.run ctx.calldata h3 st) h2)
  | zero i n, Q, μ, ⟨h1, h2, h3, q⟩, hidden, F, e => by
    subst e
    have run : prun ctx.calldata (zeroWords (32 * i) n) (F, []) = some (upd F (view F i) (ctx.calldata.sliceD (ctx.calldata.length % 2 ^ 256) (32 * n) 0), []) := by
      show (prun ctx.calldata (pushNat (32 * n)) (F, [])).bind (fun σ => (prun ctx.calldata eCalldataSize σ).bind fun σ => (prun ctx.calldata (ld (32 * i)) σ).bind _) = _
      rw [prun_pushNat]
      show (prun ctx.calldata (ld (32 * i)) (F, _ :: _ :: [])).bind _ = _
      rw [show ld (32 * i) = (X.r i).stmt from rfl, (X.r i).run ctx.calldata h1, Nat.mod_eq_of_lt (show 32 * n < 2 ^ 256 by omega)]; rfl
    refine straight run ?_
    have z : ctx.calldata.sliceD (ctx.calldata.length % 2 ^ 256) (32 * n) 0 = List.replicate (32 * n) 0 := by
      rw [Nat.mod_eq_of_lt hl, List.sliceD, List.drop_length, takeD_nil]
    have a : view F i = 32 * (view F i / 32) := by omega
    rw [z]
    have v := view_wipe F (view F i / 32) n
    rw [← a] at v
    rw [v]; exact q
  | raw s g, Q, μ, ⟨h, q⟩, hidden, F, e => by
    subst e
    obtain ⟨G, h1, h2⟩ := h F
    exact straight h1 (h2 ▸ q)
end

#assert_std_axioms S.sound

end Dreggference.Evm.KeccakSlab.Run

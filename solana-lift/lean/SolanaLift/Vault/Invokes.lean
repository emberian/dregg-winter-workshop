-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Walk
import Dsig.Tooth

/-!
# Whom a program of statements invokes

`sol_invoke_signed_c` is told a program by a pointer to its address, which is in memory, so that no look at the text of a call says whom it is of. `Stm.only P` follows the words that a statement
puts at fixed places up to each call, and says that the 32 bytes there are an address of which `P` holds. `only_same`: of such a program every run is the run of a runtime that refuses all
other addresses (`Runtime.only`). So whoever is invoked in a run that ends with success (`InvokedIn`) is one of those (`invokes_only`), whatever memory it began with and whatever the runtime answered.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## The runtime, for some programs alone -/

/-- The address of the program that the instruction at `ix` is for, as four words. -/
def calleeOf (g : GuestMem) (ix : UInt64) : Option (List UInt64) :=
  (g.load .b8 ix).bind fun p => (g.load .b8 p).bind fun a => (g.load .b8 (p + 8)).bind fun b => (g.load .b8 (p + 16)).bind fun c => (g.load .b8 (p + 24)).map fun d => [a, b, c, d]

/-- `S`, but that it refuses to invoke a program unless `P` holds of its address. -/
def Runtime.only (S : Runtime) (P : List UInt64 → Bool) : Runtime := fun name vs g =>
  if name = sysInvoke then match vs with
    | ix :: _ => match calleeOf g ix with
      | some k => if P k then S name vs g else none
      | none => none
    | [] => none
  else S name vs g

/-- The runtime's functions leave the memory laid out as it is. -/
def LaysOut (S : Runtime) : Prop := ∀ {name vs g r g'}, Flat g → S name vs g = some (r, g') → Flat g'

/-- In the run of `s` from `g`, which ends with success, the program `k` is invoked: a runtime that refuses that program alone does not take it to the same end. -/
def InvokedIn (S : Runtime) (fs : List Stm) (n d : Nat) (s : Stm) (g : GuestMem) (k : List UInt64) : Prop :=
  ∃ g', s.eval S fs n d g = .ok g' ∧ s.eval (S.only (· != k)) fs n d g ≠ .ok g'

/-- A successful invoke of a decoded address witnesses `InvokedIn`. The pointer and
the argument words come from the same memory in which the runtime was called. -/
theorem invokedIn_sys {S : Runtime} {args : List E} {g g' : GuestMem} {ix : UInt64}
    {us k : List UInt64} (args_ok : vals g args = some (ix :: us))
    (target : calleeOf g ix = some k) (returned : S sysInvoke (ix :: us) g = some (0, g'))
    (fs : List Stm) (n d : Nat) :
    InvokedIn S fs (n + 1) d (.sys sysInvoke args) g k := by
  refine ⟨g', ?_, ?_⟩
  · simp [Stm.eval, Stm.evalWith, args_ok, returned, Res.of]
  · simp [Stm.eval, Stm.evalWith, args_ok, Runtime.only, target, Res.of]

/-- Refusing a different program cannot change this call's result. -/
#tooth invoke_wrong_callee : ∀ {S : Runtime} {args : List E} {g : GuestMem} {ix : UInt64}
    {us k other : List UInt64}, vals g args = some (ix :: us) → calleeOf g ix = some k →
    k ≠ other → ∀ fs n d, ¬ InvokedIn S fs (n + 1) d (.sys sysInvoke args) g other := by
  rintro S args g ix us k other args_ok target ne fs n d ⟨g', ok, refused⟩
  apply refused
  simpa [Stm.eval, Stm.evalWith, args_ok, Runtime.only, target, ne] using ok

theorem Runtime.only_some {S : Runtime} {P : List UInt64 → Bool} {name : UInt32} {vs : List UInt64} {g : GuestMem} {x : UInt64 × GuestMem} (h : S.only P name vs g = some x) : S name vs g = some x := by
  unfold Runtime.only at h
  split at h
  · split at h
    · split at h
      · split at h
        · exact h
        · cases h
      · cases h
    · cases h
  · exact h

theorem LaysOut.only {S : Runtime} (K : LaysOut S) (P : List UInt64 → Bool) : LaysOut (S.only P) := fun F h => K F (Runtime.only_some h)

theorem Runtime.only_only (S : Runtime) {P Q : List UInt64 → Bool} (h : ∀ k, P k = true → Q k = true) : (S.only Q).only P = S.only P := by
  funext name vs g
  unfold Runtime.only
  split
  · cases vs with
    | nil => rfl
    | cons ix vs =>
      dsimp only
      cases e : calleeOf g ix with
      | none => rfl
      | some k =>
        dsimp only
        by_cases p : P k = true
        · rw [ite_eq_left p, ite_eq_left (h k p), ite_eq_left p]
        · rw [ite_eq_right p, ite_eq_right p]
  · rfl

/-! ## The words at fixed places -/

/-- Fixed places, each with the word that is there. -/
abbrev WordNotes := List (UInt64 × UInt64)

def wordAt_ (p : UInt64) : E := .ld .b8 (.lit p) 0

def WordNotes.Hold (N : WordNotes) (g : GuestMem) : Prop := ∀ x ∈ N, (wordAt_ x.1).val g = some x.2

def WordNotes.get (N : WordNotes) (p : UInt64) : Option UInt64 := (N.find? fun x => x.1 == p).map (·.2)

/-- After a store: those that it cannot have changed, and its own where both its place and its word are known. -/
def WordNotes.after (N : WordNotes) (w : MemWidth) (a : E) (o : Nat) (v : E) : WordNotes :=
  let l := N.filter fun x => (wordAt_ x.1).stays w a o
  match w, a, v with
  | .b8, .lit p, .lit c => (p + off (.ofNat o), c) :: l
  | _, _, _ => l

/-- The address at which the word at `ix` points. -/
def WordNotes.callee (N : WordNotes) (ix : UInt64) : Option (List UInt64) :=
  (N.get ix).bind fun p => (N.get p).bind fun a => (N.get (p + 8)).bind fun b => (N.get (p + 16)).bind fun c => (N.get (p + 24)).map fun d => [a, b, c, d]

/-- **Every program that the statement itself invokes is one of `P`**, and what is known after it. A function that it calls is one of `F`; a loop and a call are gone through with nothing known. -/
def Stm.only (P : List UInt64 → Bool) (F : Nat → Bool) : Stm → WordNotes → Option WordNotes
  | .skip, N => some N
  | .refuse _, N => some N
  | .st w a o v, N => some (N.after w a o v)
  | .sys name args, N =>
    if name = sysInvoke then match args with
      | .lit ix :: _ => match N.callee ix with
        | some k => if P k then some [] else none
        | none => none
      | _ => none
    else some []
  | .ask name _ _, _ => if name = sysInvoke then none else some []
  | .seq a b, N => (a.only P F N).bind fun M => b.only P F M
  | .unless _ s, N => (s.only P F N).map fun M => if s.stops then N else N.filter M.contains
  | .ite _ a b, N => (a.only P F N).bind fun M => (b.only P F N).map fun M' => M.filter M'.contains
  | .loop s _, _ => s.only P F []
  | .call f, _ => if F f then some [] else none
  -- None of the instructions of `rawStep` calls.
  | .raw _, _ => some []

/-! ## It is sound -/

theorem wordAt_val (p : UInt64) (g : GuestMem) : (wordAt_ p).val g = g.load .b8 p := by
  show (some p).bind (fun a => g.load .b8 (a + off (.ofNat 0))) = _
  rw [off_zero]; simp

theorem WordNotes.Hold.nil (g : GuestMem) : WordNotes.Hold [] g := fun _ h => by cases h

theorem WordNotes.Hold.get {N : WordNotes} {g : GuestMem} (H : N.Hold g) {p v : UInt64} (h : N.get p = some v) : g.load .b8 p = some v := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have e := List.find?_some hx
  simp only [beq_iff_eq] at e
  rw [← wordAt_val, ← e]; exact H x (List.mem_of_find?_eq_some hx)

theorem WordNotes.Hold.callee {N : WordNotes} {g : GuestMem} (H : N.Hold g) {ix : UInt64} {k : List UInt64} (h : N.callee ix = some k) : calleeOf g ix = some k := by
  simp only [WordNotes.callee, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨p, h0, a, h1, b, h2, c, h3, d, h4, rfl⟩ := h
  simp only [calleeOf, H.get h0, H.get h1, H.get h2, H.get h3, H.get h4, Option.bind_some, Option.map_some]

theorem WordNotes.Hold.after {N : WordNotes} {g g' : GuestMem} (H : N.Hold g) (F : Flat g) {w : MemWidth} {a v : E} {o : Nat} {x y : UInt64} (ha : a.val g = some x) (hv : v.val g = some y)
    (s : g.store w (x + off (.ofNat o)) y = some g') : (N.after w a o v).Hold g' := by
  have old : ∀ z ∈ N.filter (fun x => (wordAt_ x.1).stays w a o), (wordAt_ z.1).val g' = some z.2 := fun z hz => by
    obtain ⟨m, st⟩ := List.mem_filter.1 hz
    rw [stays_ok st ha s]; exact H z m
  unfold WordNotes.after
  dsimp only
  split
  · cases ha; cases hv
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [wordAt_val]; exact store_load F s
    · exact old z hz
  · exact old

/-- Such instructions leave the memory laid out as it is. -/
theorem raw_flat : ∀ (is : List Insn) {R R' : Regs} {g g' : GuestMem}, Flat g → rawRun is (R, g) = some (R', g') → Flat g'
  | [], _, _, _, _, F, h => by cases h; exact F
  | i :: is, R, R', g, g', F, h => by
    obtain ⟨⟨R1, m⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine raw_flat is ?_ h2
    unfold rawStep at h1
    split at h1
    all_goals first
      | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h1; cases e; exact F)
      | (obtain ⟨_, s, e⟩ := Option.map_eq_some_iff.1 h1; cases e; exact (store_keeps F s).flat)
      | (cases h1; exact F)
      | cases h1

section
variable {S : Runtime} {fs : List Stm} {P : List UInt64 → Bool} {F : Nat → Bool}

/-- **A run is the run of a runtime that refuses all other programs.** -/
theorem only_same (K : LaysOut S) (hF : ∀ f, F f = true → ∀ b, fs[f]? = some b → (b.only P F []).isSome = true) :
    ∀ (n d : Nat) (s : Stm) {N M : WordNotes} {g : GuestMem}, s.only P F N = some M → Flat g → N.Hold g →
      s.eval (S.only P) fs n d g = s.eval S fs n d g ∧ ∀ g', s.eval S fs n d g = .ok g' → Flat g' ∧ M.Hold g' := by
  intro n
  induction n with
  | zero => intro d s N M g _ _ _; exact ⟨rfl, fun _ h => by cases h⟩
  | succ n again =>
    intro d s
    induction s with
    | skip => intro N M g c Fl H; cases c; exact ⟨rfl, fun _ h => by cases h; exact ⟨Fl, H⟩⟩
    | refuse r => intro N M g c Fl H; exact ⟨rfl, fun _ h => by cases h⟩
    | raw is =>
      intro N M g c Fl H; cases c
      refine ⟨rfl, fun g' h => ⟨?_, .nil _⟩⟩
      obtain ⟨⟨R, m⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (Res.of_ok h)
      exact raw_flat is Fl e
    | st w a o v =>
      intro N M g c Fl H; cases c
      refine ⟨rfl, fun g' h => ?_⟩
      have h := Res.of_ok h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      exact ⟨(store_keeps Fl h).flat, H.after Fl hx hy h⟩
    | sys name args =>
      intro N M g c Fl H
      have fin : ∀ g', (Stm.sys name args).eval S fs (n + 1) d g = .ok g' → Flat g' := fun g' h => by
        have h := Res.of_ok h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨vs, -, ⟨r, m⟩, h1, h2⟩ := h
        split at h2
        · cases h2; exact K Fl h1
        · cases h2
      unfold Stm.only at c
      split at c
      · rename_i e
        split at c
        · rename_i ix rest
          split at c
          · rename_i k hk
            split at c
            · rename_i p
              cases c
              refine ⟨?_, fun g' h => ⟨fin g' h, .nil _⟩⟩
              show Res.of _ = Res.of _
              refine congrArg Res.of ?_
              show ((some ix).bind fun v => (vals g rest).map (v :: ·)).bind _ = ((some ix).bind fun v => (vals g rest).map (v :: ·)).bind _
              cases vals g rest with
              | none => rfl
              | some us =>
                simp only [Option.bind_some, Option.map_some]
                have : S.only P name (ix :: us) g = S name (ix :: us) g := by
                  simp only [Runtime.only, e, ite_true, H.callee hk, p]
                rw [this]
            · cases c
          · cases c
        · cases c
      · rename_i e
        cases c
        refine ⟨?_, fun g' h => ⟨fin g' h, .nil _⟩⟩
        have : S.only P name = S name := by funext vs g; simp only [Runtime.only, e, ite_false]
        show Res.of _ = Res.of _
        rw [this]
    | ask name args out =>
      intro N M g c Fl H
      unfold Stm.only at c
      split at c
      · cases c
      · rename_i e
        cases c
        have : S.only P name = S name := by funext vs g; simp only [Runtime.only, e, ite_false]
        refine ⟨by show Res.of _ = Res.of _; rw [this], fun g' h => ⟨?_, .nil _⟩⟩
        have h := Res.of_ok h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨vs, -, ⟨r, m⟩, h1, h2⟩ := h
        exact (store_keeps (K Fl h1) h2).flat
    | seq a b iha ihb =>
      intro N M g c Fl H
      obtain ⟨M1, c1, c2⟩ := Option.bind_eq_some_iff.1 c
      obtain ⟨e1, k1⟩ := iha c1 Fl H
      have go : ∀ r : Res, r = a.eval S fs (n + 1) d g → r.bind (fun g => b.eval (S.only P) fs (n + 1) d g) = r.bind (fun g => b.eval S fs (n + 1) d g) ∧
          ∀ g', r.bind (fun g => b.eval S fs (n + 1) d g) = .ok g' → Flat g' ∧ M.Hold g' := fun r hr => by
        cases r with
        | no => exact ⟨rfl, fun _ h => by cases h⟩
        | more => exact ⟨rfl, fun _ h => by cases h⟩
        | ok m => obtain ⟨F1, H1⟩ := k1 m hr.symm; exact ihb c2 F1 H1
      have := go _ rfl
      refine ⟨?_, this.2⟩
      show (a.eval (S.only P) fs (n + 1) d g).bind _ = (a.eval S fs (n + 1) d g).bind _
      rw [e1]; exact this.1
    | «unless» t s ih =>
      intro N M g c Fl H
      obtain ⟨M1, c1, rfl⟩ := Option.map_eq_some_iff.1 c
      obtain ⟨e1, k1⟩ := ih c1 Fl H
      have sound : ∀ (g' : GuestMem), s.stops = false → M1.Hold g' → WordNotes.Hold (N.filter M1.contains) g' := fun g' _ h x hx =>
        h x (List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
      have keep : WordNotes.Hold (if s.stops then N else N.filter M1.contains) g := by
        split
        · exact H
        · exact fun x hx => H x (List.mem_filter.1 hx).1
      show (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval (S.only P) fs (n + 1) d g) =
          (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + 1) d g) ∧
        ∀ g', (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + 1) d g) = .ok g' → _
      cases t.val g with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some b => cases b with
        | true => exact ⟨rfl, fun _ h => by cases h; exact ⟨Fl, keep⟩⟩
        | false =>
          refine ⟨e1, fun g' h => ?_⟩
          obtain ⟨F1, H1⟩ := k1 g' h
          refine ⟨F1, ?_⟩
          cases q : s.stops with
          | false => simp only [Bool.false_eq_true, ite_false]; exact sound g' q H1
          | true =>
            exfalso
            unfold Stm.stops at q
            split at q
            · cases h
            · cases q
    | ite t a b iha ihb =>
      intro N M g c Fl H
      obtain ⟨M1, c1, c⟩ := Option.bind_eq_some_iff.1 c
      obtain ⟨M2, c2, rfl⟩ := Option.map_eq_some_iff.1 c
      obtain ⟨e1, k1⟩ := iha c1 Fl H
      obtain ⟨e2, k2⟩ := ihb c2 Fl H
      show (match t.val g with | none => Res.no | some true => a.eval (S.only P) fs (n + 1) d g | some false => b.eval (S.only P) fs (n + 1) d g) =
          (match t.val g with | none => Res.no | some true => a.eval S fs (n + 1) d g | some false => b.eval S fs (n + 1) d g) ∧
        ∀ g', (match t.val g with | none => Res.no | some true => a.eval S fs (n + 1) d g | some false => b.eval S fs (n + 1) d g) = .ok g' → _
      cases t.val g with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some q => cases q with
        | true => exact ⟨e1, fun g' h => ⟨(k1 g' h).1, fun x hx => (k1 g' h).2 x (List.mem_filter.1 hx).1⟩⟩
        | false => exact ⟨e2, fun g' h => ⟨(k2 g' h).1, fun x hx => (k2 g' h).2 x (List.contains_iff_mem.1 (List.mem_filter.1 hx).2)⟩⟩
    | loop s t ih =>
      intro N M g c Fl H
      have c' : s.only P F [] = some M := c
      obtain ⟨e1, k1⟩ := ih c' Fl (.nil g)
      have go : ∀ r : Res, r = s.eval S fs (n + 1) d g →
          r.bind (fun g => match t.val g with | none => Res.no | some true => (Stm.loop s t).eval (S.only P) fs n d g | some false => .ok g) =
            r.bind (fun g => match t.val g with | none => Res.no | some true => (Stm.loop s t).eval S fs n d g | some false => .ok g) ∧
          ∀ g', r.bind (fun g => match t.val g with | none => Res.no | some true => (Stm.loop s t).eval S fs n d g | some false => .ok g) = .ok g' → Flat g' ∧ M.Hold g' := fun r hr => by
        cases r with
        | no => exact ⟨rfl, fun _ h => by cases h⟩
        | more => exact ⟨rfl, fun _ h => by cases h⟩
        | ok m =>
          obtain ⟨F1, H1⟩ := k1 m hr.symm
          simp only [Res.bind]
          cases t.val m with
          | none => exact ⟨rfl, fun _ h => by cases h⟩
          | some b => cases b with
            | false => exact ⟨rfl, fun _ h => by cases h; exact ⟨F1, H1⟩⟩
            | true => exact again d (.loop s t) (N := []) (M := M) c' F1 (.nil m)
      have := go _ rfl
      refine ⟨?_, this.2⟩
      show (s.eval (S.only P) fs (n + 1) d g).bind _ = (s.eval S fs (n + 1) d g).bind _
      rw [e1]; exact this.1
    | call f =>
      intro N M g c Fl H
      unfold Stm.only at c
      split at c
      · rename_i hf
        cases c
        show (if d < 63 then match fs[f]? with | some b => b.eval (S.only P) fs n (d + 1) g | none => Res.no else .no) =
            (if d < 63 then match fs[f]? with | some b => b.eval S fs n (d + 1) g | none => Res.no else .no) ∧
          ∀ g', (if d < 63 then match fs[f]? with | some b => b.eval S fs n (d + 1) g | none => Res.no else .no) = .ok g' → _
        split
        · cases e : fs[f]? with
          | none => exact ⟨rfl, fun _ h => by cases h⟩
          | some b =>
            obtain ⟨M', c'⟩ := Option.isSome_iff_exists.1 (hF f hf b e)
            obtain ⟨e1, k1⟩ := again (d + 1) b c' Fl (.nil g)
            exact ⟨e1, fun g' h => ⟨(k1 g' h).1, .nil _⟩⟩
        · exact ⟨rfl, fun _ h => by cases h⟩
      · cases c

/-- **Whoever is invoked is one of `P`.** -/
theorem invokes_only (K : LaysOut S) (hF : ∀ f, F f = true → ∀ b, fs[f]? = some b → (b.only P F []).isSome = true) {n d : Nat} {s : Stm} {g : GuestMem} (c : (s.only P F []).isSome = true) (Fl : Flat g)
    {k : List UInt64} (h : InvokedIn S fs n d s g k) : P k = true := by
  obtain ⟨g', e, no⟩ := h
  obtain ⟨M, c⟩ := Option.isSome_iff_exists.1 c
  cases p : P k with
  | true => rfl
  | false =>
    refine absurd ?_ no
    have a := (only_same (S := S) K hF n d s c Fl (.nil g)).1
    have b := (only_same (S := S.only (· != k)) (K.only _) hF n d s c Fl (.nil g)).1
    rw [S.only_only fun q hq => ?_] at b
    · rw [← b, a, e]
    · simp only [bne_iff_ne, ne_eq]; rintro rfl; rw [p] at hq; cases hq

/-- All functions of a program are looked at at once. -/
theorem all_only {G : List Nat} (h : (G.all fun f => match fs[f]? with | some b => (b.only P G.contains []).isSome | none => true) = true) :
    ∀ f, G.contains f = true → ∀ b, fs[f]? = some b → (b.only P G.contains []).isSome = true := fun f hf b e => by
  have := List.all_eq_true.mp h f (List.contains_iff_mem.1 hf)
  rw [e] at this; exact this

end
#assert_std_axioms invokedIn_sys invoke_wrong_callee only_same invokes_only all_only
end SolanaLift.Vault

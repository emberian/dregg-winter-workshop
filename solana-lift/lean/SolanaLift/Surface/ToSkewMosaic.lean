-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.SkewSteps
import Dsig.Compiler.SkewLoop

/-!
# Surface loops as reusable regions

A loop carries the input region's words across its back edge. The body can
branch, require conditions and update those words. Its fixed registers survive
at every cut. A pre-test loop enters with the original words. A post-test loop
runs the body on entry. Both then use the same guarded step and exit test.
-/

namespace SolanaLift.Surface

open Trjitt.Sbpf Dsig.Compiler Dsig.Compiler.SkewMosaic Dsig.Compiler.SkewLoop
open SolanaLift.Asm (Flat)
open ToSlab (noCalls bind_ok iteE seqE)

set_option autoImplicit false

namespace Skew

structure Loop where
  cond : C
  body : S
  postTest : Bool := false

namespace Loop

def entry (l : Loop) : S := if l.postTest then l.body else .skip
def step (l : Loop) : S := .seq (.req l.cond 1) l.body
def exit (l : Loop) : S := .ite l.cond (.reject 1) .skip

def stmt (l : Loop) : S :=
  if l.postTest then .repeat l.body l.cond else .while l.cond l.body

def program (l : Loop) : Program := ⟨3, .seq l.stmt .accept⟩

variable {l : Loop}

private theorem entry_block (hs : block l.body = true) : block l.entry = true := by
  unfold entry
  split
  · exact hs
  · rfl

private theorem step_block (hs : block l.body = true) : block l.step = true := by
  simp [step, block, hs]

private theorem exit_block (l : Loop) : block l.exit = true := rfl

/-- The successful executions from a loop header. Each visit consumes a test,
including the final false test. A failed test has no outgoing edge. -/
private def visits (l : Loop) (N : Nat) : Nat → GuestMem → GuestMem → Prop
  | 0, _, _ => False
  | t + 1, m, M =>
    l.exit.eval noCalls N start m = .next start M ∨
      ∃ u, l.step.eval noCalls N start m = .next start u ∧ visits l N t u M

private def finishes (r : End) (M : GuestMem) : Prop :=
  r.on (fun _ m => .ok m) = .ok M

private theorem then_iff (hs : block l.body = true) (N : Nat) (a : Env → GuestMem → End)
    (m M : GuestMem) :
    finishes (seqE (l.body.eval noCalls N) a start m) M ↔
      ∃ u, l.body.eval noCalls N start m = .next start u ∧ finishes (a start u) M := by
  rcases block_shape hs N m with ⟨_, e⟩ | e <;> simp [seqE, e, finishes, End.on]

private theorem test_iff (l : Loop) (N t : Nat) (m M : GuestMem) (a : Env → GuestMem → End)
    (ha : finishes (a start m) M ↔
      ∃ u, l.body.eval noCalls N start m = .next start u ∧ visits l N t u M) :
    finishes (iteE l.cond a .next start m) M ↔ visits l N (t + 1) m M := by
  cases h : l.cond.eval start m with
  | none => simp [iteE, h, visits, exit, step, S.eval, finishes, End.on]
  | some b =>
    cases b
    · simp [iteE, h, visits, exit, step, S.eval, finishes, End.on]
    · simpa [iteE, h, visits, exit, step, S.eval] using ha

private theorem pre_iff (hs : block l.body = true) (N t : Nat) (m M : GuestMem) :
    finishes (turns (fun a => iteE l.cond (seqE (l.body.eval noCalls N) a) .next) t start m) M ↔
      visits l N t m M := by
  induction t generalizing m with
  | zero => simp [turns, visits, finishes, End.on]
  | succ t ih =>
    rw [turns]
    apply test_iff
    rw [then_iff hs]
    simp only [ih]

private theorem post_iff (hs : block l.body = true) (N t : Nat) (m M : GuestMem) :
    finishes (turns (fun a => seqE (l.body.eval noCalls N) (iteE l.cond a .next)) t start m) M ↔
      ∃ u, l.body.eval noCalls N start m = .next start u ∧ visits l N t u M := by
  induction t generalizing m with
  | zero => simp [turns, visits, finishes, End.on]
  | succ t ih =>
    rw [turns, then_iff hs]
    apply exists_congr
    intro u
    exact and_congr_right fun _ => test_iff _ _ _ _ _ _ (ih u)

private theorem meaning_visits (hs : block l.body = true) (N : Nat) (m M : GuestMem) :
    l.program.meaning noCalls N m = .ok M ↔
      ∃ u, l.entry.eval noCalls N start m = .next start u ∧ visits l N N u M := by
  have eq : l.program.meaning noCalls N m = (l.stmt.eval noCalls N start m).on (fun _ z => .ok z) := by
    rw [program, Program.meaning, S.meaning]
    change ((S.seq l.stmt .accept).eval noCalls N start m).on _ = _
    rw [S.eval]
    cases l.stmt.eval noCalls N start m <;> rfl
  rw [eq]
  change finishes (l.stmt.eval noCalls N start m) M ↔ _
  unfold stmt entry
  cases h : l.postTest with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, S.eval, End.next.injEq, true_and, exists_eq_left']
    exact pre_iff hs N N m M
  | true =>
    simp only [↓reduceIte, S.eval]
    exact post_iff hs N N m M

/-- Compile the three regions once. The only size parameter is the number
of 64-bit words of input memory. -/
def compile (l : Loop) (n : Nat) : Except String SkewMosaicBook :=
  if block l.body then
    (compileStep n l.entry).bind fun i =>
      (compileStep n l.step).bind fun b =>
        (compileStep n l.exit).bind fun e =>
          .ok (book n i.1.base b.1.base e.1.base)
  else .error "the loop body must preserve the fixed variables and continue or refuse"

variable {n : Nat} {B : SkewMosaicBook} {G : GuestMem} {x y : Words}
  {b e : SlabCall.Circuit} {db de : List SlabCall.Def}

private theorem compile_ok (hc : l.compile n = .ok B) :
    block l.body = true ∧ ∃ i b e di db de,
      compileStep n l.entry = .ok (i, di) ∧
      compileStep n l.step = .ok (b, db) ∧
      compileStep n l.exit = .ok (e, de) ∧ B = book n i.base b.base e.base := by
  unfold compile at hc
  split at hc
  case isFalse => cases hc
  rename_i hs
  obtain ⟨⟨i, di⟩, hi, hc⟩ := bind_ok.mp hc
  obtain ⟨⟨b, db⟩, hb, hc⟩ := bind_ok.mp hc
  obtain ⟨⟨e, de⟩, he, hc⟩ := bind_ok.mp hc
  cases hc
  exact ⟨hs, i, b, e, di, db, de, hi, hb, he, rfl⟩

/-- A single run suffices whenever its final clock fits in a word. -/
theorem single_iff_sat (hc : l.compile n = .ok B) (k : Nat) (hk : k + 2 < 2^64) :
    Single B k x y ↔ Sat B k x y := by
  obtain ⟨_, _, _, _, _, _, _, hi, hb, he, rfl⟩ := compile_ok hc
  exact single_iff (step_wf hi) (step_wf hb) (step_wf he) k x y hk

private theorem visits_iff (hs : block l.body = true)
    (hb : compileStep n l.step = .ok (b, db)) (he : compileStep n l.exit = .ok (e, de))
    (F : Flat G) (hG : G.input.data.size = 8 * n) (hx : x.length = n)
    (N t : Nat) (M : GuestMem) :
    visits l N t ((L n).guest G [] x) M ↔
      ∃ k y, k < t ∧ y.length = n ∧ M = (L n).guest G [] y ∧ Walk n b.base e.base k x y := by
  induction t generalizing x with
  | zero => simp [visits]
  | succ t ih =>
    rw [visits, step_iff he (exit_block l) F hG hx]
    constructor
    · rintro (⟨y, h, eq⟩ | ⟨m, hm, h⟩)
      · exact ⟨0, y, Nat.zero_lt_succ _, h.2.1, eq, .stop h⟩
      · obtain ⟨u, hu, rfl⟩ := (step_iff hb (step_block hs) F hG hx N m).mp hm
        obtain ⟨k, y, hk, hy, eq, hw⟩ := (ih hu.2.1).mp h
        exact ⟨k+1, y, Nat.succ_lt_succ hk, hy, eq, .more hu hw⟩
    · rintro ⟨k, y, hk, hy, eq, hw⟩
      cases hw with
      | stop h => exact .inl ⟨y, h, eq⟩
      | @more j _ u _ hu hw =>
        refine .inr ⟨(L n).guest G [] u, ?_, ?_⟩
        · exact (step_iff hb (step_block hs) F hG hx _ _).mpr ⟨u, hu, rfl⟩
        · exact (ih hu.2.1).mpr ⟨j, y, Nat.lt_of_succ_lt_succ hk, hy, eq, hw⟩

/-- The exact observation in guest memory, including the case where the
program exits before the provided source budget. -/
theorem meaning_iff (hc : l.compile n = .ok B) (F : Flat G)
    (hG : G.input.data.size = 8 * n) (hx : x.length = n) (N : Nat) (M : GuestMem) :
    l.program.meaning noCalls N ((L n).guest G [] x) = .ok M ↔
      ∃ k y, k < N ∧ y.length = n ∧ M = (L n).guest G [] y ∧ Sat B k x y := by
  obtain ⟨hs, _, _, _, _, _, _, hi, hb, he, rfl⟩ := compile_ok hc
  have run := sat_iff (n := n) (step_wf hi) (step_wf hb) (step_wf he)
  rw [meaning_visits hs]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨u, hu, rfl⟩ := (step_iff hi (entry_block hs) F hG hx _ _).mp hm
    obtain ⟨k, y, hk, hy, eq, hw⟩ := (visits_iff hs hb he F hG hu.2.1 _ _ _).mp h
    exact ⟨k, y, hk, hy, eq, (run k x y).mpr ⟨u, hu, hw⟩⟩
  · rintro ⟨k, y, hk, hy, eq, hr⟩
    obtain ⟨u, hu, hw⟩ := (run k x y).mp hr
    refine ⟨(L n).guest G [] u, ?_, ?_⟩
    · exact (step_iff hi (entry_block hs) F hG hx _ _).mpr ⟨u, hu, rfl⟩
    · exact (visits_iff hs hb he F hG hu.2.1 _ _ _).mpr ⟨k, y, hk, hy, eq, hw⟩

/-- At every budget the book agrees with the source, including budget zero.
For a while loop, k counts body executions. For a repeat loop, the body
also runs once on entry. -/
theorem sat_iff_meaning (hc : l.compile n = .ok B) (F : Flat G)
    (hG : G.input.data.size = 8 * n) (hx : x.length = n) (hy : y.length = n) (N : Nat) :
    (∃ k, k < N ∧ Sat B k x y) ↔
      l.program.meaning noCalls N ((L n).guest G [] x) = .ok ((L n).guest G [] y) := by
  rw [meaning_iff hc F hG hx]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, y, hk, hy, rfl, h⟩
  · rintro ⟨k, z, hk, hz, eq, h⟩
    have yz : y = z := Layout.guest_inj (by simpa using hy) (by simpa using hz) eq
    subst z
    exact ⟨k, hk, h⟩

/-- No round count occurs in the compiled book. -/
theorem sat_iff_terminates (hc : l.compile n = .ok B) (F : Flat G)
    (hG : G.input.data.size = 8 * n) (hx : x.length = n) (hy : y.length = n) :
    (∃ k, Sat B k x y) ↔
      ∃ N, l.program.meaning noCalls N ((L n).guest G [] x) = .ok ((L n).guest G [] y) := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k + 1, (sat_iff_meaning hc F hG hx hy _).mp ⟨k, Nat.lt_succ_self _, h⟩⟩
  · rintro ⟨N, h⟩
    obtain ⟨k, _, hs⟩ := (sat_iff_meaning hc F hG hx hy N).mpr h
    exact ⟨k, hs⟩

#assert_std_axioms meaning_iff sat_iff_meaning sat_iff_terminates single_iff_sat

end Loop

end Skew

open Skew (Loop L)

/-- Recognize a top-level loop followed by acceptance. All mutable state
lives in the input region. Unsupported forms are rejected at compilation. -/
def Program.compileSkewMosaic (p : Program) (n : Nat) : Except String SkewMosaicBook :=
  match p.body with
  | .seq (.while c b) .accept => (Loop.mk c b false).compile n
  | .seq (.repeat b c) .accept => (Loop.mk c b true).compile n
  | _ => .error "expected a while or repeat loop followed by accept"

theorem Skew.Loop.compile_program (l : Loop) (n : Nat) :
    l.program.compileSkewMosaic n = l.compile n := by
  obtain ⟨_, _, t⟩ := l
  cases t <;> rfl

variable {p : Program} {n : Nat} {B : SkewMosaicBook} {G : GuestMem} {x y : Words}

private theorem Program.skew_loop (hc : p.compileSkewMosaic n = .ok B) :
    ∃ l : Loop, p.body = l.program.body ∧ l.compile n = .ok B := by
  unfold Program.compileSkewMosaic at hc
  split at hc
  · rename_i c b h
    exact ⟨⟨c, b, false⟩, h, hc⟩
  · rename_i b c h
    exact ⟨⟨c, b, true⟩, h, hc⟩
  · cases hc

theorem Program.compileSkewMosaic_iff_meaning (hc : p.compileSkewMosaic n = .ok B)
    (F : Flat G) (hG : G.input.data.size = 8 * n) (hx : x.length = n) (hy : y.length = n) (N : Nat) :
    (∃ k, k < N ∧ Sat B k x y) ↔
      p.meaning noCalls N ((L n).guest G [] x) = .ok ((L n).guest G [] y) := by
  obtain ⟨l, eq, hl⟩ := Program.skew_loop hc
  rw [Program.meaning, eq]
  exact Loop.sat_iff_meaning hl F hG hx hy N

variable {ro : ByteArray} {f : Compiled} {h : SyscallHandler} {vm : VmState}

/-- The loaded ELF on the same input accepts with the book's output or
exhausts its compute budget. The bound depends on the actual back edges. -/
theorem Program.runs_of_skew_sat (hf : p.compile ro = .ok f) (hc : p.compileSkewMosaic n = .ok B)
    (hA : Answers h noCalls) (F : Flat G) (hG : G.input.data.size = 8 * n)
    (hx : x.length = n) (hy : y.length = n) (boot : Boot vm ((L n).guest G [] x))
    {k : Nat} (hs : Sat B k x y) :
    Outcome f.prog h vm f.hints.stack (f.tree.free = true) (k + 1)
      (f.tree.cost (k + 1) []) (.ok ((L n).guest G [] y)) := by
  rw [← (Program.compileSkewMosaic_iff_meaning hc F hG hx hy (k + 1)).mp ⟨k, Nat.lt_succ_self _, hs⟩]
  exact Program.compile_sound hf no_calls.1 hA boot (k + 1)

/-- Conversely, every successful execution of the loaded ELF gives a book
witness on precisely its observable output. No source fuel premise is needed. -/
theorem Program.skew_sat_of_run (hf : p.compile ro = .ok f) (hc : p.compileSkewMosaic n = .ok B)
    (hA : Answers h noCalls) (F : Flat G) (hG : G.input.data.size = 8 * n)
    (hx : x.length = n) (boot : Boot vm ((L n).guest G [] x))
    {j : Nat} {v : VmState} (r : runFuel f.prog h j vm = .halt .ok v) (z : v.getReg 0 = 0) :
    ∃ k y, k < j ∧ y.length = n ∧ Sat B k x y ∧ Alike v.mem ((L n).guest G [] y) ∧
      (f.hints.stack = false → v.mem = (L n).guest G [] y) := by
  obtain ⟨M, hm, al, eq⟩ := Program.compile_only hf no_calls.1 hA boot r z
  obtain ⟨l, e, hl⟩ := Program.skew_loop hc
  rw [Program.meaning, e] at hm
  obtain ⟨k, y, hk, hy, rfl, hs⟩ := (Loop.meaning_iff hl F hG hx j M).mp hm
  exact ⟨k, y, hk, hy, hs, al, eq⟩

/-- Whenever the machine does not exhaust its units or steps, its exact
acceptance and observable memory agree with the book. The preceding two
directions also apply separately to machines with limited resources. -/
theorem Program.skew_sat_iff_run (hf : p.compile ro = .ok f) (hc : p.compileSkewMosaic n = .ok B)
    (hA : Answers h noCalls) (F : Flat G) (hG : G.input.data.size = 8 * n)
    (hx : x.length = n) (hy : y.length = n) (boot : Boot vm ((L n).guest G [] x))
    (j : Nat) (budget : ∀ v, runFuel f.prog h j vm ≠ .halt .outOfCompute v) :
    (∃ k, Sat B k x y) ↔ ∃ v, runFuel f.prog h j vm = .halt .ok v ∧
      v.getReg 0 = 0 ∧ Alike v.mem ((L n).guest G [] y) := by
  constructor
  · rintro ⟨_, hs⟩
    rcases Program.runs_of_skew_sat hf hc hA F hG hx hy boot hs j with
      ⟨v, r, z, al, _⟩ | ⟨⟨v, r⟩, _⟩
    · exact ⟨v, r, z, al⟩
    · exact absurd r (budget v)
  · rintro ⟨v, r, z, al⟩
    obtain ⟨k, u, _, hu, hs, au, _⟩ := Program.skew_sat_of_run hf hc hA F hG hx boot r z
    have eq : (L n).guest G [] u = (L n).guest G [] y := by
      apply congrArg (upI G)
      exact congrArg (fun a => a.data) (au.input.symm.trans al.input)
    have uy : u = y := Layout.guest_inj (by simpa using hu) (by simpa using hy) eq
    subst u
    exact ⟨k, hs⟩

#assert_std_axioms Skew.Loop.compile_program Program.compileSkewMosaic_iff_meaning
  Program.runs_of_skew_sat Program.skew_sat_of_run Program.skew_sat_iff_run

end SolanaLift.Surface

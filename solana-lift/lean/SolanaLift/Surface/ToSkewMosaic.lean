-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.SkewSteps
import SolanaLift.Surface.SkewMemory
import Dsig.Compiler.SkewLoopWire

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

theorem memory_iff (hc : l.compile n = .ok B)
    (hx : x.length = n) (hy : y.length = n) (k : Nat) :
    Memory.TwistSat B n k x y ↔ Sat B k x y := by
  obtain ⟨_, _, _, _, _, _, _, hi, hb, he, rfl⟩ := compile_ok hc
  exact Memory.twist_iff_sat (step_wf hi) (step_wf hb) (step_wf he) hx hy k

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

#assert_std_axioms meaning_iff sat_iff_meaning sat_iff_terminates single_iff_sat memory_iff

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

/-- The same program with independent memory windows for the regions.
The Twist read check joins the old and new state of every word. -/
theorem Program.skew_twist_iff (hc : p.compileSkewMosaic n = .ok B)
    (hx : x.length = n) (hy : y.length = n) (k : Nat) :
    Skew.Memory.TwistSat B n k x y ↔ Sat B k x y := by
  obtain ⟨l, _, hl⟩ := Program.skew_loop hc
  exact Skew.Loop.memory_iff hl hx hy k

theorem Program.sat_of_twist (hc : p.compileSkewMosaic n = .ok B)
    {k : Nat} (hs : Skew.Memory.TwistSat B n k x y) : Sat B k x y :=
  (Program.skew_twist_iff hc hs.1 hs.2.1 k).mp hs

theorem Program.skew_twist_iff_meaning (hc : p.compileSkewMosaic n = .ok B)
    (F : Flat G) (hG : G.input.data.size = 8 * n) (hx : x.length = n) (hy : y.length = n) (N : Nat) :
    (∃ k, k < N ∧ Skew.Memory.TwistSat B n k x y) ↔
      p.meaning noCalls N ((L n).guest G [] x) = .ok ((L n).guest G [] y) := by
  simp only [Program.skew_twist_iff hc hx hy, Program.compileSkewMosaic_iff_meaning hc F hG hx hy]

#assert_std_axioms Program.skew_twist_iff Program.skew_twist_iff_meaning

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

namespace Skew

/-- A fresh sBPF v3 invocation with the compiled read-only segment, one
stack frame, no heap allocation, and n writable words. -/
def image (ro : ByteArray) (n : Nat) : GuestMem :=
  { rodata := ⟨0, ro, false⟩
    stack := ⟨0x200000000, bytesOf (fun _ => 0) 512, true⟩
    heap := ⟨0x300000000, .empty, true⟩
    input := ⟨0x400000000, bytesOf (fun _ => 0) n, true⟩ }

def initial (ro : ByteArray) (n : Nat) (x : Words) (units : Int64) : VmState :=
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, frame]
    pc := 0, cu := units, frames := #[], mem := (L n).guest (image ro n) [] x }

theorem image_flat (hr : ro.size + 8 ≤ 2^32) (hn : 8*n + 8 ≤ 2^32) :
    Flat (image ro n) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, hr, ?_, (show ByteArray.empty.size + 8 ≤ 2^32 by decide), ?_, rfl, rfl, rfl⟩
  · simp [image, bytesOf_size]
  · simpa [image, bytesOf_size] using hn

theorem initial_boot (hr : ro.size + 8 ≤ 2^32) (hn : 8*n + 8 ≤ 2^32) (u : Int64) (x : Words) :
    Boot (initial ro n x u) ((L n).guest (image ro n) [] x) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, upI_flat (image_flat hr hn) ?_, ?_⟩
  · rw [ToSlab.memOf_size, Layout.words_length, L_length]
    exact (bytesOf_size _ _).symm
  · simp [Layout.guest, upI, image, bytesOf_size]

end Skew

open Skew (initial image initial_boot image_flat)

/-- The bound suffices on a fresh invocation. A successful Twist trace
determines the final input, heap and read-only memory. -/
theorem Program.run_of_twist (hf : p.compile ro = .ok f) (hc : p.compileSkewMosaic n = .ok B)
    (hr : ro.size + 8 ≤ 2^32) (hn : 8*n + 8 ≤ 2^32) {k : Nat}
    (hs : Skew.Memory.TwistSat B n k x y) (free : f.tree.free = true)
    (u : Int64) (j : Nat) (cu : (f.tree.cost (k+1) [] : Int) ≤ u.toInt)
    (steps : f.tree.cost (k+1) [] ≤ j) :
    ∃ v, runFuel f.prog defaultSyscallHandler j (initial ro n x u) = .halt .ok v ∧
      v.getReg 0 = 0 ∧ Alike v.mem ((L n).guest (image ro n) [] y) := by
  rcases Program.runs_of_skew_sat hf hc no_calls.2 (image_flat hr hn) (bytesOf_size _ _)
    hs.1 hs.2.1 (initial_boot hr hn u x) (Program.sat_of_twist hc hs) j with ⟨v, r, z, al, _⟩ | ⟨_, less⟩
  · exact ⟨v, r, z, al⟩
  · exact ((less free).elim (Nat.not_lt.mpr steps) (Int.not_lt.mpr cu)).elim

/-- Fresh invocation, both ways. A successful machine trace supplies an
upper bound on the required number of back edges. -/
theorem Program.initial_skew_iff (hf : p.compile ro = .ok f) (hc : p.compileSkewMosaic n = .ok B)
    (hr : ro.size + 8 ≤ 2^32) (hn : 8*n + 8 ≤ 2^32) (hx : x.length = n) (hy : y.length = n)
    (u : Int64) (j : Nat)
    (budget : ∀ v, runFuel f.prog defaultSyscallHandler j (initial ro n x u) ≠ .halt .outOfCompute v) :
    (∃ k, k < j ∧ Sat B k x y) ↔
      ∃ v, runFuel f.prog defaultSyscallHandler j (initial ro n x u) = .halt .ok v ∧
        v.getReg 0 = 0 ∧ Alike v.mem ((L n).guest (image ro n) [] y) := by
  constructor
  · rintro ⟨k, _, h⟩
    exact (Program.skew_sat_iff_run hf hc no_calls.2 (image_flat hr hn) (bytesOf_size _ _)
      hx hy (initial_boot hr hn u x) j budget).mp ⟨k, h⟩
  · rintro ⟨v, r, z, al⟩
    obtain ⟨k, w, hk, hw, h, aw, _⟩ := Program.skew_sat_of_run hf hc no_calls.2
      (image_flat hr hn) (bytesOf_size _ _) hx (initial_boot hr hn u x) r z
    have eq : (L n).guest (image ro n) [] w = (L n).guest (image ro n) [] y := by
      apply congrArg (upI (image ro n))
      exact congrArg (fun a => a.data) (aw.input.symm.trans al.input)
    obtain rfl := Layout.guest_inj (by simpa using hw) (by simpa using hy) eq
    exact ⟨k, hk, h⟩

#assert_std_axioms Skew.image_flat Skew.initial_boot Program.run_of_twist Program.initial_skew_iff

namespace Skew
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SkewLoop.Wire (counts holds)

private structure Piece where
  circuit : SlabCall.Circuit
  order : List SlabCall.Def
  exit : List Nat
  physical : SlabCircuit

/-- Recover the witness schedule of each compiled region. -/
private def piece (n : Nat) (s : S) (r : Region) : Except String Piece := do
  let (c, ds) ← compileStep n s
  unless c.calls.isEmpty && r.circuit == (SkewLoop.frame n c.base 0 1).circuit do
    throw "the witness order does not match the registered arithmetic circuit"
  return ⟨c, ds, r.exit, SkewLoop.Wire.physical r⟩

private def Piece.run (p : Piece) (id time : Nat) (x : Words) (link : Bool) :
    Except String (ByteArray × Words) := do
  let w := (runWords p.circuit p.order x).toList ++ [0, 1, 2, .ofNat 64 time, .ofNat 64 (time + 1)]
  let w := if id == 2 then w else w ++ [if link then 1 else 0]
  let lane := w ++ List.replicate (p.physical.numWords - w.length) 0
  let get := fun i => lane.getD i 0#64
  unless lane.length == p.physical.numWords && holds p.physical get do
    throw s!"region {id} failed at clock {time}"
  return (lane.foldl pushU64LE (counts [id]), (p.exit.drop 5).map get)

/-- Retain the three schedules and key across invocations. The witness
argument is the exact number of back edges. A premature exit or extra
edge fails its own circuit check. -/
structure Prepared where
  key : ByteArray
  /-- The flags select the entry and exit regions. Between segments carry
  every output word forward. Only the clock restarts at zero. -/
  segment : Bool → Bool → Words → Nat → Except String (ByteArray × Words)

def Prepared.witness (p : Prepared) := p.segment true true

private def execute (n : Nat) (digest : ByteArray) (enter step finish : Piece)
    (first last : Bool) (start : Words) (k : Nat) : Except String (ByteArray × Words) := do
  unless start.length == n do throw "wrong state width"
  let length := first.toNat + k + last.toNat
  unless length > 0 do throw "empty segment"
  let lanes := if k ≤ 1 then 1 else 2 ^ ((k - 1).log2 + 1)
  unless enter.physical.numWords + lanes * step.physical.numWords +
      finish.physical.numWords ≤ 2^24 do
    throw "the padded witness exceeds the single-book word limit"
  let mut state := start
  let mut bytes := "SKWMOSW1".toUTF8 ++ digest ++ counts [length]
  if first then
    let (record, next) ← enter.run 0 0 state (length > 1)
    bytes := bytes ++ record
    state := next
  for i in [0:k] do
    let t := first.toNat + i
    let (record, next) ← step.run 1 t state (t + 1 < length)
    bytes := bytes ++ record
    state := next
  if last then
    let (record, next) ← finish.run 2 (first.toNat + k) state false
    bytes := bytes ++ record
    state := next
  return (bytes, state)

/-- Prepare a direct arithmetic loop once. `n` is the size of the
writable input, independent of the number of visits. -/
def Loop.prepare (l : Loop) (n : Nat) : Except String Prepared := do
  let B ← l.program.compileSkewMosaic n
  let [i] := B.fastRegions | throw "expected one entry region"
  let [b] := B.baseRegions | throw "expected one loop region"
  let enter ← piece n l.entry i
  let step ← piece n l.step b
  let finish ← piece n l.exit B.fallbackRegion
  let key ← SkewLoop.Wire.key B
  return ⟨key, execute n (SkewLoop.Wire.digest key) enter step finish⟩

end Skew

end SolanaLift.Surface

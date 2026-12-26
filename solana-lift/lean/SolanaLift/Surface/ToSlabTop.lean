-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabSound
import Dsig.Tooth
import Dsig.Compiler.SlabRunArray
import Dsig.Verifier.SlbcLength

/-!
# One source, two targets

What `Program.compileSlab` gives for a program that it accepts, for every flat memory `G`, arguments `as` and states
`pre`, `post` of the layout's sizes (`L.guest G as pre` is `G` with them in its input region):

* `Program.compileSlab_iff_meaning`: the circuit has a witness on the public words `as ++ pre ++ post` exactly when the
  program accepts `as` and `pre` and leaves `post`. `Program.compileSlab_refused`, `Program.compileSlab_tampered`: a
  call that the program refuses has no witness for any state after it, and one that it accepts none for another state.
* `Program.compileSlab_witness`: where there is a witness, it is the one that the compiler's order of definitions
  computes from `as ++ pre`; so a prover runs the list and searches nothing. `runWords_eq_slabRun`: `runWords`, which
  computes each word once and keeps it in an array, gives the same words, for every circuit and every order.
* `Program.compileSlab_check`: the compiled Lean check decides satisfaction on the circuit's bytes.
* `Program.runs_what_settles`: where the circuit has a witness, the sBPF file that `Program.compile` writes from the same
  source, on trjitt's machine, accepts and leaves `post`, or runs out of units or steps. The numerical bound applies
  when `f.tree.free = true`.
* `Program.settles_what_runs`: for a program that passes the static `writesStateOnly` check, acceptance with enough loop
  rounds gives the state vector, the exact output bytes and a circuit witness computed from the inputs.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler
open SolanaLift.Asm (Flat)
open ToSlab (noCalls Compiles bind_ok)

set_option autoImplicit false

/-! ## The circuit -/

section
variable {p : Program} {N : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def}

theorem Program.compileSlab_ok (h : p.compileSlab N L = .ok (c, ds)) :
    Compiles N L p c.base ∧ c.calls = [] ∧ c.runOk (fun _ => none) (List.range (L.args + L.states)) ds = true := by
  unfold Program.compileSlab at h
  obtain ⟨b, hb, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · rename_i r
    cases h
    exact ⟨(ToSlab.circuitOf_compiles hb).slim rfl r.1, rfl, SlabSlim.runOk_of_ordered r.2⟩
  · cases h

theorem Program.compileSlab_base (h : p.compileSlab N L = .ok (c, ds)) (v : List (BitVec 64)) (w : Nat → BitVec 64) : c.Sat v w ↔ c.base.Sat v w := by
  unfold SlabCall.Circuit.Sat
  rw [(compileSlab_ok h).2.1]
  simp

variable {G : GuestMem} {as pre post : List (BitVec 64)}

/-- **The circuit is the program.** -/
theorem Program.compileSlab_iff_meaning (h : p.compileSlab N L = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * L.length)
    (ha : as.length = L.args) (hp : pre.length = L.states) (hq : post.length = L.states) :
    (∃ w, c.Sat (as ++ pre ++ post) w) ↔ p.meaning noCalls N (L.guest G as pre) = .ok (L.guest G as post) := by
  obtain ⟨k, _, _⟩ := compileSlab_ok h
  constructor
  · rintro ⟨w, hs⟩
    obtain ⟨post', l, e, m⟩ := k.sound F hG ((compileSlab_base h _ _).mp hs)
    obtain ⟨e1, rfl⟩ := List.append_inj e (by simp [ha, hp])
    obtain ⟨rfl, rfl⟩ := List.append_inj e1 (by simp [ha])
    exact m
  · intro m
    obtain ⟨w, _, _, hs⟩ := k.complete F hG ha hp hq m
    exact ⟨w, (compileSlab_base h _ _).mpr hs⟩

/-- Every witness of the circuit is a run: its public words are the arguments, a state and the state after it. -/
theorem Program.compileSlab_sound (h : p.compileSlab N L = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * L.length) {v : List (BitVec 64)}
    {w : Nat → BitVec 64} (hs : c.Sat v w) : ∃ as pre post, as.length = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧ v = as ++ pre ++ post ∧
      p.meaning noCalls N (L.guest G as pre) = .ok (L.guest G as post) := by
  obtain ⟨post, l, e, m⟩ := (compileSlab_ok h).1.sound F hG ((compileSlab_base h _ _).mp hs)
  exact ⟨_, _, post, by simp, by simp, l, e, m⟩

theorem Layout.guest_inj {post' : List (BitVec 64)} (hq : post.length = L.states) (hq' : post'.length = L.states) (e : L.guest G as post = L.guest G as post') : post = post' :=
  Layout.words_state L hq hq' (ToSlab.memOf_inj (by rw [Layout.words_length, Layout.words_length]) (ToSlab.upI_inj e))

/-- A call that does not end in accepting has no witness, whatever is said to be the state after it. -/
theorem Program.compileSlab_refused (h : p.compileSlab N L = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * L.length)
    (ha : as.length = L.args) (hp : pre.length = L.states) (hq : post.length = L.states) (r : ∀ M, p.meaning noCalls N (L.guest G as pre) ≠ .ok M) :
    ¬ ∃ w, c.Sat (as ++ pre ++ post) w := fun s => r _ ((compileSlab_iff_meaning h F hG ha hp hq).mp s)

/-- A call that ends in `post` has no witness for another state. -/
theorem Program.compileSlab_tampered (h : p.compileSlab N L = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * L.length)
    (ha : as.length = L.args) (hp : pre.length = L.states) (hq : post.length = L.states) (m : p.meaning noCalls N (L.guest G as pre) = .ok (L.guest G as post))
    {post' : List (BitVec 64)} (hq' : post'.length = L.states) (d : post' ≠ post) : ¬ ∃ w, c.Sat (as ++ pre ++ post') w := fun s => by
  have := (compileSlab_iff_meaning h F hG ha hp hq').mp s
  rw [m] at this
  exact d (Layout.guest_inj hq' hq (Res.ok.inj this).symm)

/-! ## The witness -/

theorem lin_agree {n : Nat} {l : SlabLin} (h : l.Bounded n) {w w' : Nat → BitVec 64} (a : ∀ i, i < n → w' i = w i) : ∀ i ∈ SlabCall.linWords l, w' i = w i := fun i hi => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
  exact a _ (h t ht)

/-- Satisfaction depends on the circuit's words alone. -/
theorem sat_agree {c : SlabCircuit} (hw : c.WF) (ht : c.shoutTables = []) {v : List (BitVec 64)} {w w' : Nat → BitVec 64} (a : ∀ i, i < c.numWords → w' i = w i)
    (h : c.Sat v w) : c.Sat v w' := by
  rw [sat_iff_pubIo] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans (List.map_congr_left fun i hi => (a i (hw.1 i hi)).symm), fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := hw.2.1 r hr
    refine (SlabCall.row_sat_congr fun i hi => ?_).mpr (h2 r hr)
    rcases List.mem_append.mp hi with hi | hi
    · exact (List.mem_append.mp hi).elim (lin_agree b1 a i) (lin_agree b2 a i)
    · exact lin_agree b3 a i hi
  · obtain ⟨b1, b2, b3, b4⟩ := hw.2.2.1 r hr
    refine (SlabCall.mul_sat_congr fun i hi => ?_).mpr (h3 r hr)
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact (List.mem_append.mp hi).elim (lin_agree b1 a i) (lin_agree b2 a i)
      · exact lin_agree b3 a i hi
    · exact lin_agree b4 a i hi
  · have := (hw.2.2.2.2 r hr).1
    rw [ht] at this
    exact absurd this (Nat.not_lt_zero _)

/-- The words that the compiler's order computes from the arguments and the state before. -/
def slabRun (c : SlabCall.Circuit) (ds : List SlabCall.Def) (inputs : List (BitVec 64)) : Nat → BitVec 64 :=
  c.run (fun _ => none) ds fun i => inputs.getD i 0#64

/-- The same words, each computed once and kept. -/
def runWords (c : SlabCall.Circuit) (ds : List SlabCall.Def) (inputs : List (BitVec 64)) : Array (BitVec 64) := c.runArray (fun _ => none) ds inputs

/-- **The array has the words of `slabRun`**, whatever the circuit, the order and the inputs are. -/
theorem runWords_eq_slabRun (c : SlabCall.Circuit) (ds : List SlabCall.Def) (inputs : List (BitVec 64)) :
    (fun i => (runWords c ds inputs).getD i 0#64) = slabRun c ds inputs := c.runArray_eq _ ds inputs

/-- **The run is the witness**: it satisfies the circuit exactly when the program accepts and leaves `post`. -/
theorem Program.compileSlab_witness (h : p.compileSlab N L = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * L.length)
    (ha : as.length = L.args) (hp : pre.length = L.states) (hq : post.length = L.states) :
    c.Sat (as ++ pre ++ post) (slabRun c ds (as ++ pre)) ↔ p.meaning noCalls N (L.guest G as pre) = .ok (L.guest G as post) := by
  refine ⟨fun s => (compileSlab_iff_meaning h F hG ha hp hq).mp ⟨_, s⟩, fun m => ?_⟩
  obtain ⟨k, kc, kr⟩ := compileSlab_ok h
  obtain ⟨w, e1, e2, hs⟩ := k.complete F hG ha hp hq m
  have fn : SlabCall.FnOk c fun _ => none := fun _ _ _ _ r => nomatch r
  have ins : ∀ i ∈ List.range (L.args + L.states), (as ++ pre).getD i 0#64 = w i := fun i hi => by
    rw [← e1, ← e2, ← ToSlab.range_wordsAt]
    simp [List.mem_range.mp hi]
  have r := c.run_eq _ fn _ ds kr _ w (fun i => (as ++ pre).getD i 0#64) ((compileSlab_base h _ _).mpr hs) ins
  exact (compileSlab_base h _ _).mpr (sat_agree k.wf k.noTables (fun i hi => r i hi) hs)

/-- **The compiled check on the circuit's bytes** decides satisfaction, for circuits within the format. -/
theorem Program.compileSlab_check (h : p.compileSlab N L = .ok (c, ds)) (hf : c.base.FitsU32) (hz : Dsig.Verifier.SlbcLength.slbcSize c.base < 2 ^ 64 - 1)
    {v : List (BitVec 64)} (hv : v.length < 2 ^ 32) (w : Nat → BitVec 64) :
    Dsig.Verifier.SlbcCheckC.check (Dsig.Verifier.SlbcCheckCSound.M ⟨Slbc.toL (encodeSlabCircuitSlbc c.base), w, v⟩)
        (UInt64.ofNat (Slbc.toL (encodeSlabCircuitSlbc c.base)).length) (UInt64.ofNat v.length) = true ↔ c.Sat v w := by
  rw [compileSlab_base h]
  exact Dsig.Verifier.SlbcLength.check_encode_iff_sat_of_size c.base v w hf (fun t ht => by rw [(compileSlab_ok h).1.noTables] at ht; cases ht) hz hv

/-- **What a prover computes passes the check exactly when the program accepts**: the array's words, the circuit's bytes and
the compiled check, on the public words of a call. -/
theorem Program.compileSlab_runWords (h : p.compileSlab N L = .ok (c, ds)) (F : Flat G) (hG : G.input.data.size = 8 * L.length) (ha : as.length = L.args)
    (hp : pre.length = L.states) (hq : post.length = L.states) (hf : c.base.FitsU32) (hz : Dsig.Verifier.SlbcLength.slbcSize c.base < 2 ^ 64 - 1)
    (hv : (as ++ pre ++ post).length < 2 ^ 32) :
    Dsig.Verifier.SlbcCheckC.check (Dsig.Verifier.SlbcCheckCSound.M ⟨Slbc.toL (encodeSlabCircuitSlbc c.base), fun i => (runWords c ds (as ++ pre)).getD i 0#64, as ++ pre ++ post⟩)
        (UInt64.ofNat (Slbc.toL (encodeSlabCircuitSlbc c.base)).length) (UInt64.ofNat (as ++ pre ++ post).length) = true ↔
      p.meaning noCalls N (L.guest G as pre) = .ok (L.guest G as post) := by
  rw [compileSlab_check h hf hz hv, runWords_eq_slabRun, compileSlab_witness h F hG ha hp hq]
end

/-! ## More rounds -/

theorem turns_mono {f f' : (Env → GuestMem → End) → Env → GuestMem → End}
    (h : ∀ a a', (∀ e m, a e m ≠ .done .more → a' e m = a e m) → ∀ e m, f a e m ≠ .done .more → f' a' e m = f a e m) :
    ∀ n n', n ≤ n' → ∀ e m, turns f n e m ≠ .done .more → turns f' n' e m = turns f n e m
  | 0, _, _, _, _, d => absurd rfl d
  | n + 1, 0, l, _, _, _ => absurd l (by omega)
  | n + 1, n' + 1, l, e, m, d => h _ _ (turns_mono h n n' (by omega)) e m d

/-- A statement whose loops come to their ends does the same with more rounds. -/
theorem S.eval_mono (R : Runtime) {N N' : Nat} (h : N ≤ N') : ∀ (s : S) (e : Env) (m : GuestMem), s.eval R N e m ≠ .done .more → s.eval R N' e m = s.eval R N e m
  | .skip, _, _, _ | .set _ _, _, _, _ | .st _ _ _ _, _, _, _ | .req _ _, _, _, _ | .sys _ _ _, _, _, _ | .accept, _, _, _ | .reject _, _, _, _ => rfl
  | .seq a b, e, m, d => by
    simp only [S.eval] at d ⊢
    cases c : a.eval R N e m with
    | next e1 m1 =>
      rw [c] at d
      rw [a.eval_mono R h e m (by rw [c]; exact fun x => nomatch x), c]
      exact b.eval_mono R h e1 m1 d
    | done r =>
      rw [c] at d
      rw [a.eval_mono R h e m (by rw [c]; exact d), c]
  | .ite q t f, e, m, d => by
    simp only [S.eval] at d ⊢
    cases c : q.eval e m with
    | none => rfl
    | some v =>
      rw [c] at d
      cases v
      · exact f.eval_mono R h e m d
      · exact t.eval_mono R h e m d
  | .while q b, e, m, d => by
    simp only [S.eval] at d ⊢
    refine turns_mono (fun a a' ih e m d => ?_) N N' h e m d
    cases c : q.eval e m with
    | none => rfl
    | some v =>
      rw [c] at d
      cases v
      · rfl
      · dsimp only at d ⊢
        cases c2 : b.eval R N e m with
        | next e1 m1 =>
          rw [c2] at d
          rw [b.eval_mono R h e m (by rw [c2]; exact fun x => nomatch x), c2]
          exact ih e1 m1 d
        | done r =>
          rw [c2] at d
          rw [b.eval_mono R h e m (by rw [c2]; exact d), c2]
  | .repeat b q, e, m, d => by
    simp only [S.eval] at d ⊢
    refine turns_mono (fun a a' ih e m d => ?_) N N' h e m d
    cases c2 : b.eval R N e m with
    | next e1 m1 =>
      rw [c2] at d
      rw [b.eval_mono R h e m (by rw [c2]; exact fun x => nomatch x), c2]
      dsimp only at d ⊢
      cases c : q.eval e1 m1 with
      | none => rfl
      | some v =>
        rw [c] at d
        cases v
        · rfl
        · exact ih e1 m1 d
    | done r =>
      rw [c2] at d
      rw [b.eval_mono R h e m (by rw [c2]; exact d), c2]

theorem Program.meaning_mono (p : Program) (R : Runtime) {N N' : Nat} (h : N ≤ N') {m : GuestMem} (d : p.meaning R N m ≠ .more) :
    p.meaning R N' m = p.meaning R N m := by
  unfold Program.meaning S.meaning at d ⊢
  rw [p.body.eval_mono R h start m fun e => d (by rw [e]; rfl)]

/-! ## Checking the write locations before a run -/

open ToSlab (stepOf startSym cellsOf)
open Dsig.Compiler.WRegion.Slab (ones)

/-- Check the compiler's symbolic write list, including both words of
an unaligned store. No arguments or state values enter this test. -/
def Program.writesStateOnly (p : Program) (N : Nat) (L : Layout) : Bool :=
  match stepOf _ N p.body 0 (SlabLin.const ones) (startSym p L) { next := L.args + L.states } with
  | .ok (some (σ, _), _) => σ.mem.all fun e => decide (L[e.1]? = some .state)
  | _ => false

/-- Moving the boundary by one byte can touch a second word. -/
#tooth tooth_store_crosses_into_argument :
    let p : Program := ⟨1, .seq (.st .b2 vIn 7 (.lit 0x0102)) .accept⟩
    p.writesStateOnly 1 [.state, .state] = true ∧
    p.writesStateOnly 1 [.state, .arg] = false ∧
    p.writesStateOnly 1 [.state, .fix 0] = false := by decide +kernel

private theorem untouched_form {L : Layout} {i : Nat} (hi : L[i]? ≠ some .state) :
    ∀ O : ToSlab.Over, (∀ e ∈ O, L[e.1]? = some .state) → O.find i = none
  | [], _ => rfl
  | (k, v) :: os, h => by
    have ne : k ≠ i := by rintro rfl; exact hi (h _ List.mem_cons_self)
    rw [ToSlab.Over.find, ite_eq_right ne]
    exact untouched_form hi os (fun e he => h e (List.mem_cons_of_mem _ he))

/-- Read out the state cells of a word image that agrees at fixed and
argument positions. This also gives the state vector's exact length. -/
private theorem state_of_words :
    ∀ (L : Layout) (as pre ws : List (BitVec 64)), ws.length = L.length →
    (∀ i, i < L.length → L[i]? ≠ some .state → ws[i]? = (L.words as pre)[i]?) →
    ∃ post, post.length = L.states ∧ ws = L.words as post
  | [], _, _, [], _, _ => ⟨[], rfl, rfl⟩
  | [], _, _, _ :: _, h, _ => nomatch h
  | _ :: _, _, _, [], h, _ => nomatch h
  | c :: cs, as, pre, x :: xs, h, keep => by
    have l := Nat.succ.inj h
    have tail := fun (i : Nat) (hi : i < cs.length) (hc : cs[i]? ≠ some .state) =>
      keep (i + 1) (Nat.succ_lt_succ hi) hc
    cases c with
    | fix v =>
      have e : x = v.toBitVec := Option.some.inj (keep 0 (Nat.succ_pos _) (by simp))
      obtain ⟨post, len, rest⟩ := state_of_words cs as pre xs l tail
      exact ⟨post, len, by rw [e, rest]; rfl⟩
    | arg =>
      have e : x = as.headD 0#64 := Option.some.inj (keep 0 (Nat.succ_pos _) (by simp))
      obtain ⟨post, len, rest⟩ := state_of_words cs as.tail pre xs l tail
      exact ⟨post, len, by rw [e, rest]; rfl⟩
    | state =>
      obtain ⟨post, len, rest⟩ := state_of_words cs as pre.tail xs l tail
      exact ⟨x :: post, congrArg Nat.succ len, congrArg (x :: ·) rest⟩

/-- Accepted executions with the checked write locations leave a layout
image, with the fixed words and the original arguments intact. -/
theorem Program.state_of_writes {p : Program} {N : Nat} {L : Layout} {G M : GuestMem}
    {as pre : List (BitVec 64)} (safe : p.writesStateOnly N L = true)
    (F : Flat G) (hG : G.input.data.size = 8 * L.length) (ha : as.length = L.args)
    (hp : pre.length = L.states) (e : p.meaning noCalls N (L.guest G as pre) = .ok M) :
    ∃ post, post.length = L.states ∧ M = L.guest G as post := by
  unfold writesStateOnly at safe
  split at safe
  · rename_i σ t s steps
    obtain ⟨w, args, states, _, _, m⟩ :=
      ToSlab.run_complete (o := (some (σ, t), s)) steps rfl F hG ha hp e
    have before := ToSlab.cellsOf_eval w L 0 L.args
    rw [args, states] at before
    have size := ToSlab.cellsOf_length L 0 L.args
    obtain ⟨post, len, image⟩ := state_of_words L as pre (σ.list.map fun x => x.eval w)
      (by rw [List.length_map, ToSlab.Sym.list, ToSlab.list_length, size]) (by
        intro i hi ne
        have hi' : i < (cellsOf L 0 L.args).length := by rw [size]; exact hi
        have free := untouched_form ne σ.mem (fun v hv => of_decide_eq_true (List.all_eq_true.mp safe v hv))
        rw [← before, ToSlab.Sym.list, ToSlab.Over.list, List.getElem?_map, List.getElem?_map,
          List.getElem?_range hi', List.getElem?_map, List.getElem?_eq_getElem hi']
        simp [ToSlab.Over.at, free, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'])
    exact ⟨post, len, by rw [m.2, image]; rfl⟩
  · cases safe

/-! ## Both targets -/

section
variable {p : Program} {ro : ByteArray} {f : Compiled} {N : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
  {G : GuestMem} {as pre post : List (BitVec 64)} {h : SyscallHandler} {vm : VmState}

/-- **What the circuit admits, the file does**: from a witness on `as ++ pre ++ post`, the machine on the compiled file,
started on `as` and `pre`, ends with the accounts of `post`, or its units or steps run out, before the bound `f.tree.cost`
where the program calls no function. -/
theorem Program.runs_what_settles (hf : p.compile ro = .ok f) (hc : p.compileSlab N L = .ok (c, ds)) (hA : Answers h noCalls) (F : Flat G)
    (hG : G.input.data.size = 8 * L.length) (ha : as.length = L.args) (hp : pre.length = L.states) (hq : post.length = L.states)
    (b : Boot vm (L.guest G as pre)) {w : Nat → BitVec 64} (hs : c.Sat (as ++ pre ++ post) w) (k : Nat) :
    (∃ v, runFuel f.prog h k vm = .halt .ok v ∧ v.getReg 0 = 0 ∧ Alike v.mem (L.guest G as post)) ∨
      ((∃ v, runFuel f.prog h k vm = .halt .outOfCompute v) ∧ (f.tree.free = true → k < f.tree.cost N [] ∨ vm.cu.toInt < f.tree.cost N [])) := by
  have o := Program.compile_sound hf no_calls.1 hA b N
  rw [show p.meaning (fun _ _ _ => none) N (L.guest G as pre) = _ from (compileSlab_iff_meaning hc F hG ha hp hq).mp ⟨w, hs⟩] at o
  rcases o k with ⟨v, e1, e2, e3, _⟩ | o
  · exact .inl ⟨v, e1, e2, e3⟩
  · exact .inr o

/-- Where only state cells are written and the loop bound suffices, a successful
machine run determines the state vector. The circuit's own order computes
a witness for it, and a different vector has no witness. -/
theorem Program.settles_what_runs (hf : p.compile ro = .ok f) (hc : p.compileSlab N L = .ok (c, ds)) (hA : Answers h noCalls) (F : Flat G)
    (hG : G.input.data.size = 8 * L.length) (ha : as.length = L.args) (hp : pre.length = L.states) (safe : p.writesStateOnly N L = true)
    (b : Boot vm (L.guest G as pre)) (hN : p.meaning noCalls N (L.guest G as pre) ≠ .more) {k : Nat} {v : VmState}
    (r : runFuel f.prog h k vm = .halt .ok v) (z : v.getReg 0 = 0) :
    ∃ post, post.length = L.states ∧ Alike v.mem (L.guest G as post) ∧
      v.mem.input.data = (L.guest G as post).input.data ∧
      c.Sat (as ++ pre ++ post) (slabRun c ds (as ++ pre)) ∧
      ∀ other, other.length = L.states → other ≠ post → ¬ ∃ w, c.Sat (as ++ pre ++ other) w := by
  obtain ⟨m', e, al, _⟩ := Program.compile_only hf no_calls.1 hA b r z
  have e : p.meaning noCalls k (L.guest G as pre) = .ok m' := e
  have eN : p.meaning noCalls N (L.guest G as pre) = .ok m' := by
    rw [← p.meaning_mono noCalls (Nat.le_max_left N k) hN, p.meaning_mono noCalls (Nat.le_max_right N k) (by rw [e]; exact fun x => nomatch x), e]
  obtain ⟨post, hq, rfl⟩ := state_of_writes safe F hG ha hp eN
  exact ⟨post, hq, al, congrArg (·.data) al.input, (compileSlab_witness hc F hG ha hp hq).mpr eN,
    fun _ len ne => compileSlab_tampered hc F hG ha hp hq eN len ne⟩
end

#assert_std_axioms Program.compileSlab_iff_meaning Program.compileSlab_sound Program.compileSlab_refused Program.compileSlab_tampered
#assert_std_axioms tooth_store_crosses_into_argument Program.state_of_writes
#assert_std_axioms runWords_eq_slabRun Program.compileSlab_runWords Program.compileSlab_witness Program.compileSlab_check Program.runs_what_settles Program.settles_what_runs

end SolanaLift.Surface

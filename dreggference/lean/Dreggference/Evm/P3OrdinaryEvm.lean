-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSoundLocated
import Dreggference.Evm.P3OrdinaryFront
import Dsig.Tooth
import Dreggference.Evm.P3OrdinaryFetch
import Dreggference.Evm.P3OrdinarySound
import Dreggference.Evm.P3ExitSound

/-!
# The deployed ordinary interpreter returns the ordinary gates' share

`P3NativeOrdinary.progLayout addr (plan S) sb fb` is the contract the verifier calls for the
ordinary gates of relation `S`: S03 as `P3NativeOrdinary.prog addr (plan s03)`
(`progLayout _ _ 1104 1456`, deployed by `P3LocalLink`), ExitP as `progLayout _ (plan exitp) 984 1144`
(deployed by `ExitP.linkAt`).

`s03_frame` and `exitp_frame` are about the bytes `EvmProg.compile` gives for that program, run by
`Jaune.Frame.run` from the first byte on an empty stack: if the frame returns normally, its output
is exactly the two packed words of the ordinary gates' constant and matrix reading
(`ordConst`/`ordMatrix`, `exitConst`/`exitMatrix`; `P3OrdinarySound.program_ordinary`,
`P3ExitTape.exit_program_ordinary`), or else the bytes this run fetched from `addr` are a second
preimage of the tape `tape S` (`FetchCollides`: they are not the tape and have its Keccak-256).
Nothing is assumed
about the code at the book address `addr`: the fetch (`P3OrdinaryFetch.fetch_spec`) runs Jaune's
`STATICCALL` as it is and its digest check is what puts the tape in memory (`holds_of_digest`).
This is partial correctness: any exceptional halt, revert or fault is allowed, and gas is not
bounded.

The chain: `whole_s03` and `whole_exitp` state the same for `EvmProg.eval`'s statement evaluator
from an empty stack (`DslFetchCollides`). `whole_of_rest` composes the two call checks, `fetch_spec` and the theorems
for the rest (`s03_returns`, `exitp_returns`: from memory holding `tape S` at `0x30000`, the rest
after the fetch returns those words), and `Tactics.hoare_to_jaune_run` (on
`evmCompile_sound_jaune_exit`) carries the result to the bytes. `front_reached` also carries the
exceptional read to the exact Jaune frame at the byte offset immediately following the fetch.

Hypotheses, and who discharges them: `tight S = true` is evaluated on every build
(`P3Checks`); the
lengths of the points and the call-data layout `Calldata` (the transcript's points and `gamma` as
field elements, then the statement words, or for ExitP the 20 statement projections
`exitWords pub`) are the calling verifier's; `hc`, `hCode` say the frame runs the compiled
program.
-/

namespace Dreggference.Evm.P3OrdinaryEvm
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg
open Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3OrdinaryFront
open Dreggference.Evm.P3OrdinaryPublic (Le8)
open Dreggference.Evm.P3WideRead (Limbs)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_add rep_inj)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.ViewCall (rd)
open Dreggference.Evm.P3OrdinaryFetch
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

/-- `tight`, which the build evaluates, includes `fits`. -/
theorem fits_of_tight {S : Shape} (h : tight S = true) :
    fitsOf S.inputCount (pubStart S) (program S) = true := by
  unfold tight at h
  unfold program
  generalize (compile S).run {} = r at h ⊢
  obtain ⟨⟨bits, c, m⟩, dag⟩ := r
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem two (x : F) : add x x = zero := rep_inj (by rw [rep_add, Nat.xor_self, rep_zero])

/-- **The call data of the ordinary interpreter**: the field elements `xs` from byte 0, 24 bytes
each as three little-endian limbs, then the statement words `ws`, eight little-endian bytes each. -/
def Calldata (cd : Bytes) (xs : List F) (ws : List (BitVec 64)) : Prop :=
  (∀ i, i < xs.length → Limbs cd (24 * i) (xs.getD i zero)) ∧
    ∀ i, i < ws.length → Le8 cd (24 * xs.length + 8 * i) (ws.getD i 0#64).toNat

/-- The statement projection of a shape: `wordVal` of a statement word is the sum the interpreter
forms from the bit-weight registers. -/
theorem proj_den {S : Shape} (hS : S.Ok) (inp : Nat → F) (hi : Inputs inp) (c : BitVec 64) :
    total ((List.range 64).map fun b => mul (bitVal (c.getLsbD b)) (tab ((S.uNodes.take 6).map inp) b)) =
      total ((List.range 64).map fun b =>
        mul (bitVal (c.toNat.testBit b)) (den S.inputCount (program S).ops inp (bitReg (program S) b))) := by
  have h := (program_den hS two inp hi).2.2
  refine total_map_congr fun b hb => ?_
  rw [List.mem_range] at hb
  congr 1
  unfold bitReg
  split
  · rw [(h b (by omega)).1]
  · rw [(h (b - 32) (by omega)).2, show 32 + (b - 32) = b by omega]

/-! ## The whole program -/

/-- What `progLayout addr plan sb fb` runs before it reads the tape: the two call checks and the fetch. -/
def front (addr size digest fb : Nat) : EvmStmt :=
  .seq (P3NativeOrdinary.need (EvmDsl.eIsZero EvmDsl.eCallvalue))
    (.seq (P3NativeOrdinary.need (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat fb)))
      (P3NativeOrdinary.fetch addr size digest))

/-- The `size` bytes at `0x30000` once the run from `s` has passed `front`, if it gets past it: what the
code at `addr` returned to this run. -/
def fetched (ctx : CallContext) (addr size digest fb : Nat) (s : Frame.State) : Option Bytes :=
  match evalStmt P3Wide.fns ctx P3Wide.fns.size (front addr size digest fb) 0 s with
  | .cont t => some (rd (mb t.machine.memory) 0x30000 (size % 2 ^ 256))
  | .halt _ => none

/-- **The run from `s` fetched a second preimage of `x`**: the bytes the code at `addr` returned to it
(`fetched`) are not `x` and have its Keccak-256. -/
def DslFetchCollides (ctx : CallContext) (addr size digest fb : Nat) (s : Frame.State) (x : Bytes) : Prop :=
  match fetched ctx addr size digest fb s with
  | some y => y ≠ x ∧ Bytes.keccak y = Bytes.keccak x
  | none => False

/-- The exception in the bytecode theorem. The start and the state at the exact
end of the emitted prefix are connected by Jaune steps, including the completed call. -/
def CollisionAt (ctx : CallContext) (addr size digest fb : Nat) (s : Frame.State) (x : Bytes)
    (t : Frame.State) : Prop :=
  evalStmt P3Wide.fns ctx P3Wide.fns.size (front addr size digest fb) 0 s = .cont t ∧
    RunPrefix ⟨0, ctx, s⟩ ⟨stmtByteSize (front addr size digest fb), ctx, t⟩ ∧
    rd (mb t.machine.memory) 0x30000 (size % 2 ^ 256) ≠ x ∧
    Bytes.keccak (rd (mb t.machine.memory) 0x30000 (size % 2 ^ 256)) = Bytes.keccak x

def FetchCollides (ctx : CallContext) (addr size digest fb : Nat) (s : Frame.State) (x : Bytes) : Prop :=
  ∃ t, CollisionAt ctx addr size digest fb s x t

/-- The same reached frame continues to the supplied ordinary output and exit state. -/
def FinishedCollision (ctx : CallContext) (addr size digest fb : Nat) (s : Frame.State) (x out : Bytes)
    (final : Frame.State) : Prop :=
  ∃ t, CollisionAt ctx addr size digest fb s x t ∧
    Frame.run ⟨stmtByteSize (front addr size digest fb), ctx, t⟩ = .ok (.finished out final)

theorem FetchCollides.finished {ctx : CallContext} {addr size digest fb : Nat} {s : Frame.State}
    {x out : Bytes} {final : Frame.State}
    (h : FetchCollides ctx addr size digest fb s x)
    (hr : Frame.run ⟨0, ctx, s⟩ = .ok (.finished out final)) :
    FinishedCollision ctx addr size digest fb s x out final := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, ht.2.1.run_eq.symm.trans hr⟩

/-- The front of either deployed layout is the first three statements of the main body. -/
theorem front_reached {addr sb fb : Nat} {p : P3NativeOrdinary.Plan} {code : ByteArray}
    {ctx : CallContext} {s t : Frame.State}
    (hc : (P3NativeOrdinary.progLayout addr p sb fb).compile = .ok code)
    (hCode : ctx.code = code) (hEmpty : s.machine.stack = [])
    (he : evalStmt P3Wide.fns ctx P3Wide.fns.size (front addr p.size p.digest fb) 0 s = .cont t) :
    RunPrefix ⟨0, ctx, s⟩ ⟨stmtByteSize (front addr p.size p.digest fb), ctx, t⟩ := by
  have h := Located.of_compile hc hCode hEmpty
  change Located P3Wide.fns ctx 0 (.seq (P3NativeOrdinary.need (EvmDsl.eIsZero EvmDsl.eCallvalue))
    (.seq (P3NativeOrdinary.need (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat fb)))
      (.seq (P3NativeOrdinary.fetch addr p.size p.digest)
        (rest 3 (P3NativeOrdinary.progLayout addr p sb fb).main)))) s at h
  have hp := h.assoc.assoc.left
  unfold front at he ⊢
  rw [← P3OrdinaryFront.eval_assoc] at he
  simpa only [Nat.zero_add, stmtByteSize, Nat.add_assoc] using hp.advance he

theorem fetched_in_run {addr sb fb : Nat} {p : P3NativeOrdinary.Plan} {code : ByteArray}
    {ctx : CallContext} {s : Frame.State} {x : Bytes}
    (hc : (P3NativeOrdinary.progLayout addr p sb fb).compile = .ok code)
    (hCode : ctx.code = code) (hEmpty : s.machine.stack = [])
    (hk : DslFetchCollides ctx addr p.size p.digest fb s x) :
    FetchCollides ctx addr p.size p.digest fb s x := by
  unfold DslFetchCollides fetched at hk
  cases he : evalStmt P3Wide.fns ctx P3Wide.fns.size (front addr p.size p.digest fb) 0 s with
  | halt _ => rw [he] at hk; exact False.elim hk
  | cont t =>
    rw [he] at hk
    exact ⟨t, he, front_reached hc hCode hEmpty he, hk⟩

/-- A second state with a different tape cannot supply the exception for a run
whose actual read returned the registered bytes. -/
#tooth matching_fetch_excludes_exception :
    ∀ {addr size digest fb : Nat} {ctx : CallContext} {s : Frame.State} {x : Bytes},
      fetched ctx addr size digest fb s = some x → ¬ FetchCollides ctx addr size digest fb s x := by
  rintro addr size digest fb ctx s x h ⟨t, he, _, hne, _⟩
  unfold fetched at h
  rw [he] at h
  exact hne (Option.some.inj h)

private theorem no_progress_after_exit {ctx : CallContext} {s t : Frame.State} {e : Frame.Exit}
    {a b c : EvmStmt} (hs : Jaune.step ⟨0, ctx, s⟩ = .ok (.exit e))
    (hp : RunPrefix ⟨0, ctx, s⟩ ⟨stmtByteSize (.seq (.seq a b) c), ctx, t⟩)
    (ha : stmtByteSize a > 0) : False := by
  have hpc : stmtByteSize (.seq (.seq a b) c) = 0 :=
    congrArg Frame.Running.pc (hp.eq_of_exit hs)
  rw [stmtByteSize, stmtByteSize] at hpc
  omega

/-- A structured fetch alone cannot justify an exception when the deployed
frame stopped immediately, before reaching the end of the fetch. -/
#tooth stopped_frame_excludes_exception :
    ∀ {ctx : CallContext} {s : Frame.State} {e : Frame.Exit},
      Jaune.step ⟨0, ctx, s⟩ = .ok (.exit e) →
        ∀ addr size digest fb x, ¬ FetchCollides ctx addr size digest fb s x := by
  rintro ctx s e hs addr size digest fb x ⟨t, _, hp, _⟩
  unfold front P3NativeOrdinary.need EvmDsl.require EvmDsl.unlessDo at hp
  exact no_progress_after_exit hs hp (by decide)

#assert_std_axioms no_progress_after_exit
#assert_std_axioms FetchCollides.finished front_reached fetched_in_run
  matching_fetch_excludes_exception stopped_frame_excludes_exception

theorem eval_seq {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat} (a b : EvmStmt) (s : Frame.State) :
    evalStmt fns ctx rank (.seq a b) hidden s =
      match evalStmt fns ctx rank a hidden s with
      | .halt r => .halt r
      | .cont m => evalStmt fns ctx rank b hidden m := by
  simp only [evalStmt]
  cases evalStmt fns ctx rank a hidden s <;> rfl

theorem size_lt {p : Program} {n0 q : Nat} (wf : WF p n0 q) : (encode p).size < 2 ^ 256 := by
  have h := tapeEnd_le p
  have h2 := wf.all.1.2.2.2
  unfold tapeEnd at h
  have : (encode p).size ≤ 6 * 16383 + 2 := by omega
  exact Nat.lt_of_le_of_lt this (by decide)

theorem plan_digest (n0 : Nat) (p : Program) :
    (planOf n0 p).digest % 2 ^ 256 = (Bytes.keccak (bs (encode p))).toNat := by
  show (keccak256Word (encode p).data.toList).toNat % 2 ^ 256 = _
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  exact Jaune.WordRepresentation.encode_toNat _

/-- Bytes whose Keccak-256 is the plan's digest are the tape, unless these bytes are a second
preimage of the tape. -/
theorem holds_of_digest {p : Program} {n0 q : Nat} (wf : WF p n0 q) {F : Nat → UInt8}
    (hk : ¬ (rd F 0x30000 ((planOf n0 p).size % 2 ^ 256) ≠ bs (encode p) ∧
      Bytes.keccak (rd F 0x30000 ((planOf n0 p).size % 2 ^ 256)) = Bytes.keccak (bs (encode p))))
    (h : (Bytes.keccak (rd F 0x30000 ((planOf n0 p).size % 2 ^ 256))).toNat =
      (planOf n0 p).digest % 2 ^ 256) :
    Holds F 0x30000 (bs (encode p)) := by
  have hs : (planOf n0 p).size % 2 ^ 256 = (bs (encode p)).length := by
    rw [bs_length]; exact Nat.mod_eq_of_lt (size_lt wf)
  rw [hs, plan_digest n0 p] at h
  have he := U256.toNat_inj _ _ h
  rw [hs] at hk
  exact Classical.byContradiction fun hne => hk ⟨hne, he⟩

theorem returns_revert (out : Bytes) (o : Except Fault Frame.Exit) (h : IsRevertOrHalt o) :
    Returns out o := by
  match o, h with
  | .ok (.reverted _ _), _ => trivial
  | .ok (.halted _ _), _ => trivial

theorem returns_obs (out : Bytes) (e₁ e₂ : Except Fault Frame.Exit) (h : ExitObsEq e₁ e₂)
    (h2 : Returns out e₂) : Returns out e₁ := by
  match e₁, e₂, h with
  | .error _, _, _ => trivial
  | .ok (.reverted _ _), _, _ => trivial
  | .ok (.halted _ _), _, _ => trivial
  | .ok (.finished o₁ _), .ok (.finished o₂ _), h => exact h.1.trans h2

/-- Executing the two call checks and the tape fetch verifies the digest of
the bytes at the return window before control reaches the interpreter. -/
theorem front_result (ctx : CallContext) (addr size digest fb : Nat) (out : Bytes)
    {s : Frame.State} (hs : s.machine.stack = []) :
    match evalStmt P3Wide.fns ctx P3Wide.fns.size (front addr size digest fb) 0 s with
    | .cont t => t.machine.stack = [] ∧
        (Bytes.keccak (rd (mb t.machine.memory) 0x30000 (size % 2 ^ 256))).toNat = digest % 2 ^ 256
    | .halt o => Returns out o := by
  have hR := returns_haltOk out
  have hE := returns_error out
  have hRev := returns_revert out
  have hfront : EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line s.world (mb s.machine.memory) [])
      (fun t => t.machine.stack = [] ∧ (Bytes.keccak (rd (mb t.machine.memory) 0x30000
        (size % 2 ^ 256))).toNat = digest % 2 ^ 256)
      (Returns out) (front addr size digest fb) := by
    refine hoare_seq (need_any hR hRev ?_) (hoare_seq (need_any hR hRev ?_) (fetch_line hR hE hRev _ _ _))
    · exact hoare_seq (line_callvalue hR []) (hoare_ex fun v => hoare_weaken (fun _ h => h)
        (fun t h => ⟨_, h⟩) (fun _ h => h)
        (prun_sound hR (.prim (.coreOp 0x15)) (σ := (mb s.machine.memory, [if v = 0 then 1 else 0])) rfl))
    · exact line_bin_ctx hR (fun st => line_calldatasize hR st)
        (fun a c st => pcore_bin _ _ 0x14 (.inl rfl) a c st) []
  exact hfront s ⟨rfl, rfl, by rw [hs]; rfl⟩

/-- A continuing fetch of bytes other than the registered tape already establishes
the exception. The digest equality follows from the checks performed by `front`. -/
theorem dsl_collision_of_wrong_read {ctx : CallContext} {addr n0 fb : Nat} {p : Program}
    {s t : Frame.State} (hs : s.machine.stack = [])
    (he : evalStmt P3Wide.fns ctx P3Wide.fns.size
      (front addr (planOf n0 p).size (planOf n0 p).digest fb) 0 s = .cont t)
    (hne : rd (mb t.machine.memory) 0x30000 ((planOf n0 p).size % 2 ^ 256) ≠ bs (encode p)) :
    DslFetchCollides ctx addr (planOf n0 p).size (planOf n0 p).digest fb s (bs (encode p)) := by
  have h := front_result ctx addr (planOf n0 p).size (planOf n0 p).digest fb (bs (encode p)) hs
  rw [he] at h
  obtain ⟨_, hcheck⟩ := h
  unfold DslFetchCollides fetched
  rw [he]
  exact ⟨hne, U256.toNat_inj _ _ (hcheck.trans (plan_digest n0 p))⟩

#assert_std_axioms plan_digest front_result dsl_collision_of_wrong_read holds_of_digest

/-- **From the first instruction.** Given what the program does after the fetch from any memory
holding the tape, the whole of `progLayout` from an empty stack returns the same words, or halts
exceptionally or reverts, unless the bytes the run fetched are a second preimage of the tape
(`DslFetchCollides`). The two call checks and the fetch are run as they are: the fetch's digest check
is what places the tape in memory. -/
theorem whole_of_rest {p : Program} {n0 q : Nat} (wf : WF p n0 q)
    {ctx : CallContext} (addr sb fb : Nat) {out : Bytes}
    (hrest : ∀ (w : World) (T : Nat → UInt8), Holds T 0x30000 (bs (encode p)) →
      EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Above T F)
        (fun _ => False) (Returns out) (rest 3 (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main)) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0
      (fun s => s.machine.stack = [] ∧
        ¬ DslFetchCollides ctx addr (planOf n0 p).size (planOf n0 p).digest fb s (bs (encode p)))
      (fun _ => False) (Returns out) (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main := by
  intro s ⟨hs, hnc⟩
  have e : evalStmt P3Wide.fns ctx P3Wide.fns.size (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main 0 s =
      evalStmt P3Wide.fns ctx P3Wide.fns.size (.seq (front addr (planOf n0 p).size (planOf n0 p).digest fb)
        (rest 3 (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main)) 0 s := by
    show evalStmt _ _ _ (.seq (P3NativeOrdinary.need (EvmDsl.eIsZero EvmDsl.eCallvalue))
      (.seq (P3NativeOrdinary.need (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat fb)))
        (.seq (P3NativeOrdinary.fetch addr (planOf n0 p).size (planOf n0 p).digest)
          (rest 3 (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main)))) _ _ = _
    exact ((P3OrdinaryFront.eval_assoc _ _ _ s).trans
      (P3OrdinaryFront.eval_right _ (fun t => P3OrdinaryFront.eval_assoc _ _ _ t) s)).symm
  have h1 := front_result ctx addr (planOf n0 p).size (planOf n0 p).digest fb out hs
  show match evalStmt P3Wide.fns ctx P3Wide.fns.size (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main 0 s
    with | .cont _ => False | .halt o => Returns out o
  rw [e, eval_seq]
  cases hEv : evalStmt P3Wide.fns ctx P3Wide.fns.size (front addr (planOf n0 p).size (planOf n0 p).digest fb) 0 s with
  | halt o => rw [hEv] at h1; exact h1
  | cont t =>
    rw [hEv] at h1
    obtain ⟨ht, hkk⟩ := h1
    have hnc' : ¬ (rd (mb t.machine.memory) 0x30000 ((planOf n0 p).size % 2 ^ 256) ≠ bs (encode p) ∧
        Bytes.keccak (rd (mb t.machine.memory) 0x30000 ((planOf n0 p).size % 2 ^ 256)) =
          Bytes.keccak (bs (encode p))) :=
      fun c => hnc (dsl_collision_of_wrong_read hs hEv c.1)
    exact hrest t.world (mb t.machine.memory) (holds_of_digest wf hnc' hkk) t
      ⟨_, ⟨rfl, rfl, by rw [ht]; rfl⟩, fun _ _ => rfl⟩

#assert_std_axioms whole_of_rest

section S03
variable {ctx : CallContext} {w : World}

theorem inputs_scalar (u v : List F) (g : F) (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23)
    (i : Nat) (hi : i < 46) : inputs u v g pub (2 + i) = (u ++ v ++ [g]).getD i zero := by
  unfold inputs
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : 2 + i < 24
  · rw [if_pos h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      show 2 + i - 2 = i by omega]
  · rw [if_neg h1]
    by_cases h2 : 2 + i < 47
    · rw [if_pos h2, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hu,
        show 2 + i - 24 = i - 22 by omega]
    · rw [if_neg h2, if_pos (by omega), List.getElem?_append_right (by simp; omega)]
      simp [hu, hv, show i = 45 by omega]

/-- **S03.** After the fetch, `progLayout _ (plan s03) 1104 1456` returns, or halts exceptionally,
the packed words of the ordinary S03 gates' constant `ordConst pub u g` and matrix reading
`ordMatrix pub u g (v.take 22)`, for the gate point `u`, the table point `v`, `gamma` and the 44
statement words in the call data. -/
theorem s03_returns (ht : tight s03 = true) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) (hpub : pub.length = 44)
    (T : Nat → UInt8) (htape : P3OrdinaryProg.Holds T 0x30000 (bs (tape s03))) (hcd : Calldata ctx.calldata (u ++ v ++ [g]) pub)
    (addr : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Above T F) (fun _ => False)
      (Returns (word (rep (ordConst pub u g)) ++ word (rep (ordMatrix pub u g (v.take 22)))))
      (rest 3 (P3NativeOrdinary.progLayout addr (plan s03) 1104 1456).main) := by
  obtain ⟨hc, hm⟩ := program_ordinary two u v g pub hu hv
  rw [← hc, ← hm]
  have hlen : (u ++ v ++ [g]).length = 46 := by simp [hu, hv]
  have hi : Inputs (inputs u v g pub) := inputs_lawful u v g pub
  have hf := fits_of_tight ht
  rw [show s03.inputCount = 92 from rfl, show pubStart s03 = 48 from rfl] at hf
  have wf : WF (program s03) 92 48 := ⟨program_reads s03_ok, hf⟩
  have ht' : P3OrdinaryProg.Holds T 0x30000 (bs (encode (program s03))) := htape
  have hl : ∀ i, i < 1104 / 24 → Limbs ctx.calldata (24 * i) (inputs u v g pub (2 + i)) := fun i hi' => by
    rw [inputs_scalar u v g pub hu hv i hi']; exact hcd.1 i (by rw [hlen]; exact hi')
  have hcd' : ∀ i, i < 44 → Le8 ctx.calldata (1104 + 8 * i) ((pub.getD i 0#64).toNat) := fun i hi' => by
    have := hcd.2 i (by rw [hpub]; exact hi'); rwa [hlen] at this
  have hproj : ∀ i, i < 44 → inputs u v g pub (2 + 1104 / 24 + i) = total ((List.range 64).map fun b =>
      mul (bitVal (((pub.getD i 0#64).toNat).testBit b)) (den 92 (program s03).ops (inputs u v g pub)
        (bitReg (program s03) b))) := fun i hi' => by
    have pd := proj_den s03_ok _ hi (pub.getD i 0#64)
    rw [show s03.inputCount = 92 from rfl] at pd
    rw [← pd]
    unfold inputs
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 2 + 1104 / 24 + i - 48 = i from by omega, ← uLoV_inputs u v g pub hu]
    rfl
  have h := after_fetch (program s03) 92 (inputs u v g pub) T 1104 44 (fun i => (pub.getD i 0#64).toNat) addr
    wf rfl ht' (by decide) rfl rfl hl hcd' hproj (by decide) (ctx := ctx) (w := w)
  rw [show plan s03 = planOf 92 (program s03) from rfl]
  exact h

#assert_std_axioms s03_returns

/-- **S03, the whole program.** From an empty stack, `P3NativeOrdinary.prog addr (plan s03)` (the
contract `P3LocalLink` deploys, `progLayout addr (plan s03) 1104 1456`) returns the packed words
of the ordinary S03 gates' constant and matrix reading, or halts exceptionally or reverts,
whatever the code at `addr`, unless the bytes the run fetched are a second preimage of `tape s03`. -/
theorem whole_s03 (ht : tight s03 = true) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) (hpub : pub.length = 44)
    (hcd : Calldata ctx.calldata (u ++ v ++ [g]) pub) (addr : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => s.machine.stack = [] ∧
        ¬ DslFetchCollides ctx addr (plan s03).size (plan s03).digest 1456 s (bs (tape s03))) (fun _ => False)
      (Returns (word (rep (ordConst pub u g)) ++ word (rep (ordMatrix pub u g (v.take 22)))))
      (P3NativeOrdinary.prog addr (plan s03)).main := by
  have hf := fits_of_tight ht
  rw [show s03.inputCount = 92 from rfl, show pubStart s03 = 48 from rfl] at hf
  have wf : WF (program s03) 92 48 := ⟨program_reads s03_ok, hf⟩
  exact whole_of_rest wf addr 1104 1456 fun w T htape =>
    s03_returns ht u v g pub hu hv hpub T htape hcd addr (w := w)

/-- **S03 on the deployed bytes.** For the bytes `code` that `EvmProg.compile` gives for
`P3NativeOrdinary.prog addr (plan s03)`, a Jaune frame running `code` from the first byte on an
empty stack, with the call data laid out as `Calldata`, returns exactly
`word (rep (ordConst pub u g)) ++ word (rep (ordMatrix pub u g (v.take 22)))` if it returns
normally, or else the bytes this run fetched from `addr` are a second preimage of `tape s03`
(`FetchCollides`). -/
theorem s03_frame (ht : tight s03 = true) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) (hpub : pub.length = 44)
    (hcd : Calldata ctx.calldata (u ++ v ++ [g]) pub) (addr : Nat) (code : ByteArray)
    (hc : (P3NativeOrdinary.prog addr (plan s03)).compile = .ok code) (hCode : ctx.code = code)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Returns (word (rep (ordConst pub u g)) ++ word (rep (ordMatrix pub u g (v.take 22))))
        (Frame.run ⟨0, ctx, s⟩) ∨ FetchCollides ctx addr (plan s03).size (plan s03).digest 1456 s (bs (tape s03)) := by
  by_cases hk : DslFetchCollides ctx addr (plan s03).size (plan s03).digest 1456 s (bs (tape s03))
  · exact .inr (fetched_in_run (sb := 1104) hc hCode hEmpty hk)
  · exact .inl (Tactics.hoare_to_jaune_run hc hCode (returns_obs _) (fun _ h => h.elim)
      (whole_s03 ht u v g pub hu hv hpub hcd addr) s hEmpty ⟨hEmpty, hk⟩)

#assert_std_axioms whole_s03 s03_frame

end S03

section ExitP
open Dreggference.Evm.P3ExitTape (exitp exitp_ok exitInputs exitConst exitMatrix exit_program_ordinary)
open Dreggference.Evm.P3ExitGraph (projections)
variable {ctx : CallContext} {w : World}

theorem exit_scalar (u v : List F) (g : F) (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (i : Nat) (hi : i < 41) : exitInputs u v g pub (2 + i) = (u ++ v ++ [g]).getD i zero := by
  unfold exitInputs
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : 2 + i < 22
  · rw [if_pos h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      show 2 + i - 2 = i by omega]
  · rw [if_neg h1]
    by_cases h2 : 2 + i < 42
    · rw [if_pos h2, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hu,
        show 2 + i - 22 = i - 20 by omega]
    · rw [if_neg h2, if_pos (by omega), List.getElem?_append_right (by simp; omega)]
      simp [hu, hv, show i = 40 by omega]

/-- The 20 statement projections, the words the ExitP call data carries. -/
def exitWords (pub : List (BitVec 64)) : List (BitVec 64) := (List.range 20).map (projections pub)

/-- **ExitP.** After the fetch, `progLayout _ (plan exitp) 984 1144` returns, or halts
exceptionally, the packed words of the ordinary ExitP gates' constant `exitConst pub u g` and matrix
reading `exitMatrix pub u g v`, for the gate point `u`, the table point `v`, `gamma` and the 20
statement projections `exitWords pub` in the call data. -/
theorem exitp_returns (ht : tight exitp = true) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (T : Nat → UInt8) (htape : P3OrdinaryProg.Holds T 0x30000 (bs (tape exitp)))
    (hcd : Calldata ctx.calldata (u ++ v ++ [g]) (exitWords pub)) (addr : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Above T F) (fun _ => False)
      (Returns (word (rep (exitConst pub u g)) ++ word (rep (exitMatrix pub u g v))))
      (rest 3 (P3NativeOrdinary.progLayout addr (plan exitp) 984 1144).main) := by
  obtain ⟨hc, hm⟩ := exit_program_ordinary two u v g pub hu hv
  rw [← hc, ← hm]
  have hlen : (u ++ v ++ [g]).length = 41 := by simp [hu, hv]
  have hi : Inputs (exitInputs u v g pub) := P3ExitTape.inputs_lawful u v g pub
  have hf := fits_of_tight ht
  rw [show exitp.inputCount = 63 from rfl, show pubStart exitp = 43 from rfl] at hf
  have wf : WF (program exitp) 63 43 := ⟨program_reads exitp_ok, hf⟩
  have ht' : P3OrdinaryProg.Holds T 0x30000 (bs (encode (program exitp))) := htape
  have hl : ∀ i, i < 984 / 24 → Limbs ctx.calldata (24 * i) (exitInputs u v g pub (2 + i)) := fun i hi' => by
    rw [exit_scalar u v g pub hu hv i hi']; exact hcd.1 i (by rw [hlen]; exact hi')
  have hcd' : ∀ i, i < 20 → Le8 ctx.calldata (984 + 8 * i) (((exitWords pub).getD i 0#64).toNat) :=
    fun i hi' => by
      have := hcd.2 i (by simp [exitWords]; exact hi'); rwa [hlen] at this
  have hproj : ∀ i, i < 20 → exitInputs u v g pub (2 + 984 / 24 + i) = total ((List.range 64).map fun b =>
      mul (bitVal ((((exitWords pub).getD i 0#64).toNat).testBit b)) (den 63 (program exitp).ops
        (exitInputs u v g pub) (bitReg (program exitp) b))) := fun i hi' => by
    have pd := proj_den exitp_ok _ hi ((exitWords pub).getD i 0#64)
    rw [show exitp.inputCount = 63 from rfl] at pd
    rw [← pd]
    have hw : (exitWords pub).getD i 0#64 = projections pub i := by
      simp only [exitWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some]
    unfold exitInputs
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 2 + 984 / 24 + i - 43 = i from by omega, ← P3ExitTape.uLoV_inputs u v g pub hu, hw]
    rfl
  have h := after_fetch (program exitp) 63 (exitInputs u v g pub) T 984 20
    (fun i => ((exitWords pub).getD i 0#64).toNat) addr wf rfl ht' (by decide) rfl rfl hl hcd' hproj (by decide)
    (ctx := ctx) (w := w)
  rw [show plan exitp = planOf 63 (program exitp) from rfl]
  exact h

#assert_std_axioms exitp_returns

/-- **ExitP, the whole program.** From an empty stack, `progLayout addr (plan exitp) 984 1144` (the
`exit_ordinary` contract `ExitP.linkAt` deploys) returns the packed words of the ordinary
ExitP gates' constant and matrix reading, or halts exceptionally or reverts, whatever the code at
`addr`, unless the bytes the run fetched are a second preimage of `tape exitp`. -/
theorem whole_exitp (ht : tight exitp = true) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (hcd : Calldata ctx.calldata (u ++ v ++ [g]) (exitWords pub)) (addr : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => s.machine.stack = [] ∧
        ¬ DslFetchCollides ctx addr (plan exitp).size (plan exitp).digest 1144 s (bs (tape exitp))) (fun _ => False)
      (Returns (word (rep (exitConst pub u g)) ++ word (rep (exitMatrix pub u g v))))
      (P3NativeOrdinary.progLayout addr (plan exitp) 984 1144).main := by
  have hf := fits_of_tight ht
  rw [show exitp.inputCount = 63 from rfl, show pubStart exitp = 43 from rfl] at hf
  have wf : WF (program exitp) 63 43 := ⟨program_reads exitp_ok, hf⟩
  exact whole_of_rest wf addr 984 1144 fun w T htape =>
    exitp_returns ht u v g pub hu hv T htape hcd addr (w := w)

/-- **ExitP on the deployed bytes**: the counterpart of `s03_frame`. -/
theorem exitp_frame (ht : tight exitp = true) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (hcd : Calldata ctx.calldata (u ++ v ++ [g]) (exitWords pub)) (addr : Nat) (code : ByteArray)
    (hc : (P3NativeOrdinary.progLayout addr (plan exitp) 984 1144).compile = .ok code)
    (hCode : ctx.code = code) (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Returns (word (rep (exitConst pub u g)) ++ word (rep (exitMatrix pub u g v)))
        (Frame.run ⟨0, ctx, s⟩) ∨ FetchCollides ctx addr (plan exitp).size (plan exitp).digest 1144 s (bs (tape exitp)) := by
  by_cases hk : DslFetchCollides ctx addr (plan exitp).size (plan exitp).digest 1144 s (bs (tape exitp))
  · exact .inr (fetched_in_run hc hCode hEmpty hk)
  · exact .inl (Tactics.hoare_to_jaune_run hc hCode (returns_obs _) (fun _ h => h.elim)
      (whole_exitp ht u v g pub hu hv hcd addr) s hEmpty ⟨hEmpty, hk⟩)

#assert_std_axioms whole_exitp exitp_frame

end ExitP

end Dreggference.Evm.P3OrdinaryEvm

import Dsig.Compiler.ArxReloc
import Dsig.Curves.Sha512

/-!
# `Dsig.Curves.Sha512Arx` — the SHA-512 compression function as an `Arx` program

`prog` is `Sha512.compressProg` with each `WordProg` instruction read as an `Arx.Op 64`
(`opOf`): additions stay additions, `(a ∧ b) ⊕ c` stays an AND-XOR, and each XOR of shifted
registers becomes a `lin` op with constant `0` (its terms are 64-bit rotations and logical shifts,
`supported`). Inputs are registers `0 .. 7` (the state `H`) and `8 .. 23` (the block `M`); the
outputs are registers `1464 .. 1471`.

`prog_eval`: `prog` computes FIPS 180-4's compression `Sha512.compress H M`, by
`Sha512.compressProg_eval` and `evalOps_opOf`. With `Arx.rel_sound`, a committed instance of the
`ArxCo` relation for `prog` carries `compress H M` in its output words. The coprocessor commits
`prog.adviceWords = 920` advice words per block: three additions in each of the 64 schedule
steps, nine advised ops (seven additions, `Ch` and `Maj`) in each of the 80 rounds, and the eight
final additions.
-/

namespace Dsig.Curves.Sha512Arx

open Dsig.Compiler.Arx
open Dsig.Compiler.SlabCircuit (SlabShiftOp)
open Dsig.Curves.WordProg (WOp W64)
open Dsig.Curves.Sha512 (compress compressProg schedOps roundOps finalOps schedBlock roundBlock K)

set_option autoImplicit false

/-! ## Reading `WordProg` instructions as `Arx` ops -/

/-- The `SlabShiftOp`s with an `Arx.Sh` counterpart at width 64. -/
def shSupported : SlabShiftOp → Bool
  | .id | .rotr64 _ => true
  | .srl s | .sll s => decide (s.toNat < 64)
  | _ => false

def shOf : SlabShiftOp → Sh
  | .rotr64 s => .rotr (s.toNat % 64)
  | .srl s => .shr s.toNat
  | .sll s => .shl s.toNat
  | _ => .id

theorem shOf_eval (s : SlabShiftOp) (h : shSupported s = true) (x : W64) : (shOf s).eval x = s.eval x := by
  cases s with
  | id => rfl
  | rotr64 s => rfl
  | srl s =>
    simp only [shSupported, decide_eq_true_eq] at h
    simp [shOf, Sh.eval, SlabShiftOp.eval, Nat.not_le.mpr h]
  | sll s =>
    simp only [shSupported, decide_eq_true_eq] at h
    simp [shOf, Sh.eval, SlabShiftOp.eval, Nat.not_le.mpr h]
  | _ => simp [shSupported] at h

theorem shOf_below (s : SlabShiftOp) (h : shSupported s = true) : (shOf s).below 64 = true := by
  cases s with
  | id => rfl
  | rotr64 s => simp [shOf, Sh.below]; omega
  | srl s => simpa [shSupported, shOf, Sh.below] using h
  | sll s => simpa [shSupported, shOf, Sh.below] using h
  | _ => simp [shSupported] at h

/-- Every shift of the instruction has an `Arx.Sh` counterpart. -/
def supported : WOp → Bool
  | .lin ts => ts.all fun t => shSupported t.2
  | _ => true

def opOf : WOp → Op 64
  | .add i j => .add i j
  | .addc i c => .addc i c
  | .lin ts => .lin 0 (ts.map fun t => (t.1, shOf t.2))
  | .andx i j k => .andx i j k

theorem evalOp_opOf (vs : List W64) (op : WOp) (h : supported op = true) :
    evalOp vs (opOf op) = WordProg.evalOp vs op := by
  cases op with
  | add i j => rfl
  | addc i c => rfl
  | andx i j k => rfl
  | lin ts =>
    simp only [supported, List.all_eq_true] at h
    simp only [opOf, evalOp, linVal, WordProg.evalOp, WordProg.linVal, List.foldl_map]
    suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : W64), (∀ t ∈ ts, shSupported t.2 = true) →
        ts.foldl (fun a t => a ^^^ (shOf t.2).eval (vs.getD t.1 0)) acc =
          ts.foldl (fun a t => a ^^^ t.2.eval (vs.getD t.1 0)) acc from this ts _ h
    intro ts
    induction ts with
    | nil => intro _ _; rfl
    | cons t ts ih =>
      intro acc h
      simp only [List.foldl_cons]
      rw [shOf_eval _ (h t (List.mem_cons_self ..))]
      exact ih _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

theorem evalOps_opOf : ∀ (ops : List WOp) (vs : List W64), (∀ op ∈ ops, supported op = true) →
    evalOps vs (ops.map opOf) = WordProg.evalProg vs ops
  | [], _, _ => rfl
  | op :: ops, vs, h => by
    simp only [List.map_cons, evalOps, WordProg.evalProg]
    rw [evalOp_opOf vs op (h op (List.mem_cons_self ..))]
    exact evalOps_opOf ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem opsWF_opOf : ∀ (n : Nat) (ops : List WOp), WordProg.ProgWF n ops → (∀ op ∈ ops, supported op = true) →
    OpsWF n (ops.map opOf)
  | _, [], _, _ => trivial
  | n, op :: ops, hw, h => by
    refine ⟨?_, opsWF_opOf (n + 1) ops hw.2 (fun o ho => h o (List.mem_cons_of_mem _ ho))⟩
    have h1 := hw.1
    have hs := h op (List.mem_cons_self ..)
    cases op with
    | add i j => exact h1
    | addc i c => exact h1
    | andx i j k => exact h1
    | lin ts =>
      simp only [supported, List.all_eq_true] at hs
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact ⟨h1 t' ht', shOf_below _ (hs t' ht')⟩

theorem supported_reloc (f : Nat → Nat) (op : WOp) : supported (op.reloc f) = supported op := by
  cases op with
  | lin ts => simp [WOp.reloc, supported, Function.comp_def]
  | _ => rfl

theorem supported_relocate (ins : List Nat) (n : Nat) (ops : List WOp)
    (h : ∀ op ∈ ops, supported op = true) : ∀ op ∈ WordProg.relocate ins n ops, supported op = true := by
  intro op hop
  simp only [WordProg.relocate, List.mem_map] at hop
  obtain ⟨o, ho, rfl⟩ := hop
  rw [supported_reloc]; exact h o ho

/-! ## `compressProg` uses supported shifts only -/

theorem schedBlock_supported : ∀ op ∈ schedBlock, supported op = true := by decide

theorem roundBlock_supported (k : W64) : ∀ op ∈ roundBlock k, supported op = true :=
  List.all_eq_true.1 (rfl : (roundBlock k).all supported = true)

theorem schedOps_supported : ∀ n, ∀ op ∈ schedOps n, supported op = true
  | 0 => by simp [schedOps]
  | n + 1 => by
    intro op hop
    simp only [schedOps, List.mem_append] at hop
    rcases hop with h | h
    · exact schedOps_supported n op h
    · exact supported_relocate _ _ _ schedBlock_supported op h

theorem roundOps_supported : ∀ r, ∀ op ∈ roundOps r, supported op = true
  | 0 => by simp [roundOps]
  | r + 1 => by
    intro op hop
    simp only [roundOps, List.mem_append] at hop
    rcases hop with h | h
    · exact roundOps_supported r op h
    · exact supported_relocate _ _ _ (roundBlock_supported _) op h

theorem compressProg_supported : ∀ op ∈ compressProg, supported op = true := by
  intro op hop
  simp only [compressProg, List.mem_append] at hop
  rcases hop with (h | h) | h
  · exact schedOps_supported 64 op h
  · exact roundOps_supported 80 op h
  · simp only [finalOps, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

theorem compressProg_length : compressProg.length = 1448 := by
  rw [compressProg, List.length_append, List.length_append, (Sha512.schedOps_wf 64).2,
    (Sha512.roundOps_wf 80 (Nat.le_refl _)).2]
  rfl

/-! ## The program -/

/-- SHA-512's compression as an `Arx` program: inputs `H ++ M` (24 words), outputs the eight
words of `compress H M`. -/
def prog : Prog 64 := ⟨24, compressProg.map opOf, (List.range 8).map (1464 + ·)⟩

/-- **`prog` computes the SHA-512 compression function** on every state and block. -/
theorem prog_eval (H M : List (BitVec 64)) (hH : H.length = 8) (hM : M.length = 16) :
    prog.eval (H ++ M) = compress H M := by
  simp only [Prog.eval, prog, List.map_map]
  rw [evalOps_opOf _ _ compressProg_supported]
  simp only [compress]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  have := Sha512.compressProg_eval H M hH hM i hi'
  simp only [Function.comp_apply]
  rw [this]
  simp [compress, List.getD_eq_getElem?_getD, List.getElem?_range hi']

theorem prog_wf : prog.WF := by
  refine ⟨opsWF_opOf 24 _ Sha512.compressProg_wf compressProg_supported, ?_⟩
  intro o ho
  simp only [prog, List.mem_map, List.mem_range] at ho
  obtain ⟨i, hi, rfl⟩ := ho
  simp only [prog, List.length_map, compressProg_length]
  omega

/-! ## Advice words -/

theorem opOf_reloc (f : Nat → Nat) (op : WOp) : opOf (op.reloc f) = (opOf op).reloc f := by
  cases op with
  | lin ts => simp [WOp.reloc, opOf, Op.reloc, Function.comp_def]
  | _ => rfl

theorem map_opOf_relocate (ins : List Nat) (n : Nat) (ops : List WOp) :
    (WordProg.relocate ins n ops).map opOf = relocate ins n (ops.map opOf) := by
  simp only [WordProg.relocate, relocate, List.map_map]
  apply List.map_congr_left
  intro op _
  exact opOf_reloc _ op

theorem schedOps_advice : ∀ n, adviceCount ((schedOps n).map opOf) = 3 * n
  | 0 => rfl
  | n + 1 => by
    rw [schedOps, List.map_append, adviceCount_append, schedOps_advice n, map_opOf_relocate,
      adviceCount_relocate]
    show 3 * n + 3 = 3 * (n + 1)
    omega

theorem roundOps_advice : ∀ r, adviceCount ((roundOps r).map opOf) = 9 * r
  | 0 => rfl
  | r + 1 => by
    rw [roundOps, List.map_append, adviceCount_append, roundOps_advice r, map_opOf_relocate,
      adviceCount_relocate]
    show 9 * r + 9 = 9 * (r + 1)
    omega

/-- Advice words per block: `3` per schedule step, `9` per round, `8` final additions. -/
theorem prog_adviceWords : prog.adviceWords = 3 * 64 + 9 * 80 + 8 := by
  rw [Prog.adviceWords_eq]
  show adviceCount ((schedOps 64 ++ roundOps 80 ++ finalOps).map opOf) = _
  rw [List.map_append, List.map_append, adviceCount_append, adviceCount_append, schedOps_advice,
    roundOps_advice]
  rfl

example : prog.adviceWords = 920 := prog_adviceWords

-- FIPS 180-2 appendix C.1: `SHA-512("abc")`, one padded block.
#guard prog.eval (Sha512.IV ++
    [0x6162638000000000#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18#64]) ==
  [0xddaf35a193617aba#64, 0xcc417349ae204131#64, 0x12e6fa4e89a97ea2#64, 0x0a9eeee64b55d39a#64,
   0x2192992a274fc1a8#64, 0x36ba3c23a3feebbd#64, 0x454d4423643ce80e#64, 0x2a9ac94fa54ca49f#64]

end Dsig.Curves.Sha512Arx

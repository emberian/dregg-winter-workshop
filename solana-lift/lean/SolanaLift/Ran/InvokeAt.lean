-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeCalls
import SolanaLift.Ran.InvokeBack
import SolanaLift.Ran.Halves
import SolanaLift.Ran.Run

/-!
# What is so at each call that a run comes to

`at_call`: the memory has one input region, the calls see the same instruction with the accounts where the loader laid them out, the addresses of the table are those that it began with, and the System program is the runtime's own.
`places`: the headers that the loader noted, and that the accounts are apart in the input.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path
open Cpi (exec Shape)

set_option autoImplicit false
attribute [local irreducible] near

section
variable {T₀ : TxnCtx} {instr : InstrInfo}

theorem near_mono {i j : Nat} (h : i ≤ j) : near T₀ instr i ≤ near T₀ instr j := by
  obtain ⟨x, hx⟩ := pre_prefix (t := T₀) (instr := instr) h
  have : (legacyPre T₀ instr j).size = (legacyPre T₀ instr i).size + x.size := by rw [hx, ByteArray.size_append]
  unfold near; omega

/-- One account ends before the next begins. -/
theorem near_after {i j : Nat} (h : i < j) (hi : i < instr.accounts.size) (f : Layout.Fresh instr i) (res : Resolves T₀ instr) : near T₀ instr i + 88 + (acctOf T₀ instr i).data.size + 10240 ≤ near T₀ instr j := by
  have a := near_next hi f res
  have b := near_mono (T₀ := T₀) (instr := instr) (show i + 1 ≤ j from h)
  omega
end

variable {c : Course}

/-- Today's features beside those of the course. -/
def todays_ (f : FeatureSet) : FeatureSet := { f with active := fun x => if x = .virtual_address_space_adjustments ∨ x = .account_data_direct_mapping then true else f.active x }

theorem layouts_ {f : FeatureSet} (h : f.active .virtual_address_space_adjustments = false) : Layouts f (todays_ f) := by
  refine ⟨h, by simp [todays_], by simp [todays_], fun x n1 n2 => ?_⟩
  simp [todays_, n1, n2]

/-- **Where the loader laid the accounts out.** -/
theorem places (o : c.Older) (l : c.Clean) : (∀ j, j < c.instr.accounts.size → Layout.Fresh c.instr j → c.sr.metas[j]?.getD {} = Layout.noted c.table c.instr j none) ∧
    (∀ j, j < c.instr.accounts.size → Layout.Fresh c.instr j → near c.table c.instr j + 88 + (acctOf c.table c.instr j).data.size + 10240 ≤ c.sr.buffer.size) ∧ Cpi.flatRegions c.sr.regions = true := by
  obtain ⟨count, pk, prog⟩ := began o.laid
  have res := l.named.there
  have F := layouts_ o.vas
  obtain ⟨sr', ok', T, -⟩ := serialize_places (t := c.table) (instr := c.instr) (.ofFeatures (todays_ c.env.features)) F.regions F.direct pk count prog res
  obtain ⟨sr, ok, -, regs, buf, -, -, mets⟩ := noted_same F count prog res T
  obtain rfl : sr = c.sr := by have := o.laid; rw [ok] at this; exact Except.ok.inj this
  refine ⟨fun j hj fj => ?_, fun j hj fj => ?_, by rw [regs]; simp [Cpi.flatRegions, wholeRegion]⟩
  · obtain ⟨m, h, d, -, note⟩ := T.placed j hj fj
    have hn : j < sr'.metas.size := by rw [T.size]; exact hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, Option.getD_some] at note
    rw [mets, Array.getElem?_map, Array.getElem?_eq_getElem hn, note]; rfl
  · have a := near_next (t := c.table) hj fj res
    obtain ⟨x, hx⟩ := buf_prefix (t := c.table) (instr := c.instr) (.ofFeatures (todays_ c.env.features)) pk (i := j + 1) hj
    have := congrArg ByteArray.size hx
    rw [ByteArray.size_append, ← buf] at this
    have sh := o.short
    have e : (legacyPre c.table c.instr (j + 1)).size = near c.table c.instr (j + 1) := by unfold near; rfl
    omega

/-- What is so of the table while the program runs. -/
abbrev Kept_ (c : Course) : TxnCtx → Prop := Framed (PinnedSystem c.table.keys) c.table.stack

theorem kept_inv (l : c.Clean) (W : StoreRule) : CtxInv W (Kept_ c) := (PinnedSystem.inv l.loader).framed _

theorem kept_running (l : c.Clean) : Running (Kept_ c) c.instr := by
  obtain ⟨f, rest, hs, hf⟩ := l.top
  obtain ⟨k, hk, nk, -⟩ := l.program
  have top : InstrOnTop (Kept_ c) c.instr := fun t h => by rw [h.2, hs]; simp [hf]
  refine ⟨top, fun _ t h r => nk ?_⟩
  rw [TxnCtx.running_of_top (top t h)] at r
  unfold TxnCtx.programKey? at r hk
  rw [h.1.keys, hk] at r
  exact Option.some.inj r

/-- **What is so at a call.** -/
structure At_ (c : Course) (s : VmState) (e : InvokeCtx) : Prop where
  one : One s.mem
  sees : c.Sees e
  kept : Kept_ c e.txn
  long : (inputOf_ s.mem).size = c.sr.buffer.size

theorem start_one (o : c.Older) : One c.start.mem := by
  have inp : c.start.mem.input = #[Refine.wholeInput c.sr.buffer] := (laid_one o.vas o.laid).1
  have z : ∀ n, (Bytes.zeros n).size = n := Path.zeros_size
  have buf : inputOf_ c.start.mem = c.sr.buffer := by unfold inputOf_; rw [inp]; rfl
  have hp : (Bytes.zeros c.env.heapSize).size + 8 ≤ 2 ^ 32 := by have := o.heap.2; rw [z]; unfold heapMax at this; omega
  exact ⟨⟨_, inp⟩, o.ro, z _, hp, by rw [buf]; exact o.short⟩

theorem start_long (o : c.Older) : (inputOf_ c.start.mem).size = c.sr.buffer.size := by
  have inp : c.start.mem.input = #[Refine.wholeInput c.sr.buffer] := (laid_one o.vas o.laid).1
  unfold inputOf_; rw [inp]; rfl

/-- At each call the input is as long as at the start, when the calls that come back leave it so. -/
theorem meets_long {p : Svm.Program} (L : Lower p.memCfg) {σ : Type} {H : SyscallHandler σ} {J : σ → Prop} {N : Nat} (keep : ∀ key s e s' e', One s.mem → J e → H key s e = ⟨.ok (), s', e'⟩ → One s'.mem ∧ J e' ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size) {E : UInt32 → VmState → σ → Prop} :
    ∀ (n : Nat) (s : VmState) (e : σ), One s.mem → J e → (inputOf_ s.mem).size = N → Meets p H E n s e → ∃ key s' e', E key s' e' ∧ One s'.mem ∧ J e' ∧ (inputOf_ s'.mem).size = N
  | 0, _, _, _, _, _, m => m.elim
  | n + 1, s, e, one, j, z, m => by
    have lay := Cpi.step_layout p L.vas (S := s) rfl
    unfold Meets at m
    have go : ∀ {t : VmState}, Shape t.mem s.mem → (inputOf_ t.mem).size = N := fun h => (h.size (.input 0)).trans z
    cases k : Svm.step p s with
    | fault f t => rw [k] at m; exact m.elim
    | exit t => rw [k] at m; exact m.elim
    | next t => rw [k] at m lay; exact meets_long L keep n t e (one.of_shape lay) j (go lay) m
    | syscall key t =>
      rw [k] at m lay
      have o := one.of_shape lay
      rcases m with m | m
      · exact ⟨key, t, e, m, o, j, go lay⟩
      · rcases hh : H key t e with ⟨x, t', e'⟩
        rw [hh] at m
        cases x with
        | error x => exact m.elim
        | ok x =>
          obtain ⟨o', j', z'⟩ := keep key t e t' e' o j hh
          exact meets_long L keep n { t' with cu := min t'.cu t.cu } e' o' j' (z'.trans (go lay)) m

theorem at_call (o : c.Older) (l : c.Clean) (r : c.Hashed) {key : UInt32} {s : VmState} {e : InvokeCtx} (m : c.Comes key s e) : At_ c s e := by
  have flat := (places o l).2.2
  obtain ⟨_, _, _, ⟨-, rfl, rfl⟩, h1, ⟨h2, h3⟩, h4⟩ := meets_long o.lower (N := c.sr.buffer.size) (J := fun e => c.Sees e ∧ Kept_ c e.txn) (fun key s e s' e' one ⟨sees, kept⟩ h => by
    obtain ⟨k1, k2, -, -, k3⟩ := handler_one c o r flat one sees h
    refine ⟨k1, ⟨k2, ?_⟩, k3⟩
    have inv := executeInstrN_keeps c.env (PinnedSystem.inv (W := SystemWrite (System.durableNonce c.env.lastBlockhash.1)) l.loader) c.n c.table.stack
    obtain ⟨_, _, rfl⟩ := sees
    have := (syscallHandler_keeps (kept_inv l fun _ _ _ => True) (kept_running l) inv (r := c.sr.regions) c.env.features c.rp.program.memCfg key s _ ⟨kept, rfl, rfl⟩).1
    have h : syscallHandler c.env.features c.rp.program.memCfg (executeInstrN c.n c.env) key s _ = ⟨.ok (), s', e'⟩ := h
    rw [h] at this; exact this) _ _ _ (start_one o) ⟨⟨_, _, rfl⟩, ⟨rfl, l.native⟩, rfl⟩ (start_long o) m
  exact ⟨h1, h2, h3, h4⟩

#assert_std_axioms places at_call
end SolanaLift.Ran

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Defs
import SolanaLift.Ran.Step

/-!
# A run of the specification is a run of trjitt's machine

`run_back`: a run of `Svm.run` that ends with success is a run of trjitt's machine that ends so, in the same state, where at each call of the runtime that the run comes to, trjitt's handler goes on to the state that the
specification's leaves. `meets_inv` is what is so at each of those calls: the memory has one input region, and what the runtime's functions keep of their own context. `start_same` is the start: the older runtime lays the
accounts out as one region, and there is a state of trjitt's machine, at the entry of the program, that is the same as the one the runtime starts from.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

/-! ## Runs -/

section
variable {p : Svm.Program} {σ : Type} {H : Svm.SyscallHandler σ} {J : σ → Prop}

/-- The induction, for any fuel. -/
theorem run_back_go {prog : Sbpf.VerifiedProgram} (P : Refine.ProgRel prog p) (W : Whole prog p) (L : Lower p.memCfg) {h : Sbpf.SyscallHandler} : ∀ (n : Nat) (s₀ : Svm.VmState) (e₀ : σ) (j₀ : Sbpf.VmState),
    One s₀.mem → SameVm j₀ s₀ → J e₀ →
    (∀ key s e s' e', Meets p H (fun k t x => k = key ∧ t = s ∧ x = e) n s₀ e₀ → (∃ pc : Nat, prog.insns[pc]? = some (some (.callSyscall key))) → One s.mem → J e → H key s e = ⟨.ok (), s', e'⟩ →
      One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size ∧ J e' ∧ ∀ j, SameVm j s → ∃ j', h key j = .cont j' ∧ SameVm j' { s' with cu := min s'.cu s.cu }) →
    ∀ (s' : Svm.VmState) (e' : σ), Svm.runFuel p H n s₀ e₀ = ⟨.ok (), s', e'⟩ → One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s₀.mem).size ∧ J e' ∧ ∃ k v, Sbpf.runFuel prog h k j₀ = .halt .ok v ∧ SameVm v s'
  | 0, _, _, _, _, _, _, _, _, _, ran => by cases ran
  | n + 1, s₀, e₀, j₀, one, same, j0, calls, s', e', ran => by
    have b := step_back P W L h one same
    unfold Meets at calls
    rw [Refine.runFuel_succ] at ran
    cases e : Svm.step p s₀ with
    | fault f t => rw [e] at ran; cases ran
    | exit t =>
      rw [e] at ran b
      cases ran
      obtain ⟨o, z, v, r, sv⟩ := b
      exact ⟨o, z, j0, 1, v, by simp only [Sbpf.runFuel, r], sv⟩
    | next t =>
      rw [e] at ran b
      obtain ⟨o, z, v, r, sv⟩ := b
      obtain ⟨o', z', j', k, w, q, sw⟩ := run_back_go P W L n t e₀ v o sv j0 (fun key s x s' x' m => calls key s x s' x' (by rw [e]; exact m)) s' e' ran
      exact ⟨o', z'.trans z, j', k + 1, w, by simp only [Sbpf.runFuel, r, q], sw⟩
    | syscall key t =>
      rw [e] at ran b
      obtain ⟨at_, m, sv, r⟩ := b
      rcases hh : H key t e₀ with ⟨x, t', e₁⟩
      simp only [hh] at ran
      cases x with
      | error x => cases ran
      | ok x =>
        obtain ⟨o, z, j1, go⟩ := calls key t e₀ t' e₁ (by rw [e]; exact .inl ⟨rfl, rfl, rfl⟩) ⟨_, at_⟩ (by rw [m]; exact one) j0 hh
        obtain ⟨v, g, sv'⟩ := go _ sv
        rw [g] at r
        obtain ⟨o', z', j', k, w, q, sw⟩ := run_back_go P W L n { t' with cu := min t'.cu t.cu } e₁ v o sv' j1
          (fun key s x s' x' m => calls key s x s' x' (by rw [e]; dsimp only; rw [hh]; exact .inr m)) s' e' ran
        exact ⟨o', z'.trans (z.trans (by rw [m])), j', k + 1, w, by simp only [Sbpf.runFuel, r, q], sw⟩

/-- **A run of the specification that ends with success is one of trjitt's machine**, the two end in the same state, and the input is as long as it was. `calls` is what trjitt's handler has to do for it: at each call that the run comes to and that comes
back, go on to the state that the specification's handler leaves, with an input of the same length; `J` is what the calls keep of what they see beside the machine. -/
theorem run_back {prog : Sbpf.VerifiedProgram} (P : Refine.ProgRel prog p) (W : Whole prog p) (L : Lower p.memCfg) {h : Sbpf.SyscallHandler}
    {s₀ : Svm.VmState} {e₀ : σ} {j₀ : Sbpf.VmState} (one : One s₀.mem) (same : SameVm j₀ s₀) (j0 : J e₀)
    (calls : ∀ key s e s' e', Meets p H (fun k t x => k = key ∧ t = s ∧ x = e) (s₀.cu + 1) s₀ e₀ → (∃ pc : Nat, prog.insns[pc]? = some (some (.callSyscall key))) → One s.mem → J e → H key s e = ⟨.ok (), s', e'⟩ →
      One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size ∧ J e' ∧ ∀ j, SameVm j s → ∃ j', h key j = .cont j' ∧ SameVm j' { s' with cu := min s'.cu s.cu })
    {s' : Svm.VmState} {e' : σ} (ran : Svm.run p H s₀ e₀ = ⟨.ok (), s', e'⟩) :
    One s'.mem ∧ (inputOf_ s'.mem).size = (inputOf_ s₀.mem).size ∧ J e' ∧ ∃ k v, Sbpf.runFuel prog h k j₀ = .halt .ok v ∧ SameVm v s' :=
  run_back_go P W L _ s₀ e₀ j₀ one same j0 calls s' e' ran

/-- **What is so at each call that a run comes to**: the memory has one input region, and `J` holds of what the call sees, when the calls that come back keep both. -/
theorem meets_inv (L : Lower p.memCfg) (keep : ∀ key s e s' e', One s.mem → J e → H key s e = ⟨.ok (), s', e'⟩ → One s'.mem ∧ J e') {E : UInt32 → Svm.VmState → σ → Prop} :
    ∀ (n : Nat) (s : Svm.VmState) (e : σ), One s.mem → J e → Meets p H E n s e → ∃ key s' e', E key s' e' ∧ One s'.mem ∧ J e'
  | 0, _, _, _, _, m => m.elim
  | n + 1, s, e, one, j, m => by
    have lay := Cpi.step_layout p L.vas (S := s) rfl
    unfold Meets at m
    cases k : Svm.step p s with
    | fault f t => rw [k] at m; exact m.elim
    | exit t => rw [k] at m; exact m.elim
    | next t => rw [k] at m lay; exact meets_inv L keep n t e (one.of_shape lay) j m
    | syscall key t =>
      rw [k] at m lay
      have o := one.of_shape lay
      rcases m with m | m
      · exact ⟨key, t, e, m, o, j⟩
      · rcases hh : H key t e with ⟨x, t', e'⟩
        rw [hh] at m
        cases x with
        | error x => exact m.elim
        | ok x =>
          obtain ⟨o', j'⟩ := keep key t e t' e' o j hh
          exact meets_inv L keep n { t' with cu := min t'.cu t.cu } e' o' j' m
end

/-! ## The start -/

theorem forIn_ok {ε β : Type} (f : Nat → β → Except ε (ForInStep β)) (go : ∀ i b c, f i b = .ok c → ∃ b', c = .yield b') : ∀ (n a : Nat) (b c : β), forIn (List.range' a n) b f = .ok c → ∀ i, a ≤ i → i < a + n → ∃ b c, f i b = .ok c
  | 0, _, _, _, _, _, _, _ => by omega
  | n + 1, a, b, c, h, i, h1, h2 => by
    rw [List.range'_succ, List.forIn_cons] at h
    cases k : f a b with
    | error x => rw [k] at h; cases h
    | ok y =>
      by_cases q : i = a
      · subst q; exact ⟨b, y, k⟩
      · obtain ⟨b', rfl⟩ := go _ _ _ k
        rw [k] at h
        exact forIn_ok f go n (a + 1) b' c h i (by omega) (by omega)

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl⟩

/-- An instruction that was laid out has its accounts and their addresses in the table. -/
theorem laid_resolves {cfg : Svm.SerializeCfg} {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized} (h : Svm.serializeParameters cfg t instr false = .ok sr) : Refine.Resolves t instr := by
  obtain ⟨count, pk, prog⟩ := began h
  simp only [Svm.serializeParameters, Svm.Serialize.run, prog, Nat.not_lt.2 count, ite_false] at h
  have h : Svm.Serialize.writeParameters cfg t instr false pk = .ok sr := h
  unfold Svm.Serialize.writeParameters at h
  dsimp only at h
  obtain ⟨a, k⟩ := bind_ok h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at k
  intro i hi fresh
  obtain ⟨b, c, e⟩ := forIn_ok _ (by
    intro i b c e
    split at e
    · cases e; exact ⟨_, rfl⟩
    · split at e
      · split at e
        · cases e; exact ⟨_, rfl⟩
        · cases e
      · cases e) _ _ _ _ k i (Nat.zero_le _) (by simp [Std.Legacy.Range.size]; omega)
  simp only [fresh] at e
  cases h1 : t.accounts[(instr.accounts.getD i default).indexInTxn]? with
  | none => rw [h1] at e; cases e
  | some x =>
    cases h2 : t.keys[(instr.accounts.getD i default).indexInTxn]? with
    | none => rw [h1, h2] at e; cases e
    | some y => exact ⟨rfl, rfl⟩

/-- **The older layout is one region**, which has the whole buffer and may be written. -/
theorem laid_one {cfg : Svm.SerializeCfg} (older : cfg.vasAdjust = false) {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized} (h : Svm.serializeParameters cfg t instr false = .ok sr) :
    sr.inputRegions t instr = #[Refine.wholeInput sr.buffer] ∧ sr.regions = #[Refine.wholeRegion sr.buffer.size] := by
  obtain ⟨count, pk, prog⟩ := began h
  obtain ⟨sr', ok, inp, reg, -⟩ := Refine.serialize_legacy cfg older t instr pk count prog (laid_resolves h)
  rw [h] at ok; cases ok
  exact ⟨inp, reg⟩

/-- **How a course begins**: its memory has one input region, the buffer that was laid out, and trjitt's machine has a state at the entry of the program that is the same. -/
theorem start_same (c : Course) (o : c.Older) {prog : Sbpf.VerifiedProgram} (P : Refine.ProgRel prog c.rp.program) (first : prog.entryPc = 0) (few : c.cu < 2 ^ 63) :
    One c.start.mem ∧ inputOf_ c.start.mem = c.sr.buffer ∧ ∃ j, SameVm j c.start ∧ Vault.Entry j := by
  have inp : c.start.mem.input = #[Refine.wholeInput c.sr.buffer] := (laid_one o.vas o.laid).1
  have z : ∀ n, (Svm.Bytes.zeros n).size = n := fun n => by simp [Svm.Bytes.zeros, Svm.Bytes.size_mk]
  have buf : inputOf_ c.start.mem = c.sr.buffer := by unfold inputOf_; rw [inp]; rfl
  have hp : (Svm.Bytes.zeros c.env.heapSize).size + 8 ≤ 2 ^ 32 := by have := o.heap.2; rw [z]; unfold Svm.heapMax at this; omega
  have one : One c.start.mem := ⟨⟨_, inp⟩, o.ro, z _, hp, by rw [buf]; exact o.short⟩
  have cu : c.start.cu ≤ c.cu := Nat.sub_le _ _
  have pc : c.start.pc = 0 := (show c.start.pc = c.rp.program.entryPc from rfl).trans (P.entry.trans first)
  refine ⟨one, buf, { regs := (Array.range 11).map fun i => c.start.getReg (Fin.ofNat 16 i), pc := 0, cu := Int64.ofInt c.start.cu, frames := #[], mem := guest c.start.mem },
    ⟨by simp, fun r hr => ?_, pc.symm, trivial, rfl, ?_⟩, ⟨by simp, rfl, rfl⟩⟩
  · have e : Fin.ofNat 16 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    dsimp only
    rw [getElem!_pos _ _ (by simpa using hr), Array.getElem_map, Array.getElem_range, e]
  · show _ ≤ (Int64.ofInt _).toInt
    have size : Int64.size = 2 ^ 64 := rfl
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    exact Int.le_refl _

#assert_std_axioms run_back meets_inv laid_one start_same
end SolanaLift.Ran

import SailBridge.RunHart
import RvLift.Isa.StepLemmas

/-!
# The machine's step is Sail's

`step_sail`: from a Sail state of a machine-mode region (`Region rs σ`) holding a running state `s` of `RvLift.Isa`
(`Corr σ s`), when `s` meets `StepOk` (an even pc with its code in ordinary memory, an instruction of the table, 32-bit
or compressed, that is not an environment call, naturally aligned data accesses to ordinary memory, no
fault), Sail's `try_step` (interrupt lines, dispatch, fetch, decode, execute, the pc and the counters) ends in a state
holding `step s`, in the same region. `run_is_sail` iterates it: the region is asked for once, at the first
state, and `StepOk` of each state the machine goes through.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

theorem mEnabled {rs} {σ : SState} (h : Hart rs σ) : MEnabled σ := by
  obtain ⟨x, hx, hm, _⟩ := h.misa
  unfold MEnabled currentlyEnabled
  sail_nf [readReg_eq hx, hm]

theorem decode16_ne_fence {h : BitVec 16} {i : Instr} (hd : decode16 h = some i) : i ≠ .fence := by
  rintro rfl
  unfold decode16 C.quad0 C.quad1 C.quad2 C.alu at hd
  repeat' split at hd
  all_goals cases hd

theorem execAs_of {c : instruction} {σ σ' : SState} (h : seq (execute c) σ = .ok RETIRE_SUCCESS σ') :
    seq (execAs c) σ = .ok RETIRE_SUCCESS σ' := by
  unfold execAs; simp only [bind, seq_freeBind, EStateM.bind, h]; rfl

/-- **Decode and execute** at the pc, once `nextPC` is past the instruction. -/
theorem decode_exec {rs} {σ : SState} {s : State} {i : Instr} {len : Word} (h : Hart rs σ) (hc : Corr σ s)
    (hdec : decodeAt s = some (i, len)) (env : i ≠ .ecall ∧ i ≠ .ebreak)
    (data : ∀ p ∈ accesses (semAt len i) s, NoMprv σ ∧ p.2.toNat % p.1 = 0 ∧ Ordinary rs p.2 p.1)
    (hr : (execLen len i s).status = .running) :
    ∃ c, (if isWide (parcel s) then seq (ext_decode (Isa.fetch s)) σ else seq (ext_decode_compressed (parcel s)) σ) = .ok c σ ∧
      len = (if isWide (parcel s) then 4 else 2) ∧ RetiresMem (execAs c) (setR σ .nextPC (s.pc + len)) (execLen len i s) := by
  have hR := h.set (r := .nextPC) (s.pc + len) (by decide)
  have hC := hc.set (r := .nextPC) (s.pc + len) (by decide) nextPC_ne_xreg
  have hP : PcAgrees (setR σ .nextPC (s.pc + len)) s len := ⟨hC.pc, setR_same _ _ _⟩
  have data' : ∀ p ∈ accesses (semAt len i) s, NoMprv (setR σ .nextPC (s.pc + len)) ∧ p.2.toNat % p.1 = 0 ∧ Ordinary rs p.2 p.1 :=
    fun p hp => by
      obtain ⟨⟨m, h1, h2⟩, h3⟩ := data p hp
      exact ⟨⟨m, (setR_other _ (by decide)).trans h1, h2⟩, h3⟩
  unfold decodeAt at hdec
  have fin : ∀ {c}, RetiresMem (execute c) (setR σ .nextPC (s.pc + len)) (execLen len i s) →
      RetiresMem (execAs c) (setR σ .nextPC (s.pc + len)) (execLen len i s) := by
    rintro c ⟨σ', h1, h2⟩; exact ⟨σ', execAs_of h1, h2⟩
  split at hdec
  · rename_i hw
    obtain ⟨j, hd, e⟩ := Option.map_eq_some_iff.1 hdec
    cases e
    simp only [hw, ite_true]
    by_cases hf : i = .fence
    · subst hf
      obtain ⟨c, hd, hx⟩ := decode_fence _ σ hd
      exact ⟨c, hd, trivial, fin ⟨_, fence_retires hR hx, hC.regs, hP.2, hC.mem, fun _ _ _ => rfl⟩⟩
    · exact ⟨_, decode_sail _ σ (mEnabled h) i hf hd, trivial, fin (exec_sail hR hC.regs hP hC.mem i hf env data' hr)⟩
  · rename_i hw
    obtain ⟨j, hd, e⟩ := Option.map_eq_some_iff.1 hdec
    cases e
    simp only [hw]
    obtain ⟨c, hd', hx⟩ := decode16_sail (σ := σ) (zcaOn' h) hd
    refine ⟨c, hd', rfl, ?_⟩
    rcases hx with hx | ⟨hx, imm, rfl⟩
    · have hf : i ≠ .fence := decode16_ne_fence hd
      obtain ⟨σ', h1, h2⟩ := exec_sail hR hC.regs hP hC.mem i hf env data' hr
      refine ⟨σ', ?_, h2⟩
      unfold execAs; simp only [bind, seq_freeBind, EStateM.bind, hx]; exact h1
    · exact ⟨_, execAs_of (hx _), hC.regs, hP.2, hC.mem, fun _ _ _ => rfl⟩

/-- **The machine's step is Sail's.** -/
theorem step_sail (rs : List PMA_Region) (σ : SState) (s : State) (i : Instr) (len : Word) (n : Nat) (w : Bool)
    (h : Region rs σ) (hc : Corr σ s) (ok : StepOk rs s i len) :
    ∃ σ', seq (try_step n w) σ = .ok false σ' ∧ Corr σ' (step s) ∧ Region rs σ' := by
  suffices hw : Wp (try_step n w) σ fun a σ' => a = false ∧ Corr σ' (step s) ∧ Region rs σ' by
    obtain ⟨a, σ', h1, h2, h3⟩ := hw; subst h2; exact ⟨σ', h1, h3⟩
  obtain ⟨v, hv⟩ := updateMip h.complete
  have h1 := h.set (r := .mip) v (by decide)
  have hc1 := hc.set (r := .mip) v (by decide) (by decide)
  obtain ⟨b, hb⟩ := reads_inc h1.complete .Machine
  have h2 := h1.set (r := .minstret_increment) b (by decide)
  have hc2 := hc1.set (r := .minstret_increment) b (by decide) (by decide)
  have hs : step s = execLen len i s := step_of_fetchedLen ⟨hc.running, ok.even, ok.dec⟩
  have hr := ok.runs
  rw [hs] at hr ⊢
  obtain ⟨c, hd, hlen, σ3, hx, hA, hN, hM, hF⟩ := decode_exec h2.toHart hc2 ok.dec ok.env (fun p hp => ⟨h2.noMprv, ok.data p hp⟩) hr
  have h3 := (h2.set (r := .nextPC) (s.pc + len) (by decide)).frame hF hA hN
  have hrun := run_hart h2.toHart hc2 ok.even ok.code (noInterrupt h2) hlen hd
    (Q := fun r τ => r = RETIRE_SUCCESS ∧ τ = σ3) (wp_ok hx ⟨rfl, rfl⟩) n
  refine (try_retire (Q := (· = σ3)) hv h1.priv h1.active hb (hrun.mono ?_) ?_).mono ?_
  · rintro _ _ ⟨r, info, h1, _, h2, h3⟩; exact ⟨r, info, h1, h2, h3⟩
  · rintro _ rfl; exact h3.toHart.settled
  rintro _ _ ⟨h1, τ, p, b, c, e, hp, _, _, rfl⟩
  rw [e] at hp ⊢
  obtain rfl : p = (execLen len i s).pc := Option.some.inj (hp.symm.trans hN)
  have h4 := h3.set (r := .PC) (execLen len i s).pc (by decide)
  have hc4 : Corr (setR σ3 .PC (execLen len i s).pc) (execLen len i s) :=
    ⟨agrees_insert_other hA PC_ne_xreg _, setR_same _ _ _, hM, hr⟩
  cases b
  · exact ⟨h1, hc4.set (r := .written_event_index) _ (by decide) (by decide), h4.set (r := .written_event_index) _ (by decide)⟩
  · exact ⟨h1, (hc4.set (r := .minstret) _ (by decide) (by decide)).set (r := .written_event_index) _ (by decide) (by decide),
      (h4.set (r := .minstret) _ (by decide)).set (r := .written_event_index) _ (by decide)⟩

/-- `k` steps of Sail's `try_step`, numbered from `n`. -/
noncomputable def trySteps (w : Bool) : Nat → Nat → SailM Unit
  | 0, _ => pure ()
  | k + 1, n => do let _ ← try_step n w; trySteps w k (n + 1)

/-- The machine after `k` steps. -/
def steps : Nat → State → State
  | 0, s => s
  | k + 1, s => steps k (step s)

/-- **A run is Sail's run**: the region is asked for once, at the first state. -/
theorem run_is_sail (rs : List PMA_Region) (w : Bool) :
    ∀ (k n : Nat) (σ : SState) (s : State), Region rs σ → Corr σ s →
      (∀ j < k, ∃ i len, StepOk rs (steps j s) i len) →
      ∃ σ', seq (trySteps w k n) σ = .ok () σ' ∧ Corr σ' (steps k s) ∧ Region rs σ' := by
  intro k
  induction k with
  | zero => intro n σ s hR hC _; exact ⟨σ, rfl, hC, hR⟩
  | succ k ih =>
    intro n σ s hR hC hs
    obtain ⟨i, len, hi⟩ := hs 0 (Nat.succ_pos k)
    obtain ⟨σ1, h1, hC1, hR1⟩ := step_sail rs σ s i len n w hR hC hi
    obtain ⟨σ2, h2, hC2, hR2⟩ := ih (n + 1) σ1 (step s) hR1 hC1 fun j hj => hs (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨σ2, ?_, hC2, hR2⟩
    simp only [trySteps, bind, seq_freeBind, EStateM.bind, h1]
    exact h2

/-! ## An instance

Two steps on a platform with 2 GiB of RAM at `0x80000000`: `c.nop` at the base, then `sd x1, 0(x2)`, a 32-bit instruction
at a pc that is 2 modulo 4. -/

namespace StepExample

def ram : PMA_Region :=
  { base := 0x80000000, size := 0x80000000, include_in_device_tree := true
    attributes := { (default : PMA) with readable := true, writable := true, executable := true } }

def s0 : State where
  pc := 0x80000000
  x := fun r => if r = 2 then 0x80001000 else 0
  mem := fun a => match a.toNat with
    | 0x80000000 => 0x01 | 0x80000002 => 0x23 | 0x80000003 => 0x30 | 0x80000004 => 0x11 | _ => 0
  input := []
  output := []
  status := .running

theorem ordinary (a : Word) (n : Nat) (h : 0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80002000)
    (hm : matching_pma_region [ram] (.Physaddr a) n = some ram) : Ordinary [ram] a n := by
  obtain ⟨e1, e2, e3, e4⟩ := windows_eq
  refine ⟨by omega, ⟨ram, hm, rfl, rfl, rfl⟩, .inr ?_, .inr ?_⟩
  · rw [e1, e2]; simp; omega
  · rw [e3, e4]; simp; omega

theorem run (σ : SState) (n : Nat) (w : Bool) (h : Region [ram] σ) (hc : Corr σ s0) :
    ∃ σ', seq (trySteps w 2 n) σ = .ok () σ' ∧ Corr σ' (steps 2 s0) ∧ Region [ram] σ' := by
  refine run_is_sail [ram] w 2 n σ s0 h hc fun j hj => ?_
  match j, hj with
  | 0, _ =>
    exact ⟨.itype .addi 0 0 0, 2, {
      even := by decide +kernel
      code := by rw [CodeOk, if_pos (by decide +kernel)]; exact ordinary _ _ (by decide +kernel) rfl
      dec := by decide +kernel
      env := ⟨nofun, nofun⟩
      data := nofun
      runs := by decide +kernel }⟩
  | 1, _ =>
    exact ⟨.store .sd 2 1 0, 4, {
      even := by decide +kernel
      code := by
        rw [CodeOk, if_neg (by decide +kernel)]
        exact ⟨ordinary _ _ (by decide +kernel) rfl, fun _ => ordinary _ _ (by decide +kernel) rfl⟩
      dec := by decide +kernel
      env := ⟨nofun, nofun⟩
      data := by
        intro p hp
        have e : accesses (semAt 4 (.store .sd 2 1 0)) (steps 1 s0) = [(8, 0x80001000)] := by decide +kernel
        rw [e] at hp; obtain rfl := List.mem_singleton.1 hp
        exact ⟨by decide +kernel, ordinary _ _ (by decide +kernel) rfl⟩
      runs := by decide +kernel }⟩

end StepExample

end RvLift.SailBridge

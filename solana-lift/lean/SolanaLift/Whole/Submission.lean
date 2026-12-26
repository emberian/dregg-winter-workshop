-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Payment
import SolanaLift.Refine.Run
import SolanaLift.Ran.Run

/-!
# Submitting an accepted vault run

The forward simulation in `Refine.Run` uses a handler relation at all
states. For a packet it suffices to compare the calls actually reached
from the serialized entry. The same fuel induction gives this local form.
It also lets a syscall change the resize counter.
-/

namespace SolanaLift.SolanaSquared.Whole.Packet
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)
open SolanaLift.Ran
open SolanaLift.Layout (Meets)

set_option autoImplicit false

section
open SolanaLift.Refine

def Calls {σ : Type} (p : Svm.Program) (sysJ : SyscallHandler) (h : Svm.SyscallHandler σ)
    (F : Nat) (start : Svm.VmState) (init : σ) : Prop :=
  ∀ key j s env, Meets p h (fun k t e => k = key ∧ t = s ∧ e = env) F start init →
    StateRel p j s →
    match sysJ key j with
    | .cont j' => ∃ s' env', h key s env = .exit s' env' ∧ StateRel p j' {s' with cu := min s'.cu s.cu}
    | .halt .ok _ => False
    | .halt _ _ => True

theorem follow {σ : Type} (prog : Sbpf.VerifiedProgram) (p : Svm.Program)
    (sysJ : Sbpf.SyscallHandler) (h : Svm.SyscallHandler σ) (hp : ProgRel prog p)
    :
    ∀ (n : Nat) (j out : Sbpf.VmState) (s : Svm.VmState) (env : σ) (F : Nat),
      StateRel p j s → Calls p sysJ h F s env → s.cu + 1 ≤ F → Sbpf.runFuel prog sysJ n j = .halt .ok out →
      ∃ s' env', Svm.runFuel p h F s env = .exit s' env' ∧ StateRel p out s' := by
  intro n
  induction n with
  | zero => intro j out s env F _ _ _ hr; cases hr
  | succ n ih =>
    intro j out s env F hs hI hF hr
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    unfold Calls at hI
    simp only [Meets] at hI
    rw [runFuel_succ]
    simp only [Sbpf.runFuel] at hr
    by_cases hat : ∃ key, AtSyscall prog j key
    · obtain ⟨key, hat⟩ := hat
      -- trjitt hands its handler the state after the call.
      have hcu : 0 < s.cu := by
        rcases Nat.eq_zero_or_pos s.cu with h0 | h0
        · have : j.cu ≤ 0 := hs.cu_le_zero.mpr h0
          simp [Sbpf.stepInsn, this] at hr
        · exact h0
      obtain ⟨s1, hst, hrel, -⟩ := syscallRefines prog p j s key hp hs hat hcu
      have hcu1 := (step_cu hst).2 key s1 rfl
      rw [hst]
      have hpos : ¬ j.cu ≤ 0 := fun h0 => by rw [hs.cu_le_zero] at h0; omega
      have hlt : ¬ j.pc ≥ prog.numSlots := by
        intro hge
        unfold AtSyscall at hat
        rw [Array.getElem?_eq_none (by rw [hp.size]; exact hge)] at hat
        cases hat
      have hsys := hI key _ s1 env (by rw [hst]; exact .inl ⟨rfl,rfl,rfl⟩) hrel
      unfold AtSyscall at hat
      simp only [Sbpf.stepInsn, hpos, hlt, ite_false, getElem!_of_getElem? hat, Insn.slots] at hr
      revert hsys hr
      cases sysJ key { j with cu := j.cu - 1, pc := j.pc + 1 } with
      | halt c st' =>
        intro hsys hr
        cases c <;> simp at hr
        exact hsys.elim
      | cont j' =>
        intro hsys hr
        obtain ⟨s'', env', hhx, hrel'⟩ := hsys
        simp only at hr
        simp only [hhx]
        obtain ⟨s3, env3, run, hrel3⟩ := ih j' out _ env' F' hrel' (fun k u a x met => hI k u a x (by rw [hst]; exact .inr (by rw [hhx]; exact met))) (by simp; omega) hr
        exact ⟨s3, env3, run, hrel3⟩
    · have hns : ∀ key, ¬ AtSyscall prog j key := fun key h => hat ⟨key, h⟩
      have hag := step_agrees prog p sysJ j s hp hs hns
      revert hag hr
      generalize Sbpf.stepInsn prog sysJ j = o
      intro hr hag
      cases o with
      | cont j' =>
        obtain ⟨s', hst, hrel, -⟩ := hag
        have hcu1 := (step_cu hst).1 s' rfl
        rw [hst]
        obtain ⟨s3, env3, run, hrel3⟩ := ih j' out s' env F' hrel (fun k u a x met => hI k u a x (by rw [hst]; exact met)) (by omega) hr
        exact ⟨s3, env3, run, hrel3⟩
      | halt c st' =>
        cases c <;> simp at hr
        subst hr
        obtain ⟨s', hst, hrel, -⟩ := hag
        rw [hst]
        exact ⟨s', env, rfl, hrel⟩


theorem forward {c : Course} {prog : VerifiedProgram} {h : SyscallHandler} {n : Nat} {j v : VmState}
    (run : Accepts prog h n j v) (program : ProgRel prog c.rp.program)
    (start : StateRel c.rp.program j c.start)
    (calls : Calls c.rp.program h c.handler (c.start.cu+1) c.start c.ctx) :
    ∃ s e, c.out = ⟨.ok (), s, e⟩ ∧ s.getReg 0 = 0 ∧ StateRel c.rp.program v s := by
  obtain ⟨s, e, done, rel⟩ := follow prog c.rp.program h c.handler program n j v c.start c.ctx _ start calls (Nat.le_refl _) run.1
  exact ⟨s, e, done, (rel.reg 0 (by decide)).symm.trans run.2, rel⟩

end

/-- An actual execution of this particular element of the vault history. -/
def Machine (day : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (Vs : Dg → Prop)
    (out : Assembled) (r : Past_) (h : SyscallHandler) (j v : VmState) : Prop :=
  Host day r.runtime K I h r.slot ∧ Entry j ∧ j.mem = r.input ∧ (∃ k, Accepts out.prog h k j v) ∧
    ∀ {m : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks r.runtime r.input m →
      Began r.input m c A L D l → Turn day r.runtime K I Vs Q r.before r.after m v.mem c A D l

theorem machine_of_member {day K Q I Vs out rs now W r} (life : Life day K Q I Vs out rs now W)
    (mem : r ∈ rs) : ∃ h j v, Machine day K Q I Vs out r h j v := by
  induction life with
  | deployed => cases mem
  | other _ _ _ _ _ _ ih => exact ih mem
  | ran _ _ host en _ ran turn _ ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst r
      exact ⟨_, _, _, host, en, rfl, ⟨_, ran⟩, turn⟩
    · exact ih later

/-- Equality of the input region suffices for all header reads, even
when the programs have different read-only data or stack images. -/
theorem input_word {g g' : GuestMem} (f : Flat g) (f' : Flat g')
    (eq : g.input.data = g'.input.data) {a : Nat} (lo : Vault.input ≤ a) (hi : a < 2 ^ 41) :
    wd g a = wd g' a := by
  have i0 : Vault.input = 17179869184 := rfl
  have := f.stackSize
  have := f'.stackSize
  unfold wd GuestMem.load
  simp only [offsetOf_eq, f.ro, f.stack, f.heap, f.input, f.ext, f'.ro, f'.stack, f'.heap, f'.input, f'.ext,
    UInt64.reduceToNat, size_bytes, lit_toNat (by omega : a < 2 ^ 64), eq]
  have := f.heapSize
  have := f'.heapSize
  have := f.roSize
  have := f'.roSize
  have : size MemWidth.b8 = 8 := rfl
  by_cases fits : a - 17179869184 + size MemWidth.b8 ≤ g'.input.data.size <;> ifs <;> symm <;> ifs <;> rfl

#assert_std_axioms follow forward machine_of_member input_word


/-- On the concrete checked input the account walk exists. No successful
execution of the instruction body is needed to obtain it. -/
theorem initial_walk {W : World} {I : Dg} {ns : List Passed} {data : List UInt8} (S : Runtime)
    (N : Allowed W ns) (d : data.length < 2 ^ 20) (pos : 0 < data.length) :
    ∃ m, Walks S (inputOf W I ns data) m ∧ Begins W I ns data m := by
  obtain ⟨F, La, Wh, -, _, rd⟩ := input_laid (I := I) N d
  let a := UInt64.ofNat (dataOf W ns)
  have read : Readable (inputOf W I ns data) a (size .b1) := fun i hi => rd i (by simp only [size] at hi; omega)
  let op := ((memOf (inputOf W I ns data)).byte a).toNat
  have first : (inputOf W I ns data).load .b1 a = some (.ofNat op) := by
    rw [load_word F read]
    apply congrArg some
    apply UInt64.toNat_inj.mp
    have small : op < 2 ^ 64 := Nat.lt_trans (UInt8.toNat_lt _) (by decide)
    change (UInt8.toUInt64 _).toNat = (UInt64.ofNat op).toNat
    rw [UInt8.toNat_toUInt64, lit_toNat small]
  obtain ⟨m0, m, ⟨n, hn⟩, _, _, val, K1, tag, B, _⟩ := starts (S := S) F La Wh pos first
  exact ⟨m, ⟨n, m0, _, hn _ (Nat.le_succ _), val, K1, tag⟩, B⟩

section
variable {day S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop}
  {out : Assembled} {W W' : World} {t : Nat} {h : SyscallHandler} {j v : VmState} {ns : List Passed} {data : List UInt8}
  (run : Machine day K Q I Vs out ⟨W, W', t, S, inputOf W I ns data⟩ h j v)

include run in
theorem model_account (N : Allowed W ns) (d : data.length < 2 ^ 20) (pos : 0 < data.length)
    {i : Nat} {k : Dg} {sign write : Bool} (hi : ns[i]? = some (Passed.new k sign write)) :
    W' k = ⟨v.mem, headOf W ns i⟩ ∧ Sound (W' k) := by
  obtain ⟨m, walked, began⟩ := initial_walk (I := I) S N d pos
  have turn := run.2.2.2.2 walked began
  have idx := (List.getElem?_eq_some_iff.mp hi).1
  have slot : headOf W ns i = slotAt W ns i := by unfold headOf; rw [hi]
  have len : lenOf W ns i = (W k).len := by unfold lenOf; rw [hi]
  have small := began.small idx
  rw [slot, len] at small
  have sh := (input_shows (I := I) N d hi).keeps (input_laid (I := I) N d).1 began.kept small.1 (by omega)
  have key : keyOf_ m (headOf W ns) i = k := by unfold keyOf_; rw [slot]; exact sh.key
  refine ⟨?_, turn.sound k⟩
  have eq := turn.after i idx
  rw [key] at eq
  exact eq

/-- Conditions at packet entry, at actual calls, and at the runtime's
output layout and accounting checks. Neither a VM exit nor the contents
of writable account headers are premises. -/
def Aligned (p : Packet) (prog : VerifiedProgram) (sys : SyscallHandler) (vm : VmState)
    (I : Dg) (ns : List Passed) (data : List UInt8) (W : World) : Prop :=
  ∃ n u rp sr,
    let start := p.input.beginTopLevel p.info 0
    let c := p.course n u rp sr
    Svm.maxInstructionStackDepth - start.stack.length = n + 1 ∧ start.push p.info = .ok u ∧
    p.env.bpfTarget? u p.info = some (rp, false) ∧ c.Older ∧ c.Clean ∧
    Svm.heapCost c.env.heapSize ≤ c.cu ∧ c.sr.buffer.data.toList = inputBytes W I ns data ∧
    Refine.ProgRel prog c.rp.program ∧ Refine.StateRel c.rp.program vm c.start ∧
    Calls c.rp.program sys c.handler (c.start.cu+1) c.start c.ctx ∧
    One c.out.vm.mem ∧ (inputOf_ c.out.vm.mem).size = c.sr.buffer.size ∧
    (∀ i, i < c.instr.accounts.size → (c.sr.metas.getD i default).vmKeyAddr = headOf W ns i + 8) ∧
    (∀ (i : Nat) k sign, ns[i]? = some (Passed.new k sign false) →
      (Acc.mk (guest c.out.vm.mem) (headOf W ns i)).hw aLamports = (W k).hw aLamports) ∧
    (Svm.deserializeParameters (.ofFeatures c.env.features)
      (Svm.pullAccounts c.sr.regions c.instr c.out.env.txn c.out.vm.mem)
      c.instr false c.sr.preLens (c.sr.bufferAfter c.out.vm.mem.input)).1 = .ok () ∧
    c.done.txn.pop.2 = .ok ()

include run in
theorem aligned_replay (N : Allowed W ns) (d : data.length < 2 ^ 20) (pos : 0 < data.length)
    {p : Packet} (aligned : p.Aligned out.prog h j I ns data W) : p.Replay I ns data W W' := by
  obtain ⟨n, u, rp, sr, depth, push, target, old, clean, heap, bytes, program, entry, calls,
    one, size, metas, framed, saved, balanced⟩ := aligned
  let c := p.course n u rp sr
  obtain ⟨_, accepted⟩ := run.2.2.2.1
  obtain ⟨s, e, done, zero, rel⟩ := forward (c := c) accepted program entry calls
  have reg : Refine.StateRel c.rp.program v c.out.vm := by rw [done]; exact rel
  have inp : v.mem.input.data = (guest c.out.vm.mem).input.data := by
    have idx : 0 < c.out.vm.mem.input.size := by rw [reg.mem.count]; omega
    have hx := reg.mem.input 0 idx
    have front : c.out.vm.mem.input[0]? = some c.out.vm.mem.input[0] := Array.getElem?_eq_getElem (by rw [reg.mem.count]; omega)
    change v.mem.input.data = inputOf_ c.out.vm.mem
    unfold inputOf_
    rw [front]
    exact hx.data
  refine ⟨n, u, rp, sr, depth, push, target, old, clean, heap, bytes, ?_, ?_, one, size, metas, ?_, saved, balanced⟩
  · change c.out.status = _
    rw [done]
  · change c.out.vm.getReg 0 = _
    rw [done]; exact zero
  · intro i k sign write hi
    obtain ⟨eq, sound⟩ := model_account run N d pos hi
    rw [eq] at sound
    have agree (off : Nat) (_lo : aOwner ≤ off) (up : off < aData) :
        (W' k).hw off = (Acc.mk (guest c.out.vm.mem) (headOf W ns i)).hw off := by
      rw [eq]
      have low : Vault.input ≤ headOf W ns i := sound.low
      have high : headOf W ns i < 2 ^ 40 := sound.high
      have : aData = 88 := rfl
      exact input_word (a := headOf W ns i + off) sound.flat (guest_flat one) inp (Nat.le_trans low (Nat.le_add_right _ _)) (by omega)
    exact ⟨agree, fun ro => (agree aLamports (by decide) (by decide)).trans (framed _ _ _ (ro ▸ hi))⟩


/-- A signed request that the runtime can load at the specified bank.
The caller supplies no terminal machine, bank transition or payment. -/
def Supplied (bank : Svm.SlotBank) (raw : ByteArray) (out : Assembled) (sys : SyscallHandler)
    (vm : VmState) (I : Dg) (ns : List Passed) (data : List UInt8) (W : World) : Prop :=
  Allowed W ns ∧ 0 < data.length ∧ data.length < 2^20 ∧ ∃ p,
    prepare bank raw = some p ∧ p.Names I ns data ∧ p.Aligned out.prog sys vm I ns data W

theorem supplied {bank raw} {p : Packet} (prepared : prepare bank raw = some p)
    (allowed : Allowed W ns) (length : 0 < data.length ∧ data.length < 2^20)
    (names : p.Names I ns data) (aligned : p.Aligned out.prog h j I ns data W) :
    Supplied bank raw out h j I ns data W :=
  ⟨allowed, length.1, length.2, p, prepared, names, aligned⟩

include run in
theorem available {bank raw} (request : Supplied bank raw out h j I ns data W) :
    Available bank raw I ns data W W' := by
  obtain ⟨allowed, pos, bound, p, prepared, names, aligned⟩ := request
  exact p.available_of_checked prepared names (aligned_replay run allowed bound pos aligned)

#tooth tooth_no_rejected_submission : ∀ {bank raw out h j I ns data W},
    prepare bank raw = none → ¬ Supplied bank raw out h j I ns data W := by
  rintro _ _ _ _ _ _ _ _ _ reject ⟨_, _, _, p, made, _⟩
  rw [reject] at made
  cases made

#assert_std_axioms supplied available tooth_no_rejected_submission

end

#assert_std_axioms initial_walk model_account aligned_replay

end SolanaLift.SolanaSquared.Whole.Packet

import RvLift.Arx.Fork

/-!
# A lifted region runs as its program says

`lift_sound`: for every configuration, region and entry state, if `lift` produces a program and
the entry state holds the region's code and read-only bytes and the known register values, gives
the program its inputs (the words `Cfg.srcs` names, then the port reads), every condition register
of the program's run is `1`, and the region's port accesses run against the port memory at entry,
then the machine's run passes through a state running at the region's exit pc with
every register, the memory (the region's stores over the entry memory, or after the stores went
into the port over the port's cells) and the output (the bytes its `write` calls appended) as the
lifter's final state says, read off the program's registers. `lift_out` restates it for the words
an `ArxCo` instance commits.

How many instructions that takes is not said: a region with a fork (`Cfg.forks`) is one program for both ways the
branch can go, and their lengths differ. The steps are `liftN_lifts`; `finish_ok` shows that the condition
registers the region's end adds (`B.chk`, one per run of excluded values) imply every pending condition.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx

section inv
variable {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word}

theorem knownOf_spec {cfg : Cfg} {r : Reg} {c : Word} (h : cfg.knownOf r = some c) : (r, c) ∈ cfg.known := by
  unfold Cfg.knownOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_of_find?_eq_some hp
  have he : p.1 = r := by simpa using List.find?_some hp
  rw [← he]; exact this

theorem start_ok (hinp : Entry cfg s0 P0 inp) (hn : inp.length = cfg.srcs.length + cfg.nport) (pc : Word) :
    OkInv cfg inp (St.start cfg pc) ∧ ∀ s, s = s0 → s0.status = .running → s0.pc = pc →
      (∀ p ∈ cfg.known, s0.reg p.1 = p.2) → Agrees s0 P0 inp (St.start cfg pc) s := by
  have hl : inp.length = (St.start cfg pc).b.nin := hn
  refine ⟨⟨hl, fun r => ?_, by simp [St.start], by simp [St.start], by simp [St.start],
    by simp [St.start], rfl, by simp [St.start], fun _ => rfl, fun h => by cases h⟩, ?_⟩
  · simp only [St.rd, St.start]
    split; · trivial
    split; · trivial
    split
    · rename_i _ _ hm
      exact (input_val hinp hl hm).1
    · trivial
  · rintro s rfl hrun hpc hknown
    refine ⟨hrun, hpc, fun r => ?_, rfl, rfl, by simp [St.start]⟩
    simp only [St.rd, St.start]
    split
    · rename_i hr; subst hr; rfl
    split
    · rename_i c hc; exact hknown _ (knownOf_spec hc)
    split
    · rename_i _ _ hm
      exact (input_val hinp hl hm).2.symm
    · rfl

/-- **The region's end.** `St.finish` adds one condition register per check and writes every lazy
sum: the machine values are the same, and if the final condition registers are `1`, so are the
earlier ones and every pending condition holds. -/
theorem finish_ok {σ σf : St} (h : OkInv cfg inp σ) (hf : σ.finish = some σf) :
    OkInv cfg inp σf ∧ σf.pcs = σ.pcs ∧ σf.pc = σ.pc ∧ σ.b.Ext σf.b ∧ σf.roms = σ.roms ∧
      (∀ s, Agrees s0 P0 inp σ s → Agrees s0 P0 inp σf s) ∧
      ((∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
        (∀ q ∈ σ.conds.toList, (σ.b.vals inp).getD q 0 = 1) ∧ ∀ e ∈ σ.pend, PendHolds (σ.b.vals inp) e) ∧
      σf.acc = σ.acc ∧ σf.flushed = σ.flushed := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · rename_i hck
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hck
    obtain ⟨hcov, hks⟩ := hck
    have hr : ∀ k ∈ checksOf σ.pend, k.r < (σ.b.vals inp).length := by
      intro k hk; rw [B.vals_length h.nin]; exact (hks k hk).2
    obtain ⟨c1, -, c3, c4⟩ := chks_res (checksOf σ.pend) σ.b h.nin hr
    have h1 := h.ext c1
    have ok1 : OkInv cfg inp
        { σ with b := (σ.b.chks (checksOf σ.pend)).1, conds := σ.conds ++ (σ.b.chks (checksOf σ.pend)).2.toArray } := by
      refine ⟨h1.nin, h1.regs, h1.log, h1.out, fun q hq => ?_, h1.pend, h1.nport, h1.acc, h1.unflushed, h1.carry⟩
      simp only [Array.toList_append, List.mem_append, List.toList_toArray] at hq
      rcases hq with hq | hq
      · exact h1.conds q hq
      · exact c3 q hq
    obtain ⟨σ2, h2, hf2⟩ := Option.bind_eq_some_iff.1 hf
    have f2 := forceRegs_ok (s0 := s0) (P0 := P0) _ ok1 h2
    obtain ⟨σ3, h3, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    have f3 := forceLog_ok (s0 := s0) (P0 := P0) _ _ f2.ok h3
    split at hf3
    · simp only [Option.some.injEq] at hf3; subst σ3
      have f := f2.trans f3
      refine ⟨f.ok, f.pcs, f.pc, c1.trans f.le.1, f.roms, fun s ha => f.agrees s ?_, fun hc => ?_, f.acc, f.flushed⟩
      · have a1 := ha.ext h c1
        exact ⟨a1.running, a1.pc, a1.regs, a1.mem, a1.input, a1.output⟩
      · obtain ⟨t, ht⟩ := f.le.1.vals (inp := inp)
        obtain ⟨t1, ht1⟩ := c1.vals (inp := inp)
        have hc1 : ∀ q ∈ σ.conds.toList ++ (σ.b.chks (checksOf σ.pend)).2,
            ((σ.b.chks (checksOf σ.pend)).1.vals inp).getD q 0 = 1 := by
          intro q hq
          have hq' : q ∈ σf.conds.toList := by
            rw [f.conds]; simpa [Array.toList_append] using hq
          have := hc q hq'
          rcases List.mem_append.1 hq with hq | hq
          · rw [ht, getD_append_lt (h1.conds q hq)] at this; exact this
          · rw [ht, getD_append_lt (c3 q hq)] at this; exact this
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · have := hc1 q (List.mem_append_left _ hq)
          rw [ht1, getD_append_lt (h.conds q hq)] at this; exact this
        · obtain ⟨k, hk, hcv⟩ := hcov e he
          obtain ⟨q, hq, hv⟩ := c4 k hk
          have h1q := hc1 q (List.mem_append_right _ hq)
          rw [hv] at h1q
          have hult := bit_eq_one h1q
          simp only [Chk.covers, Bool.and_eq_true, beq_iff_eq] at hcv
          obtain ⟨⟨her, hew⟩, hcov2⟩ := hcv
          unfold PendHolds
          rw [her, hew]
          exact chk_sound _ k.a k.K _ k.w (hks k hk).1 hult hcov2
    · simp at hf3
  · simp at hf

end inv

/-- `St.finish` leaves no lazy sum in a register or a stack slot. -/
theorem finish_noOff {σ σf : St} (hf : σ.finish = some σf) :
    (∀ r, (σf.rd r).isOff = false) ∧ (∀ e ∈ σf.log, e.y.isOff = false) ∧ ∀ z ∈ σf.out.toList, z.isOff = false := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · obtain ⟨σ2, -, hf2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨σ3, -, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    split at hf3
    · rename_i hno
      simp only [Option.some.injEq] at hf3; subst hf3
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hno
      refine ⟨fun r => hno.1.1 r (List.mem_finRange r), hno.1.2, fun z hz => ?_⟩
      have := Array.all_eq_true.1 hno.2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      simpa using this k (by simpa using hk)
    · simp at hf3
  · simp at hf

/-- **The lifter's invariant at a region's end**: for every input list of the program's length
whose first words are the inputs `cfg.srcs` names at some entry state, the final state names
registers of the program, its accesses' reads are the port-read inputs, and before a flush it has
no access. -/
theorem lift_ok {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) {s0 : State} {P0 : Mem} {inp : List Word} (hinp : Entry cfg s0 P0 inp)
    (hn : inp.length = cfg.srcs.length + cfg.nport) : OkInv cfg inp L.fin := by
  unfold lift at hL
  split at hL
  · rename_i σ hσ
    split at hL
    · obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      obtain ⟨o1, -⟩ := start_ok (cfg := cfg) hinp hn pc
      have okσ := (liftN_lifts (s0 := s0) (P0 := P0) hinp n o1 hσ).1
      exact (finish_ok (s0 := s0) (P0 := P0) okσ hfin).1
    · simp at hL
  · simp at hL

/-- Every port access of a lifted region reads a port-read input: input `cfg.srcs.length + j` for
some `j < cfg.nport`. -/
theorem lift_acc_rd {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) :
    ∀ x ∈ L.fin.acc.toList, cfg.srcs.length ≤ x.rd ∧ x.rd < cfg.srcs.length + cfg.nport := by
  let s0 : State := ⟨0, fun _ => 0, fun _ => 0, [], [], .running⟩
  have h := lift_ok hL (s0 := s0) (P0 := s0.mem) (inp := cfg.srcs.map (srcVal s0) ++ List.replicate cfg.nport 0)
    ⟨⟨_, rfl⟩, fun _ _ => rfl⟩ (by simp)
  intro x hx
  exact ⟨(h.acc x hx).2.1, (h.acc x hx).2.2.1⟩

/-- A lifted region that never wrote its stores into the port made no port access. -/
theorem lift_acc_flushed {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (h : L.fin.flushed = false) : L.fin.acc = #[] := by
  let s0 : State := ⟨0, fun _ => 0, fun _ => 0, [], [], .running⟩
  exact (lift_ok hL (s0 := s0) (P0 := s0.mem) (inp := cfg.srcs.map (srcVal s0) ++ List.replicate cfg.nport 0)
    ⟨⟨_, rfl⟩, fun _ _ => rfl⟩ (by simp)).unflushed h

/-- Pull the receiver's checks on the finished program back through the final register
materialization. In particular, the condition bits discharge the pending checks and the
extra registers appended by the finisher do not change any port access. -/
theorem facts_of_finish {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word} {σ σf : St}
    (okσ : OkInv cfg inp σ) (hfin : σ.finish = some σf) (hap : codeApart cfg σ = true)
    (hcode : ∀ p ∈ σf.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ σf.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hcond : ∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1)
    (hport : PortOk cfg P0 inp σf) :
    Facts cfg s0 P0 inp σ ∧ (∀ s, Agrees s0 P0 inp σ s → Agrees s0 P0 inp σf s) := by
  obtain ⟨-, fpcs, -, fext, froms, fag, fc, facc, -⟩ := finish_ok (s0 := s0) (P0 := P0) okσ hfin
  obtain ⟨hc1, hc2⟩ := fc hcond
  simp only [codeApart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hap
  obtain ⟨hap1, hap2⟩ := hap
  have hap' : ∀ p ∈ σ.pcs.toList, ∀ r ∈ σ.log, r.overlaps p 4 = false := by
    intro p hp r hr
    have := List.all_eq_true.1 hap1 r hr
    rw [← Array.all_toList] at this
    simpa using List.all_eq_true.1 this p hp
  have hro : σ.flushed = true → ∀ p ∈ σ.pcs.toList, ∀ i < 4, cfg.ro (p + BitVec.ofNat 64 i) = true := by
    intro hf p hp i hi
    rcases hap2 with h2 | h2
    · rw [hf] at h2; cases h2
    · have := Array.all_eq_true.1 h2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have := this k (by simpa using hk)
      simp only [List.all_eq_true, List.mem_range] at this
      simpa using this i hi
  have hpσ : PortOk cfg P0 inp σ := by
    obtain ⟨u, hu⟩ := fext.vals (inp := inp)
    unfold PortOk at hport ⊢
    rw [facc, hu, accW_append u okσ.acc] at hport
    exact hport
  exact ⟨⟨fun p hp => hcode p (by rw [fpcs]; exact hp),
      fun p hp r hr i hi => byte_far r p 4 i hi (by decide) (hap' p hp r hr), hro, hc1, hc2,
      fun x hx => hrom x (by rw [froms]; exact hx), hpσ⟩, fag⟩

/-- **A lifted region runs as its program says.** For every configuration `cfg`, start `pc`,
length `n`, directions and lifted region `L` (`lift cfg pc n dirs = some L`), and every machine
state `s0` running at `pc`: let `inp` be the input words `cfg.srcs` names at `s0` followed by the
`cfg.nport` port reads `prd`, and `vs` the registers of the program's run on them
(`evalOps inp L.prog.ops`). If every condition register of `L` is `1` in `vs`, the registers
`cfg.known` names hold their values, `s0`'s memory holds `cfg.code` at each pc of the region and
`cfg.rom` at each read-only address it read, the port memory `P0` at entry is `s0`'s memory outside
the carried stores, and the region's port accesses (their words read off `vs`) run against `P0`,
then the machine's run passes through a state `s` that runs at `L.fin.pc`, and its
registers, memory (the region's stores over the entry memory, or after a flush over the port's
cells), input and output (the entry output and the bytes the region wrote) are those
`Agrees s0 P0 inp L.fin` reads off `vs`. `lift` itself checks that no store shares a byte with an
instruction the region fetched and that, once the stores went into the port, every fetched byte is
one no store reaches.

Who discharges the hypotheses: `hinp`, the condition registers and the program registers' values
come from the proof of the program's relation (`Dsig.Compiler.Arx.rel_sound`, `lift_out`) with the
input words wired to the machine state's and the port reads to the memory argument's; `hknown`
from the state the region starts in (the stack pointer and return address the code before it set);
`hcode` and `hrom` from the ELF loader (the text and data segments in memory,
`RvLift.Elf.initState`) and from no store having written them; `hP0` and `hport` from the memory
argument that checks the accesses of every region (`RvLift.Arx.PortRun`, discharged from the
memory check's validity by the plan's soundness). -/
theorem lift_sound {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp : List Word) {prd : List Word} (hinp : inp = cfg.srcs.map (srcVal s0) ++ prd) (hprd : prd.length = cfg.nport)
    (hknown : ∀ p ∈ cfg.known, s0.reg p.1 = p.2)
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ L.fin.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hcond : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1)
    (P0 : Mem) (hP0 : ∀ x, (∀ p ∈ cfg.carry, ¬ (x - p.1).toNat < p.2.bytes) → s0.mem x = P0 x)
    (hport : PortRun (cellFree cfg) P0 (L.fin.acc.toList.map (PA.val (evalOps inp L.prog.ops)))) :
    ∃ s, Leads s0 s ∧ Agrees s0 P0 inp L.fin s := by
  have he : Entry cfg s0 P0 inp := ⟨⟨prd, hinp⟩, hP0⟩
  have hn : inp.length = cfg.srcs.length + cfg.nport := by rw [hinp, List.length_append, List.length_map, hprd]
  unfold lift at hL
  split at hL
  · rename_i σ hσ
    split at hL
    · rename_i hap
      obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      obtain ⟨o1, a1⟩ := start_ok (cfg := cfg) he hn pc
      have ln := liftN_lifts (s0 := s0) (P0 := P0) he n o1 hσ
      have okσ := ln.1
      obtain ⟨hfacts, fag⟩ := facts_of_finish (s0 := s0) okσ hfin hap hcode hrom hcond hport
      obtain ⟨s, l, ag⟩ := ln.2.2 s0 (a1 s0 rfl hrun hpc hknown) hfacts
      exact ⟨s, l, fag _ ag⟩
    · simp at hL
  · simp at hL

/-! ## In the words an `ArxCo` instance commits -/

/-- A symbol's value read off the program's output words `out`: a register symbol is the output
word that carries it. -/
def Lifted.outVal (L : Lifted) (s0 : State) (out : List Word) : Sym → Word
  | .reg i _ => out.getD (L.prog.outputs.idxOf i) 0
  | y => y.val s0 []

/-- A port access's words read off an instance's words: the key and the written word from the
output words that carry their registers, the word read from the input words (for a read, it is
also the word written). -/
def Lifted.accVal (L : Lifted) (s0 : State) (inp out : List Word) (x : PA) : PW :=
  ⟨L.outVal s0 out (.reg x.key ones), inp.getD x.rd 0,
    match x.wr with
    | some w => L.outVal s0 out (.reg w ones)
    | none => inp.getD x.rd 0⟩

theorem getD_map_idxOf {outs : List Nat} {f : Nat → Word} {i : Nat} (h : i ∈ outs) :
    (outs.map f).getD (outs.idxOf i) 0 = f i := by
  have hi := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp

theorem outVal_eq {L : Lifted} {s0 : State} {inp : List Word} {y : Sym} (hn : y.isOff = false)
    (hy : ∀ i nz, y = .reg i nz → i ∈ L.prog.outputs) :
    L.outVal s0 (L.prog.eval inp) y = y.val s0 (evalOps inp L.prog.ops) := by
  cases y with
  | reg i nz =>
    simp only [Lifted.outVal, Prog.eval, Sym.val]
    exact getD_map_idxOf (hy i nz rfl)
  | off => simp [Sym.isOff] at hn
  | _ => rfl

theorem lift_prog {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) :
    L.prog = ⟨cfg.srcs.length + cfg.nport, L.fin.b.ops.toList, outputsOf L.fin⟩ ∧
      (∀ r, (L.fin.rd r).isOff = false) ∧ (∀ e ∈ L.fin.log, e.y.isOff = false) ∧
      ∀ z ∈ L.fin.out.toList, z.isOff = false := by
  unfold lift at hL
  split at hL
  · split at hL
    · obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      exact ⟨rfl, finish_noOff hfin⟩
    · simp at hL
  · simp at hL

/-- **`lift_sound` for committed words.** If an `ArxCo` instance's input, advice and output
words `(inp, adv, out)` are in the relation of the lifted program (`Rel`, which `ArxCo` proves),
its input words are the machine's followed by the port reads (`hinp`, `hprd`, the wiring), its
first `conds.size` output words are `1` (public words the receiver pins), the port memory at entry
is the entry memory outside the carried stores (`hP0`), and the region's accesses, read off the
instance's words (`Lifted.accVal`), run against it (`hport`, the memory argument), then the region
runs as `lift_sound` says with every register, store, access and output byte read off the
instance's words (`Lifted.outVal`). -/
theorem lift_out {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp adv out : List Word) {prd : List Word} (hinp : inp = cfg.srcs.map (srcVal s0) ++ prd) (hprd : prd.length = cfg.nport)
    (hknown : ∀ p ∈ cfg.known, s0.reg p.1 = p.2)
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ L.fin.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hrel : Rel L.prog inp adv out) (hcond : ∀ q < L.fin.conds.size, out.getD q 0 = 1)
    (P0 : Mem) (hP0 : ∀ x, (∀ p ∈ cfg.carry, ¬ (x - p.1).toNat < p.2.bytes) → s0.mem x = P0 x)
    (hport : PortRun (cellFree cfg) P0 (L.fin.acc.toList.map (L.accVal s0 inp out))) :
    ∃ s, Leads s0 s ∧ s.status = .running ∧ s.pc = L.fin.pc ∧
      (∀ r, s.reg r = L.outVal s0 out (L.fin.rd r)) ∧
      s.mem = storeMem (if L.fin.flushed then portMem P0 (L.fin.acc.toList.map (L.accVal s0 inp out))
        else s0.mem) (L.outVal s0 out) L.fin.log ∧
      s.input = s0.input ∧
      s.output = s0.output ++ L.fin.out.toList.map fun y => (L.outVal s0 out y).setWidth 8 := by
  have hout := rel_sound _ _ _ _ hrel
  obtain ⟨hp, hno1, hno2, hno3⟩ := lift_prog hL
  have hn : inp.length = cfg.srcs.length + cfg.nport := by rw [hinp, List.length_append, List.length_map, hprd]
  have hok := lift_ok hL (s0 := s0) (P0 := P0) ⟨⟨prd, hinp⟩, hP0⟩ hn
  have hcond' : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have := hcond k (by simpa using hk)
    rw [hout, Prog.eval, hp] at this
    simp only [outputsOf] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by simpa using hk),
      List.getElem?_eq_getElem hk] at this
    simpa [hp] using this
  -- every register the program's outputs carry
  have hin : ∀ i, (i ∈ ((List.finRange 32).flatMap fun r => symOut (L.fin.rd r)) ++
      L.fin.log.flatMap (fun e => symOut e.y) ++ L.fin.out.toList.flatMap symOut ++
      L.fin.acc.toList.flatMap fun x => x.key :: x.wr.toList) → i ∈ L.prog.outputs := by
    intro i hi
    rw [hp]
    simp only [outputsOf, List.mem_append]
    right
    rw [List.mem_eraseDups]
    exact hi
  have hmem : ∀ y : Sym, (y ∈ (List.finRange 32).map L.fin.rd ∨ y ∈ L.fin.log.map (·.y) ∨ y ∈ L.fin.out.toList) →
      L.outVal s0 out y = y.val s0 (evalOps inp L.prog.ops) := by
    intro y hy
    rw [hout]
    apply outVal_eq
    · rcases hy with hy | hy | hy
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy; exact hno1 r
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact hno2 e he
      · exact hno3 y hy
    intro i nz rfl
    apply hin
    rcases hy with hy | hy | hy
    · obtain ⟨r, -, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨r, List.mem_finRange r, by rw [hr]; simp [symOut]⟩)))
    · obtain ⟨e, he, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨e, he, by rw [hr]; simp [symOut]⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hy, by simp [symOut]⟩))
  -- the accesses' words
  have hacc : ∀ x ∈ L.fin.acc.toList, L.accVal s0 inp out x = PA.val (evalOps inp L.prog.ops) x := by
    intro x hx
    have hxo : ∀ i ∈ x.key :: x.wr.toList, i ∈ L.prog.outputs := fun i hi =>
      hin i (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hi⟩))
    have hrd : (evalOps inp L.prog.ops).getD x.rd 0 = inp.getD x.rd 0 := by
      obtain ⟨t, ht, -⟩ := evalOps_prefix L.prog.ops inp
      rw [ht, getD_append_lt (by have := (hok.acc x hx).2.2.1; omega)]
    have hreg : ∀ i ∈ x.key :: x.wr.toList, L.outVal s0 out (.reg i ones) = (evalOps inp L.prog.ops).getD i 0 :=
      fun i hi => by rw [hout]; exact outVal_eq rfl (fun j _ e => by cases e; exact hxo i hi)
    unfold Lifted.accVal PA.val
    rw [hreg x.key (List.mem_cons_self ..), hrd]
    congr 1
    rcases hw : x.wr with _ | w
    · simp only [Option.getD_none]; exact hrd.symm
    · simp only [Option.getD_some]
      exact hreg w (by rw [hw]; simp)
  have hacc' : L.fin.acc.toList.map (L.accVal s0 inp out) = L.fin.acc.toList.map (PA.val (evalOps inp L.prog.ops)) :=
    List.map_congr_left hacc
  obtain ⟨s, ls, a⟩ := lift_sound hL s0 hrun hpc inp hinp hprd hknown hcode hrom hcond' P0 hP0 (by rw [← hacc']; exact hport)
  refine ⟨s, ls, a.running, a.pc, fun r => ?_, ?_, a.input, ?_⟩
  · rw [a.regs r, hmem _ (Or.inl (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))]; rw [hp]; rfl
  · rw [a.mem, hacc', show evalOps inp L.prog.ops = L.fin.b.vals inp by rw [hp]; rfl]
    apply storeMem_congr
    intro e he
    rw [hmem _ (Or.inr (Or.inl (List.mem_map.2 ⟨e, he, rfl⟩))), hp]; rfl
  · rw [a.output]; congr 1; apply List.map_congr_left; intro y hy
    rw [hmem _ (Or.inr (Or.inr hy)), hp]; rfl

#assert_std_axioms facts_of_finish lift_sound lift_out lift_ok lift_acc_rd lift_acc_flushed finish_ok chks_res chk_sound addiw_offVal base_ro
  add_res sub_res or_res and_res cond_res srliw_eq slliw_eq sraiw_eq sext_lo ext_res lookup_ok assemble_bits
  block_res bits_res

end RvLift.Arx

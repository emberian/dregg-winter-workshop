import RvLift.Arx.Plan
import RvLift.Arx.Sound

/-!
# A whole run from its plan

The RISC-V machine is an interface of the plan protocol `Dsig.Compiler.SlabPlan` (`iface`: the
receiver's abstract states `AState` and `Desc`), and a plan's regions are a tier over it
(`liftTier`): a lifted segment (`Seg`, its instances are `segNext`'s, each one the lifted program
proved by its `ArxCo` instance, `progRel`), or a `read` of the private input (`readNext`). A
segment's soundness is `expandReps_sound`: if the instances of one segment hold, the run passes from
a state the old abstract state describes to one the new one describes (`inst_sound`, from
`lift_out`). A read's is `read_sound`.

`tier_run`: for every tier over `iface` and every plan, if the receiver's `Tier.expand` from
`AState.init` ends at the exit call with code `0` (`AState.exits`) and every instance holds, then
there is a private input, of eight bytes per word the plan read, from which the machine run from the
ELF's initial state halts with exit code `0` having written the bytes the final abstract state names
(`AState.out`); a corollary of `Tier.plan_run`. `plan_sound` is `tier_run` at `liftTier`.

Who discharges the hypotheses: `imageOk` is checked by `Elf.parse`; the expansion and `exits` are
computed by the receiver; for each instance `k`, its program's relation on (inputs, some advice,
outputs) is what that program's `ArxCo` proves (`RvLift.Arx.arxTmpl_rel` for an instance of its
template in a plan's key), the inputs being the links' values is the key's wiring (an input word
renamed onto an earlier output word or a constant's pool word, `SlabPlan.planKey_sat`), and the
pins are rows of the same key.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabPlan (AVal Outs Inst Iface Tier)

/-- The port's memory after `A`'s accesses under `W`: the image with their writes. -/
def AState.pmem (e : Elf) (W : Outs) (A : AState) : Mem := portMem e.initMem (A.acc.map (AAcc.eval W))

/-- `A`'s accesses run against the image under `W` (`PortRun` at the keys the port holds). This is
what the port's contract gives (`portRun_of_valid`). -/
def AState.PortOk (e : Elf) (W : Outs) (A : AState) : Prop :=
  PortRun e.portKey e.imageByte (A.acc.map (AAcc.eval W))

/-- The bytes of words, eight a word, the low byte first. -/
def wordsBytes (vs : List Word) : List (BitVec 8) := vs.flatMap fun v => (List.range 8).map (byteOf v)

theorem wordsBytes_length : ∀ vs : List Word, (wordsBytes vs).length = 8 * vs.length
  | [] => rfl
  | v :: vs => by
    have := wordsBytes_length vs
    simp only [wordsBytes, List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons] at this ⊢
    omega

theorem wordsBytes_append (a b : List Word) : wordsBytes (a ++ b) = wordsBytes a ++ wordsBytes b := by
  simp [wordsBytes]

/-- The input `A` has read, under `W`. -/
def AState.read (W : Outs) (A : AState) : List (BitVec 8) := wordsBytes (A.inp.map (AVal.eval W))

/-- What `A` has seen of its surroundings under `W`: its accesses run against the image, and what it
has read is the start of the private input `I`. -/
structure AState.Seen (e : Elf) (I : List (BitVec 8)) (W : Outs) (A : AState) : Prop where
  port : A.PortOk e W
  read : A.read W <+: I

/-- The machine state `s` is what `A` says, given every instance's output words `W`: what is left
of the private input `I` is what `A` has not read, and its output is `A.out`'s bytes. Memory is the
port's memory (`AState.pmem`) under `A`'s stores. -/
structure Desc (e : Elf) (I : List (BitVec 8)) (W : Outs) (A : AState) (s : State) : Prop where
  running : s.status = .running
  pc : s.pc = A.pc
  regs : ∀ r, s.reg r = (A.reg r).eval W
  mem : s.mem = storeMem (A.pmem e W) (AVal.eval W) A.log
  input : s.input = I.drop (8 * A.inp.length)
  output : s.output = A.out.map fun v => (v.eval W).setWidth 8

section
variable {e : Elf} {I : List (BitVec 8)} {W : Outs} {A : AState} {s : State}

theorem initMem_fun (he : e.imageOk = true) : e.initMem = e.imageByte := funext (initMem_eq e he)

theorem PortRun.mono {ok ok' : Word → Bool} (h : ∀ k, ok k = true → ok' k = true) :
    ∀ {P : Mem} {ops : List PW}, PortRun ok P ops → PortRun ok' P ops
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2, h3, h4⟩ => ⟨h _ h1, h2, h3, PortRun.mono h h4⟩

/-- A byte no allowed cell holds keeps its value through the accesses. -/
theorem portMem_far {ok : Word → Bool} {x : Word} (hx : ∀ k, ok k = true → ¬ (x - k).toNat < 8) :
    ∀ {P : Mem} {ops : List PW}, PortRun ok P ops → portMem P ops x = P x
  | _, [], _ => rfl
  | P, o :: t, ⟨h1, _, _, h4⟩ => by
    show portMem (P.write64 o.key o.wr) t x = P x
    rw [portMem_far hx h4, RvLift.Isa.Mem.write64_apply, ite_eq_right (hx _ h1)]

/-- A byte of a non-writable segment is in no cell the port holds. -/
theorem portKey_far {k x : Word} (hk : e.portKey k = true) (hx : (e.romByte x).isSome = true) :
    ¬ (x - k).toNat < 8 := by
  intro hlt
  simp only [Elf.portKey, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at hk
  have := hk.2 _ hlt
  rw [show k + BitVec.ofNat 64 (x - k).toNat = x by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
  rw [this] at hx; cases hx

theorem byteC_ok (he : e.imageOk = true) (hd : Desc e I W A s) (hp : A.PortOk e W) {x : Word}
    {b : BitVec 8} (h : A.byteC e x = some b) : s.mem x = b := by
  rw [hd.mem, storeMem_apply]
  unfold AState.byteC at h
  split at h
  · rename_i r hr
    rw [hr]
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      simp only [hc, AVal.eval]
    · cases h
  · rename_i hr
    rw [hr]
    unfold AState.imageC at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      rw [AState.pmem, initMem_fun he]
      rcases Bool.or_eq_true_iff.1 hc with h0 | h0
      · rw [List.isEmpty_iff.1 h0]; rfl
      · exact portMem_far (fun k hk => portKey_far hk h0) hp
    · cases h

theorem srcOf_ok (he : e.imageOk = true) (hd : Desc e I W A s) (hp : A.PortOk e W) {src : Src} {v : AVal}
    (h : A.srcOf e src = some v) : srcVal s src = v.eval W := by
  cases src with
  | reg r =>
    simp only [AState.srcOf, Option.some.injEq] at h; subst h
    exact hd.regs r
  | mem a =>
    simp only [AState.srcOf] at h
    split at h
    · rename_i hall
      simp only [Option.some.injEq] at h; subst h
      simp only [srcVal, AVal.eval]
      apply read64_congr
      intro i hi
      have hs := List.all_eq_true.1 hall i (List.mem_range.2 hi)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
      rw [byteC_ok he hd hp hb, hb]; rfl
    · split at h
      · rename_i r hf
        split at h
        · rename_i hr
          simp only [Option.some.injEq] at h; subst h
          have := load_storeMem_some .ld (A.pmem e W) (AVal.eval W) A.log a r hf
            (by rw [hr.1, hr.2]; simp [LOp.width, SWidth.bytes])
          simp only [LOp.load, LOp.ext, hr.1, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero,
            BitVec.ushiftRight_zero] at this
          simp only [srcVal, hd.mem]; exact this
        · cases h
      · cases h

end

/-! ## The code span, the flattened region and runs -/

theorem foldl_min_le (l : List Word) (m : Word) :
    (l.foldl (fun m p => if p.toNat < m.toNat then p else m) m).toNat ≤ m.toNat ∧
      ∀ p ∈ l, (l.foldl (fun m p => if p.toNat < m.toNat then p else m) m).toNat ≤ p.toNat := by
  induction l generalizing m with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (if q.toNat < m.toNat then q else m)
    by_cases hq : q.toNat < m.toNat
    · simp only [hq, ite_true] at h1 h2 ⊢; exact ⟨by omega, by omega, h2⟩
    · simp only [hq, ite_false] at h1 h2 ⊢; exact ⟨by omega, by omega, h2⟩

theorem foldl_max_ge (l : List Word) (m : Word) :
    m.toNat ≤ (l.foldl (fun m p => if m.toNat < p.toNat then p else m) m).toNat ∧
      ∀ p ∈ l, p.toNat ≤ (l.foldl (fun m p => if m.toNat < p.toNat then p else m) m).toNat := by
  induction l generalizing m with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (if m.toNat < q.toNat then q else m)
    by_cases hq : m.toNat < q.toNat
    · simp only [hq, ite_true] at h1 h2 ⊢; exact ⟨by omega, by omega, h2⟩
    · simp only [hq, ite_false] at h1 h2 ⊢; exact ⟨by omega, by omega, h2⟩

/-- Each fetched instruction lies in the code span. -/
theorem codeSpan_mem {pcs : Array Word} {p : Word} (hp : p ∈ pcs.toList) :
    (codeSpan pcs).1.toNat ≤ p.toNat ∧ p.toNat + 4 ≤ (codeSpan pcs).1.toNat + (codeSpan pcs).2 := by
  unfold codeSpan
  cases h0 : pcs[0]? with
  | none =>
    have : pcs.toList = [] := by
      cases pcs with | mk l => cases l with
        | nil => rfl
        | cons a l => simp at h0
    rw [this] at hp; cases hp
  | some p0 =>
    simp only
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have a := (foldl_min_le pcs.toList p0).2 p hp
    have b := (foldl_max_ge pcs.toList p0).2 p hp
    omega

/-- A store that shares no byte with the span shares none with an instruction inside it. -/
theorem overlaps_of_span {α : Type} (r : Rec α) (lo p : Word) (len : Nat) (h1 : lo.toNat ≤ p.toNat)
    (h2 : p.toNat + 4 ≤ lo.toNat + len) (h : r.overlaps lo len = false) : r.overlaps p 4 = false := by
  have := bytes_le8 r.w; have := bytes_pos r.w
  simp only [Rec.overlaps, Bool.or_eq_false_iff, decide_eq_false_iff_not, BitVec.toNat_sub] at h ⊢
  have := r.a.isLt; have := p.isLt; have := lo.isLt
  omega

theorem flat_rd (L : Lifted) (r : Reg) : L.flat.fin.rd r = L.fin.rd r := by
  simp only [Lifted.flat, St.rd]
  split
  · rfl
  · exact congrFun (regArr_get L.fin.regs) r

theorem flat_roms (L : Lifted) (x : Word) : x ∈ L.flat.fin.roms.toList ↔ x ∈ L.fin.roms.toList := by
  simp only [Lifted.flat, List.toList_toArray, List.mem_eraseDups]

theorem runFrom_stopped {s : State} (h : s.status ≠ .running) (n k : Nat) : runFrom n k s = (k, s) := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold runFrom
    split <;> simp_all

theorem runFrom_k (n k : Nat) (s : State) : (runFrom n k s).2 = (runFrom n 0 s).2 := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom]
    cases s.status with
    | running => rw [ih (k + 1), ih 1]
    | halted c => rfl
    | fault f => rfl

theorem runFrom_add (a b k : Nat) (s : State) :
    runFrom (a + b) k s = runFrom b (runFrom a k s).1 (runFrom a k s).2 := by
  induction a generalizing k s with
  | zero => simp [runFrom]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runFrom]
    cases hs : s.status with
    | running => exact ih _ _
    | halted c => simp only; rw [runFrom_stopped (by rw [hs]; simp)]
    | fault f => simp only; rw [runFrom_stopped (by rw [hs]; simp)]

theorem run_add (a b : Nat) (s : State) : (run (a + b) s).2 = (run b (run a s).2).2 := by
  simp only [run]; rw [runFrom_add, runFrom_k]

/-! ## One instance -/

theorem storeMem_dropAll {α : Type} (m : Mem) (val : α → Word) (l1 l2 : List (Rec α)) (keep : Rec α → Bool)
    (hk : ∀ r ∈ l1, keep r = false → ∃ r2 ∈ l2, r.within r2 = true) :
    storeMem m val (l1.filter keep ++ l2) = storeMem m val (l1 ++ l2) := by
  funext x
  rw [storeMem_apply, storeMem_apply]
  simp only [List.reverse_append, List.find?_append]
  cases h2 : l2.reverse.find? (·.covers x) with
  | some r => rfl
  | none =>
    simp only [Option.none_or]
    rw [← List.filter_reverse, find?_filter_of]
    intro r hr hkr
    cases hc : r.covers x
    · rfl
    · obtain ⟨r2, hr2, hw⟩ := hk r (List.mem_reverse.1 hr) hkr
      rw [List.find?_eq_none] at h2
      exact absurd (covers_within hw hc) (by simpa using h2 r2 (List.mem_reverse.2 hr2))

theorem getD_isSome {β : Type} {o : Option β} {d : β} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

section
variable {e : Elf} {I : List (BitVec 8)} {W : Outs} {A : AState} {s : State}

theorem getD_range_map {f : Nat → Word} {m q : Nat} (h : q < m) : ((List.range m).map f).getD q 0 = f q := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A lifted region's condition registers are among its program's outputs (the first ones). -/
theorem conds_le {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) : L.fin.conds.size ≤ L.prog.outputs.length := by
  rw [(lift_prog hL).1]
  simp only [outputsOf, List.length_append, Array.length_toList]
  omega

theorem symA_ok (hd : Desc e I W A s) {L : Lifted} {k : Nat} {y : Sym} {v : AVal}
    (h : symA L k A y = some v) : L.outVal s ((List.range L.prog.outputs.length).map (W k)) y = v.eval W := by
  cases y with
  | const c => simp only [symA, Option.some.injEq] at h; subst h; rfl
  | reg i nz =>
    simp only [symA] at h
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h; subst h
      exact getD_range_map (List.idxOf_lt_length_of_mem hi)
    · cases h
  | init r =>
    simp only [symA, Option.some.injEq] at h; subst h
    show s.reg r = _
    exact hd.regs r
  | off => simp [symA] at h

theorem lift_cfg {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) : L.cfg = cfg := by
  unfold lift at hL
  split at hL
  · split at hL
    · obtain ⟨σf, -, rfl⟩ := Option.map_eq_some_iff.1 hL; rfl
    · cases hL
  · cases hL

theorem cellFree_of_portKey {cfg : Cfg} (hro : cfg.ro = fun x => (e.romByte x).isSome) {k : Word}
    (hk : e.portKey k = true) : cellFree cfg k = true := by
  have hk' := hk
  simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Option.isNone_iff_eq_none] at hk'
  have hc : k &&& ~~~7 = k := aligned_self hk'.1
  simp only [cellFree, hro, hc, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro i hi
  simp [hk'.2 i hi]

/-- **One instance.** If the machine state is what `A` says, the instance's program is the lift of
its region with a configuration whose code is the ELF's and whose port configuration is `A`'s (the
carried stores, the non-writable bytes), the receiver's checks pass, its input words are its links'
values and its port reads, its words are in the program's relation with its outputs `W[k]`, and its
pinned output words hold, then after the region's length the machine state is what `A.next` says,
when every access up to the new abstract state's runs against the image (`AState.PortOk`). -/
theorem inst_sound (he : e.imageOk = true) (hd : Desc e I W A s) {cfg : Cfg} (hcode : cfg.code = e.codeWord)
    (hro : cfg.ro = fun x => (e.romByte x).isSome)
    {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted} (hL : lift cfg pc n dirs = some L)
    (hc : A.check e cfg L.flat pc = true) {k : Nat} {A' : AState} (hnx : A.next L.flat k = some A') {ls : List AVal} (hls : A.links e cfg.srcs = some ls)
    {adv : List Word}
    (hrel : Rel L.prog (ls.map (AVal.eval W) ++ (List.range cfg.nport).map (fun j => W k (L.prog.outputs.length + j)))
      adv ((List.range L.prog.outputs.length).map (W k)))
    (hpin : ∀ q ∈ AState.pins L.flat, W k q.1 = q.2) (hport : A'.PortOk e W) :
    Desc e I W A' (run n s).2 := by
  have hm := initMem_fun he
  have hLc := lift_cfg hL
  -- the new abstract state
  unfold AState.next at hnx
  split at hnx
  case isFalse => cases hnx
  rename_i hok
  simp only [Option.some.injEq] at hnx; subst hnx
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hregs, hlog⟩, hout⟩, hacc⟩ := hok
  have hacc' : ∀ x ∈ L.fin.acc.toList, x.key ∈ L.prog.outputs ∧ ∀ w ∈ x.wr, w ∈ L.prog.outputs := by
    intro x hx
    rw [← Array.all_toList] at hacc
    have := List.all_eq_true.1 hacc x (by simpa [Lifted.flat] using hx)
    simp only [Bool.and_eq_true, List.contains_iff_mem, Option.all_eq_true] at this
    exact ⟨by simpa [Lifted.flat] using this.1, fun w hw => by simpa [Lifted.flat] using this.2 w hw⟩
  have hPA : A.PortOk e W := by
    have := hport
    simp only [AState.PortOk, List.map_append] at this
    exact (PortRun.append.1 this).1
  rcases hcs : codeSpan L.fin.pcs with ⟨lo, len⟩
  have hc' := hc
  simp only [AState.check, Lifted.flat] at hc'
  rw [hcs] at hc'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨hpc, hkn⟩, hspan⟩, hrom⟩, hro'⟩, hcar⟩ := hc'
  -- the inputs
  have hlen : ls.length = cfg.srcs.length := by
    unfold AState.links at hls
    split at hls
    · simp only [Option.some.injEq] at hls; subst hls; simp
    · cases hls
  have hinp' : ls.map (AVal.eval W) = cfg.srcs.map (srcVal s) := by
    unfold AState.links at hls
    split at hls
    · rename_i hall
      simp only [Option.some.injEq] at hls; subst hls
      rw [List.map_map]; apply List.map_congr_left; intro x hx
      simp only [Function.comp]
      rw [srcOf_ok he hd hPA (getD_isSome (List.all_eq_true.1 hall x hx))]
    · cases hls
  -- the known registers, code and read-only bytes
  have hknown : ∀ p ∈ cfg.known, s.reg p.1 = p.2 := by
    intro p hp'; rw [hd.regs]
    rw [hkn p hp']; rfl
  have hcode' : ∀ p ∈ L.fin.pcs.toList, s.mem.read32 p = cfg.code p := by
    intro p hp'
    have hb := codeSpan_mem hp'
    rw [hcs] at hb
    rw [hd.mem, read32_storeMem _ _ _ _ (fun r hr => by
      have := hspan r hr
      simp only [Bool.not_eq_true'] at this
      exact overlaps_of_span r lo p len hb.1 hb.2 this), hcode]
    have hpm : (A.pmem e W).read32 p = e.initMem.read32 p := by
      rcases Bool.or_eq_true_iff.1 hro' with h0 | h0
      · simp only [AState.pmem, List.isEmpty_iff.1 h0]; rfl
      · apply read32_congr
        intro i hi
        simp only [AState.pmem]
        rw [← Array.all_toList] at h0
        have hx : (e.romByte (p + BitVec.ofNat 64 i)).isSome = true := by
          have := List.all_eq_true.1 h0 p hp'
          simp only [List.all_eq_true, List.mem_range] at this
          exact this i hi
        rw [initMem_fun he]
        exact portMem_far (fun k hk => portKey_far hk hx) hPA
    rw [hpm, hm]; rfl
  have hrom' : ∀ x ∈ L.fin.roms.toList, s.mem x = (cfg.rom x).getD 0 := by
    intro x hx
    have hrom2 := hrom
    rw [← Array.all_toList] at hrom2
    have := List.all_eq_true.1 hrom2 x (by simpa [List.mem_eraseDups] using hx)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨hs, hb⟩ := this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hs
    rw [hb'] at hb ⊢
    exact byteC_ok he hd hPA hb
  -- the port memory at the region's entry and the region's accesses
  let P0 : Mem := if L.fin.flushed then A.pmem e W else s.mem
  have hP0 : ∀ x, (∀ p ∈ cfg.carry, ¬ (x - p.1).toNat < p.2.bytes) → s.mem x = P0 x := by
    intro x hx
    simp only [P0]
    split
    · rename_i hfl
      have hcar' : ∀ r ∈ A.log, ∃ p ∈ cfg.carry, carries r p = true := by
        rw [hfl] at hcar
        simpa [List.any_eq_true] using hcar
      rw [hd.mem]
      refine storeMem_far _ _ _ _ fun r hr => ?_
      obtain ⟨p, hp, hw⟩ := hcar' r hr
      have := hx p hp
      have hb := bytes_le8 r.w; have hb' := bytes_le8 p.2
      simp only [carries, decide_eq_true_eq] at hw
      simp only [Rec.covers, decide_eq_false_iff_not]
      intro hc
      apply this
      simp only [BitVec.toNat_sub] at hw hc ⊢
      have := x.isLt; have := r.a.isLt; have := p.1.isLt
      omega
    · rfl
  let out := (List.range L.prog.outputs.length).map (W k)
  let inp := ls.map (AVal.eval W) ++ (List.range cfg.nport).map (fun j => W k (L.prog.outputs.length + j))
  have hav : ∀ x ∈ L.fin.acc.toList, (accA L.flat k x).eval W = L.accVal s inp out x := by
    intro x hx
    obtain ⟨hk, hw⟩ := hacc' x hx
    obtain ⟨r1, r2⟩ := lift_acc_rd hL x hx
    have hrd : inp.getD x.rd 0 = W k (L.prog.outputs.length + (x.rd - cfg.srcs.length)) := by
      simp only [inp]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]; omega)]
      simp [hlen, List.getElem?_range (show x.rd - cfg.srcs.length < cfg.nport by omega)]
    simp only [accA, AAcc.eval, Lifted.accVal, Lifted.flat, hLc]
    simp only [PW.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [AVal.eval, Lifted.outVal]
      exact (getD_range_map (List.idxOf_lt_length_of_mem hk)).symm
    · simp only [AVal.eval]; exact hrd.symm
    · cases hx2 : x.wr with
      | none => simp only [AVal.eval]; exact hrd.symm
      | some w =>
        have hw' := hw w (by simp [hx2])
        simp only [AVal.eval, Lifted.outVal]
        exact (getD_range_map (List.idxOf_lt_length_of_mem hw')).symm
  have hregion : PortRun (cellFree cfg) P0 (L.fin.acc.toList.map (L.accVal s inp out)) := by
    cases hfl : L.fin.flushed
    case false => rw [lift_acc_flushed hL hfl]; trivial
    simp only [P0, hfl, ite_true]
    have := hport
    simp only [AState.PortOk, List.map_append] at this
    have h2 := (PortRun.append.1 this).2
    rw [List.map_map] at h2
    rw [show L.fin.acc.toList.map (L.accVal s inp out) =
        L.flat.fin.acc.toList.map (AAcc.eval W ∘ accA L.flat k) by
      simp only [Lifted.flat]
      exact (List.map_congr_left fun x hx => hav x hx).symm]
    rw [AState.pmem, initMem_fun he]
    exact PortRun.mono (fun _ hk => cellFree_of_portKey hro hk) h2
  have hcond : ∀ q < L.fin.conds.size, out.getD q 0 = 1 :=
    fun q hq => (getD_range_map (Nat.lt_of_lt_of_le hq (conds_le hL))).trans <|
    hpin (q, 1) (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)
  obtain ⟨_, a1, a2, a3, a4, a5, a6⟩ := lift_out hL s hd.running (by rw [hd.pc, hpc]) inp adv out
    (prd := (List.range cfg.nport).map (fun j => W k (L.prog.outputs.length + j))) (hinp := by simp only [inp, hinp'])
    (hprd := by simp) (hknown := hknown) (hcode := hcode') (hrom := hrom') (hrel := hrel) (hcond := hcond)
    (P0 := P0) (hP0 := hP0) (hport := hregion)
  refine ⟨a1, a2, fun r => ?_, ?_, by rw [a5, hd.input], ?_⟩
  · -- registers
    rw [a3]
    by_cases h0 : r = 0
    · subst h0
      simp [St.rd, Lifted.outVal, AState.reg, AVal.eval, Sym.val]
    · have hr := r.isLt
      have hs := hregs r (List.mem_finRange r)
      rw [flat_rd] at hs
      simp only [AState.reg, h0, ite_false, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hr, Option.map_some, Option.getD_some, hr, dite_true, Fin.eta]
      rw [flat_rd]
      exact symA_ok hd (getD_isSome hs)
  · -- memory
    rw [a4]
    have hmap : ∀ M, storeMem M (L.outVal s out) L.fin.log =
        storeMem M (AVal.eval W) (L.fin.log.map fun r => { r with y := (symA L.flat k A r.y).getD (AVal.const 0) }) :=
      fun M => (storeMem_map M (AVal.eval W) (L.outVal s out) _ L.fin.log
        (fun r hr => ⟨rfl, rfl, (symA_ok hd (getD_isSome (hlog r hr))).symm⟩)).symm
    rw [hmap]
    cases hfl : L.fin.flushed
    · -- no access: the stores go on over the carried ones
      have he0 := lift_acc_flushed hL hfl
      simp only [AState.pmem, Lifted.flat, hfl, he0, Bool.false_eq_true, ite_false, Array.toList_empty,
        List.map_nil, List.append_nil]
      rw [storeMem_dropAll, storeMem_append, ← AState.pmem, ← hd.mem]
      intro r _ hkr
      simp only [Bool.not_eq_false', List.any_eq_true] at hkr
      obtain ⟨r', hr', hw⟩ := hkr
      exact ⟨_, List.mem_map_of_mem hr', hw⟩
    · -- the stores went into the port: memory is the port's after every access, under the new stores
      simp only [AState.pmem, Lifted.flat, hfl, ite_true, List.nil_append, P0, List.map_append, portMem_append]
      congr 2
      rw [List.map_map]
      exact List.map_congr_left fun x hx => (hav x hx).symm
  · -- output
    rw [a6, hd.output]
    show _ = (A.out ++ L.fin.out.toList.map fun y => (symA L.flat k A y).getD (.const 0)).map _
    rw [List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    have hs : (symA L.flat k A y).isSome = true := by
      rw [← Array.all_toList] at hout
      exact List.all_eq_true.1 hout y hy
    simp only [Function.comp]
    rw [← symA_ok hd (getD_isSome hs)]; rfl

end

/-! ## The segment tier -/

/-- What an instance's `ArxCo` proof establishes of its program with `np` port reads: its words are
in the program's relation for some advice words, with its linked inputs, then its port reads (its
words after its outputs), and its outputs. -/
def progRel : Dsig.Compiler.SlabPlan.Rel (Prog 64 × Nat) :=
  fun t ins outs => ∃ adv, Rel t.1 (ins ++ (List.range t.2).map fun j => outs (t.1.outputs.length + j)) adv
    ((List.range t.1.outputs.length).map outs)

theorem PortOk.of_prefix {e : Elf} {W : Outs} {A A' : AState} (h : ∃ t, A'.acc = A.acc ++ t)
    (hp : A'.PortOk e W) : A.PortOk e W := by
  obtain ⟨t, ht⟩ := h
  simp only [AState.PortOk, ht, List.map_append] at hp
  exact (PortRun.append.1 hp).1

theorem next_acc {L : Lifted} {k : Nat} {A A' : AState} (h : A.next L k = some A') :
    (∃ t, A'.acc = A.acc ++ t) ∧ A'.inp = A.inp := by
  unfold AState.next at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨⟨_, rfl⟩, rfl⟩
  · cases h

theorem expandReps_acc {e : Elf} {g : Seg} {cfg : Cfg} {L : Lifted} :
    ∀ (r k : Nat) (A A' : AState) (xs : List (Inst (Prog 64 × Nat))),
      expandReps e g cfg L r k A = some (A', xs) → (∃ t, A'.acc = A.acc ++ t) ∧ A'.inp = A.inp
  | 0, _, A, A', xs, h => by
    simp only [expandReps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨[], by simp⟩, rfl⟩
  | r + 1, k, A, A', xs, h => by
    simp only [expandReps] at h
    split at h
    · split at h
      · rename_i ls A1 _ hnx
        obtain ⟨⟨A2, ys⟩, hy, he2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he2
        obtain ⟨rfl, rfl⟩ := he2
        obtain ⟨⟨t1, h1⟩, i1⟩ := next_acc hnx
        obtain ⟨⟨t2, h2⟩, i2⟩ := expandReps_acc r (k + 1) A1 A2 ys hy
        exact ⟨⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩, i2.trans i1⟩
      · cases h
    · cases h

theorem expandReps_sound {e : Elf} (he : e.imageOk = true) {I : List (BitVec 8)} {W : Outs}
    {g : Seg} {cfg : Cfg} (hcode : cfg.code = e.codeWord) (hsrcs : cfg.srcs = g.srcs) (hnp : cfg.nport = g.nport)
    (hro : cfg.ro = fun x => (e.romByte x).isSome) {L0 : Lifted}
    (hL : lift cfg g.pc g.n g.dirs = some L0) :
    ∀ (r k : Nat) (A A' : AState) (xs : List (Inst (Prog 64 × Nat))),
      expandReps e g cfg L0.flat r k A = some (A', xs) →
      (∀ j (h : j < xs.length), (xs[j]).Ok progRel W (k + j)) →
      ∀ s, (A.PortOk e W → Desc e I W A s) → A'.PortOk e W → Desc e I W A' (run (r * g.n) s).2
  | 0, k, A, A', xs, h, _, s, hd, hp => by
    simp only [expandReps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [run, runFrom] using hd hp
  | r + 1, k, A, A', xs, h, hok, s, hd, hp => by
    have hacc := expandReps_acc (r + 1) k A A' xs h
    simp only [expandReps] at h
    split at h
    · rename_i hc
      split at h
      · rename_i ls A1 hls hnx
        obtain ⟨⟨A2, ys⟩, hy, he2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he2
        obtain ⟨rfl, rfl⟩ := he2
        obtain ⟨⟨adv, hrel⟩, hpin⟩ := hok 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at hrel hpin
        have hd' : A1.PortOk e W → Desc e I W A1 (run g.n s).2 := fun hp1 =>
          inst_sound he (hd (PortOk.of_prefix (next_acc hnx).1 hp1)) hcode hro hL hc hnx
            (by rw [hsrcs]; exact hls) (by rw [hnp]; exact hrel) hpin hp1
        have := expandReps_sound he hcode hsrcs hnp hro hL r (k + 1) A1 A2 ys hy (fun j hj => by
          have := hok (j + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this) _ hd' hp
        rwa [show (r + 1) * g.n = g.n + r * g.n by rw [Nat.succ_mul, Nat.add_comm], run_add]
      · cases h
    · cases h

/-- The run from `s` passes through `s'`. -/
def Leads (s s' : State) : Prop := ∃ n, (run n s).2 = s'

theorem Leads.refl (s : State) : Leads s s := ⟨0, rfl⟩

theorem Leads.trans {s₁ s₂ s₃ : State} : Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by rw [run_add, ha, hb]⟩

/-! ## A read of the private input -/

/-- The instruction `A` says is at its pc is the one the machine fetches. -/
theorem fetches_ok {e : Elf} (he : e.imageOk = true) {I : List (BitVec 8)} {W : Outs} {A : AState} {s : State}
    (hd : Desc e I W A s) (hp : A.PortOk e W) {i : Instr} (h : A.fetches e i = true) : FetchedLen s i 4 := by
  simp only [AState.fetches, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hal, hdec⟩, hlog⟩, hro⟩ := h
  have hdec := beq_iff_eq.1 hdec
  have hlog : ∀ r ∈ A.log, r.overlaps A.pc 4 = false := fun r hr => by
    simpa using List.all_eq_true.1 hlog r hr
  have hpm : (A.pmem e W).read32 A.pc = e.initMem.read32 A.pc := by
    rcases Bool.or_eq_true_iff.1 hro with h0 | h0
    · simp only [AState.pmem, List.isEmpty_iff.1 h0]; rfl
    · apply read32_congr
      intro i hi
      simp only [AState.pmem]
      have hx : (e.romByte (A.pc + BitVec.ofNat 64 i)).isSome = true := by
        simp only [List.all_eq_true, List.mem_range] at h0
        exact h0 i hi
      rw [initMem_fun he]
      exact portMem_far (fun k hk => portKey_far hk hx) hp
  refine ⟨hd.running, by rw [hd.pc]; exact hal, ?_⟩
  show decodeAt s = _
  rw [decodeAt_eq, fetch, hd.mem, hd.pc, read32_storeMem _ _ _ _ hlog, hpm, initMem_fun he]
  exact hdec

theorem step_read {s : State} {len : Word} (h : FetchedLen s .ecall len) (h7 : s.reg ABI.regA7 = ABI.callRead)
    (h0 : s.reg ABI.regA0 = 0) :
    step s = (({ s with
      mem := s.mem.writeBytes (s.reg ABI.regA1) (s.input.take (s.reg ABI.regA2).toNat)
      input := s.input.drop (s.reg ABI.regA2).toNat } : State).setReg ABI.regA0
        (BitVec.ofNat 64 (s.input.take (s.reg ABI.regA2).toNat).length)).nextPc := by
  rw [step_of_fetchedLen h]
  have h1 : ¬ ABI.callRead = ABI.callExit := by decide
  have h2 : ¬ ABI.callRead = ABI.callWrite := by decide
  simp only [execLen, semAt, Sem.run, ecallExec, h7, h0, h1, h2, ite_true, ite_false]

theorem writeBytes_append : ∀ (a b : List (BitVec 8)) (m : Mem) (x : Word),
    m.writeBytes x (a ++ b) = (m.writeBytes x a).writeBytes (x + BitVec.ofNat 64 a.length) b
  | [], b, m, x => by simp [Mem.writeBytes]
  | y :: a, b, m, x => by
    simp only [List.cons_append, Mem.writeBytes, List.length_cons]
    rw [writeBytes_append a b]
    congr 1
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (1 : Word).toNat = 1 := rfl
    rw [this]; omega

theorem writeBytes_word (m : Mem) (a v : Word) : m.writeBytes a ((List.range 8).map (byteOf v)) = m.write64 a v := by
  funext x
  rw [writeBytes_apply _ _ _ _ (by simp), Mem.write64_apply]
  simp only [List.length_map, List.length_range]
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    rfl
  · rfl

/-- The records of a read are the bytes the call writes. -/
theorem readRecs_mem (W : Outs) : ∀ (vs : List AVal) (m : Mem) (a : Word),
    storeMem m (AVal.eval W) (readRecs a vs) = m.writeBytes a (wordsBytes (vs.map (AVal.eval W)))
  | [], _, _ => rfl
  | v :: vs, m, a => by
    have h : wordsBytes ((v :: vs).map (AVal.eval W)) =
        (List.range 8).map (byteOf (v.eval W)) ++ wordsBytes (vs.map (AVal.eval W)) := by
      simp [wordsBytes]
    rw [h, writeBytes_append, writeBytes_word]
    show storeMem (SWidth.store .sd m a (v.eval W)) (AVal.eval W) (readRecs (a + 8) vs) = _
    rw [readRecs_mem W vs]
    simp only [List.length_map, List.length_range]
    rfl

/-- **A read touches its buffer alone**: a byte that is not one of the buffer's `8 * vs.length` keeps its
value, whatever the input holds. -/
theorem readRecs_far (W : Outs) (vs : List AVal) (m : Mem) (a x : Word) (hl : 8 * vs.length ≤ 2 ^ 64)
    (hx : ¬ (x - a).toNat < 8 * vs.length) : storeMem m (AVal.eval W) (readRecs a vs) x = m x := by
  have h : (wordsBytes (vs.map (AVal.eval W))).length = 8 * vs.length := by rw [wordsBytes_length, List.length_map]
  rw [readRecs_mem, writeBytes_apply _ _ _ _ (by rw [h]; exact hl), h, ite_eq_right hx]

/-- **A read of the private input.** If the machine state is what `A` says and the words the read's
instance takes are, after those already read, the start of the input, then one step leaves the
machine in the state `readNext` says. -/
theorem read_sound {e : Elf} (he : e.imageOk = true) {I : List (BitVec 8)} {W : Outs} {A A' : AState} {k m : Nat}
    {xs : List (Inst (Prog 64 × Nat))} (h : readNext e A k m = some (A', xs)) {s : State}
    (hd : A.Seen e I W → Desc e I W A s) (hs : A'.Seen e I W) : Desc e I W A' (run 1 s).2 := by
  unfold readNext at h
  split at h
  case isFalse => cases h
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hf, h7⟩, h0⟩, h2⟩, hm⟩ := hc
  split at h
  case h_2 => cases h
  rename_i a ha
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have hread : A.read W ++ wordsBytes ((readWords k m).map (AVal.eval W)) <+: I := by
    have := hs.read
    simpa only [AState.read, List.map_append, wordsBytes_append] using this
  have hs0 : A.Seen e I W := ⟨hs.port, (List.prefix_append _ _).trans hread⟩
  have d := hd hs0
  have hfe := fetches_ok he d hs0.port hf
  have hst := step_read hfe (by rw [d.regs, h7]; rfl) (by rw [d.regs, h0]; rfl)
  have h1 : (run 1 s).2 = step s := by simp [run, runFrom, d.running]
  have ha1 : s.reg ABI.regA1 = a := by rw [d.regs, ha]; rfl
  have ha2 : (s.reg ABI.regA2).toNat = 8 * m := by
    rw [d.regs, h2]; exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt hm)
  have hwl : (wordsBytes ((readWords k m).map (AVal.eval W))).length = 8 * m := by
    rw [wordsBytes_length]; simp [readWords]
  have hrl : (A.read W).length = 8 * A.inp.length := by rw [AState.read, wordsBytes_length, List.length_map]
  have hin : s.input.take (8 * m) = wordsBytes ((readWords k m).map (AVal.eval W)) := by
    obtain ⟨t, ht⟩ := hread
    rw [d.input, ← ht, List.append_assoc, ← hrl, List.drop_left, ← hwl, List.take_left]
  rw [h1, hst, ha1, ha2, hin, hwl]
  have hr : ABI.regA0 ≠ (0 : Reg) := by decide
  refine ⟨d.running, ?_, fun r => ?_, ?_, ?_, d.output⟩
  · show (State.setReg { s with mem := _, input := _ } ABI.regA0 _).pc + 4 = A.pc + 4
    simp only [State.setReg, hr, ite_false]; rw [d.pc]
  · show (State.setReg { s with mem := _, input := _ } ABI.regA0 _).reg r = _
    have hlt := r.isLt
    by_cases hr0 : r = 0
    · subst hr0; simp [State.reg, AState.reg]; rfl
    · by_cases h10 : r = ABI.regA0
      · subst h10
        simp only [State.setReg, State.reg, AState.reg, hr, ite_false, ite_true]
        rfl
      · have h10' : r.val ≠ 10 := fun h => h10 (Fin.ext h)
        rw [setReg_reg_other _ _ h10]
        simp only [AState.reg, hr0, ite_false, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hlt, Option.map_some, Option.getD_some, h10']
        have := d.regs r
        simp only [AState.reg, hr0, ite_false, List.getD_eq_getElem?_getD] at this
        exact this
  · rw [show ∀ t : State, t.nextPc.mem = t.mem from fun _ => rfl, setReg_mem, storeMem_append, readRecs_mem]
    show s.mem.writeBytes a _ = _
    rw [d.mem]; rfl
  · rw [show ∀ t : State, t.nextPc.input = t.input from fun _ => rfl, setReg_input]
    show s.input.drop (8 * m) = _
    rw [d.input, List.drop_drop]
    congr 1
    simp only [List.length_append, readWords, List.length_map, List.length_range]; omega

/-! ## The tier of a plan's regions -/

/-- The RISC-V machine's interface to the plan protocol on the private input `I`: the receiver's
abstract states, and `Desc` under what the state has seen so far (`AState.Seen`): the accesses' run,
which the port's contract gives at the end (`portRun_of_valid`), and the words read, which are the
input's. -/
def iface (e : Elf) (I : List (BitVec 8)) : Iface State :=
  ⟨AState, fun A W s => A.Seen e I W → Desc e I W A s⟩

/-- **The tier of a plan's regions.** A segment expands by `segNext` (its region lifted once at the
abstract state where it starts, then its `reps` instances), and each instance's template is the
lifted program with its port reads, proved by its `ArxCo` instance (`progRel`); a `read` expands by
`readNext`. `sound` is `expandReps_sound`, which rests on `inst_sound` and `lift_out`, and
`read_sound`. -/
def liftTier {e : Elf} (he : e.imageOk = true) (I : List (BitVec 8)) :
    Tier Leads (iface e I) (Prog 64 × Nat) progRel where
  Region := Piece
  next := Piece.next e
  sound := by
    intro A k p A' xs hn W s hok hd
    cases p with
    | seg g =>
      simp only [Piece.next, segNext] at hn
      split at hn
      · rename_i L hL
        refine ⟨(run (g.reps * g.n) s).2, ⟨_, rfl⟩, fun (hs : AState.Seen e I W A') => ?_⟩
        obtain ⟨-, hi⟩ := expandReps_acc _ _ _ _ _ hn
        exact expandReps_sound he rfl rfl rfl rfl hL g.reps k A A' xs hn hok s
          (fun hp => hd ⟨hp, by simpa only [AState.read, hi] using hs.read⟩) hs.port
      · cases hn
    | read m => exact ⟨_, ⟨1, rfl⟩, read_sound he hn hd⟩

theorem init_desc (e : Elf) (I : List (BitVec 8)) (W : Outs) :
    Desc e I W (AState.init e) (e.initState I) := by
  refine ⟨rfl, rfl, fun r => ?_, rfl, rfl, rfl⟩
  have hr := r.isLt
  by_cases h0 : r = 0
  · subst h0; simp [AState.reg, State.reg]; rfl
  · simp only [AState.reg, State.reg, h0, ite_false, AState.init, Elf.initState, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    by_cases h2 : r.val = 2
    · have : r = 2 := Fin.ext h2
      subst this; rfl
    · have : r ≠ 2 := fun h => h2 (by rw [h]; rfl)
      simp [h2, this, AVal.eval]

/-- At the exit call with code `0`, one step halts with code `0` and the output `A` names. -/
theorem exits_halts {e : Elf} (he : e.imageOk = true) {I : List (BitVec 8)} {W : Outs} {A : AState}
    {s : State} (hd : Desc e I W A s) (hp : A.PortOk e W) (hex : A.exits e = true) :
    (run 1 s).2.status = .halted 0 ∧ (run 1 s).2.output = A.out.map fun v => (v.eval W).setWidth 8 := by
  simp only [AState.exits, Bool.and_eq_true, beq_iff_eq] at hex
  obtain ⟨⟨hf, h7⟩, h0⟩ := hex
  have hs := step_exit (fetches_ok he hd hp hf) (by rw [hd.regs, h7]; rfl)
  have h1 : (run 1 s).2 = step s := by simp [run, runFrom, hd.running]
  refine ⟨?_, ?_⟩
  · rw [h1, hs]
    show State.status _ = _
    simp only [hd.regs, h0]; rfl
  · rw [h1, hs]
    exact hd.output

/-- The run from the ELF's initial state, on some private input of `n` bytes, halts with exit code
`0` having written exactly `out`. -/
def _root_.RvLift.Elf.Writes (e : Elf) (n : Nat) (out : List (BitVec 8)) : Prop :=
  ∃ input : List (BitVec 8), input.length = n ∧
    ∃ N, (run N (e.initState input)).2.status = .halted 0 ∧ (run N (e.initState input)).2.output = out

/-- **A plan of any tier over the RISC-V interface is a run.** For every tier `t` over `iface e I`
(at each `I`: the tier's regions and their expansion do not depend on it) and every plan: if the
receiver's `t.expand` from `AState.init e` gives the final abstract state `Af` and its instances,
`Af` is the exit call with code `0` (`AState.exits`), every instance holds of the outputs `W`, and
the plan's port accesses under `W` meet the port's contract (`PortValid`), then on the private input
whose bytes are the words the plan read (`Af.inp` under `W`) the machine run from the ELF's initial
state halts with exit code `0` and has written the bytes `Af.out` names. A corollary of
`Dsig.Compiler.SlabPlan.Tier.plan_run`. Who discharges the hypotheses: `he` is checked by
`Elf.parse`; `hx` and `hex` are the receiver's computations; `hok` is `planKey_sat` of a witness of
the plan's key; `hport` is the memory argument's (`MemRel`, through the key's `rvmem` call:
`RvLift.Arx.rvKey_sat`), and holds of the empty list when the plan makes no access. -/
theorem tier_run {e : Elf} (he : e.imageOk = true) {T : Type}
    {rel : Dsig.Compiler.SlabPlan.Rel T} {W : Outs} {Af : AState}
    (t : Tier Leads (iface e (Af.read W)) T rel) {plan : List t.Region}
    {insts : List (Inst T)} (hx : t.expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e = true) (hok : ∀ k (h : k < insts.length), (insts[k]).Ok rel W k)
    (hport : PortValid e (Af.acc.map (AAcc.eval W))) :
    e.Writes (8 * Af.inp.length) (Af.out.map fun v => (v.eval W).setWidth 8) := by
  obtain ⟨_, ⟨n, rfl⟩, hd⟩ := t.plan_run Leads.refl (fun _ _ _ => Leads.trans) plan _ 0 Af insts hx W _
    (fun j hj => by simpa using hok j hj) (fun _ => init_desc e _ W)
  have hp : Af.PortOk e W := portRun_of_valid hport
  obtain ⟨h1, h2⟩ := exits_halts he (hd ⟨hp, List.prefix_rfl⟩) hp hex
  exact ⟨Af.read W, by rw [AState.read, wordsBytes_length, List.length_map], n + 1,
    by rw [run_add]; exact h1, by rw [run_add]; exact h2⟩

/-- **The whole run.** If the receiver's expansion of `plan` ends at the exit call with code `0`,
every instance's words are in its program's relation (`progRel`: some advice words, its links' values
and its free words as inputs, `W k` as outputs) with its pinned outputs as pinned, and the port's
accesses meet its contract, then on some private input the machine run from the ELF's initial state
halts with exit code `0` and has written the bytes `Af.out` names. `tier_run` at `liftTier`. -/
theorem plan_sound {e : Elf} (he : e.imageOk = true) {W : Outs} {plan : List Piece}
    {Af : AState} {insts : List (Inst (Prog 64 × Nat))}
    (hx : (liftTier he (Af.read W)).expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e = true) (hok : ∀ k (h : k < insts.length), (insts[k]).Ok progRel W k)
    (hport : PortValid e (Af.acc.map (AAcc.eval W))) :
    e.Writes (8 * Af.inp.length) (Af.out.map fun v => (v.eval W).setWidth 8) :=
  tier_run he (liftTier he _) hx hex hok hport

#assert_std_axioms plan_sound tier_run exits_halts liftTier read_sound readRecs_far fetches_ok expandReps_sound inst_sound srcOf_ok byteC_ok
  symA_ok overlaps_of_span codeSpan_mem run_add init_desc conds_le portMem_far PortRun.mono expandReps_acc

end RvLift.Arx

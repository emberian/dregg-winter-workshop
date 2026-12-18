import RvLift.Arx.Plan
import RvLift.Arx.Sound

/-!
# A whole run from its plan

The RISC-V machine is an interface of the plan protocol `Dsig.Compiler.SlabPlan` (`iface`: the
receiver's abstract states `AState` and `Desc`), and lifted segments are a tier over it
(`liftTier`: a region is a `Seg`, its instances are `segNext`'s, each one the lifted program
proved by its `ArxCo` instance, `progRel`). `liftTier`'s `sound` is `expandReps_sound`: if the
instances of one segment hold, the run passes from a state the old abstract state describes to one
the new one describes (`inst_sound`, from `lift_out`).

`tier_run`: for every tier over `iface` and every plan, if the receiver's `Tier.expand` from
`AState.init` ends at the exit call with code `0` and the whole public output written
(`AState.exits`) and every instance holds, then the machine run from the ELF's initial state halts
with exit code `0` and its output is exactly the public output; a corollary of `Tier.plan_run`.
`plan_sound` is `tier_run` at `liftTier`.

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

/-- The machine state `s` is what `A` says, given every instance's output words `W`, and its
output is the first `A.outLen` bytes of `pub`. -/
structure Desc (e : Elf) (pub : List (BitVec 8)) (W : Outs) (A : AState) (s : State) : Prop where
  running : s.status = .running
  pc : s.pc = A.pc
  regs : ∀ r, s.reg r = (A.reg r).eval W
  mem : s.mem = storeMem e.initMem (AVal.eval W) A.log
  input : s.input = []
  output : s.output = pub.take A.outLen

section
variable {e : Elf} {pub : List (BitVec 8)} {W : Outs} {A : AState} {s : State}

theorem initMem_fun (he : e.imageOk = true) : e.initMem = e.imageByte := funext (initMem_eq e he)

theorem byteC_ok (he : e.imageOk = true) (hd : Desc e pub W A s) {x : Word} {b : BitVec 8}
    (h : A.byteC e x = some b) : s.mem x = b := by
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
    simp only [Option.some.injEq] at h; subst h
    exact initMem_eq e he x

theorem srcOf_ok (he : e.imageOk = true) (hd : Desc e pub W A s) {src : Src} {v : AVal}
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
      rw [byteC_ok he hd hb, hb]; rfl
    · split at h
      · rename_i r hf
        split at h
        · rename_i hr
          simp only [Option.some.injEq] at h; subst h
          have := load_storeMem_some .ld e.initMem (AVal.eval W) A.log a r hf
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
variable {e : Elf} {pub : List (BitVec 8)} {W : Outs} {A : AState} {s : State}

theorem getD_range_map {f : Nat → Word} {m q : Nat} (h : q < m) : ((List.range m).map f).getD q 0 = f q := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A lifted region's condition registers are among its program's outputs (the first ones). -/
theorem conds_le {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) : L.fin.conds.size ≤ L.prog.outputs.length := by
  rw [(lift_prog hL).1]
  simp only [outputsOf, List.length_append, Array.length_toList]
  omega

theorem symA_ok (hd : Desc e pub W A s) {L : Lifted} {k : Nat} {y : Sym} {v : AVal}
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

/-- **One instance.** If the machine state is what `A` says, the instance's program is the lift of
its region with a configuration whose code is the ELF's, the receiver's checks pass, its input
words are its links' values, its words are in the program's relation with its outputs `W[k]`, and
its pinned output words hold, then after the region's length the machine state is what `A.next`
says. -/
theorem inst_sound (he : e.imageOk = true) (hd : Desc e pub W A s) {cfg : Cfg} (hcode : cfg.code = e.codeWord)
    {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted} (hL : lift cfg pc n dirs = some L)
    (hc : A.check e cfg L.flat pc = true) {k : Nat} {A' : AState} (hnx : A.next L.flat k = some A')
    {P : List (Nat × Word)} (hp : A.pins L.flat pub = some P) {ls : List AVal} (hls : A.links e cfg.srcs = some ls)
    {adv : List Word} (hrel : Rel L.prog (ls.map (AVal.eval W)) adv ((List.range L.prog.outputs.length).map (W k)))
    (hpin : ∀ q ∈ P, W k q.1 = q.2) :
    Desc e pub W A' (run n s).2 := by
  have hm := initMem_fun he
  rcases hcs : codeSpan L.fin.pcs with ⟨lo, len⟩
  have hc' := hc
  simp only [AState.check, Lifted.flat] at hc'
  rw [hcs] at hc'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc'
  obtain ⟨⟨⟨hpc, hkn⟩, hspan⟩, hrom⟩ := hc'
  -- the inputs
  have hinp' : ls.map (AVal.eval W) = cfg.srcs.map (srcVal s) := by
    unfold AState.links at hls
    split at hls
    · rename_i hall
      simp only [Option.some.injEq] at hls; subst hls
      rw [List.map_map]; apply List.map_congr_left; intro x hx
      simp only [Function.comp]
      rw [srcOf_ok he hd (getD_isSome (List.all_eq_true.1 hall x hx))]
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
      exact overlaps_of_span r lo p len hb.1 hb.2 this), hm, hcode]
    rfl
  have hrom' : ∀ x ∈ L.fin.roms.toList, s.mem x = (cfg.rom x).getD 0 := by
    intro x hx
    have hrom2 := hrom
    rw [← Array.all_toList] at hrom2
    have := List.all_eq_true.1 hrom2 x (by simpa [List.mem_eraseDups] using hx)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨hs, hb⟩ := this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 hs
    rw [hb'] at hb ⊢
    exact byteC_ok he hd hb
  -- the pinned words
  unfold AState.pins at hp
  dsimp only at hp
  split at hp
  · rename_i hpo
    simp only [Option.some.injEq] at hp; subst hp
    have hcond : ∀ q < L.fin.conds.size, ((List.range L.prog.outputs.length).map (W k)).getD q 0 = 1 :=
      fun q hq => (getD_range_map (Nat.lt_of_lt_of_le hq (conds_le hL))).trans <|
      hpin (q, 1) (List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩))
    obtain ⟨_, a1, a2, a3, a4, a5, a6⟩ := lift_out hL s hd.running (by rw [hd.pc, hpc]) _ adv _ hinp'
      hknown hcode' hrom' hrel hcond
    unfold AState.next at hnx
    split at hnx
    · rename_i hok
      simp only [Option.some.injEq] at hnx; subst hnx
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      obtain ⟨hregs, hlog⟩ := hok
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
        rw [a4, hd.mem]
        show _ = storeMem e.initMem (AVal.eval W) (A.log.filter (fun r => !L.fin.log.any fun x => r.within x) ++
          L.fin.log.map fun r => { a := r.a, w := r.w, y := (symA L k A r.y).getD (AVal.const 0) })
        rw [storeMem_dropAll, storeMem_append, storeMem_map]
        · intro r hr
          refine ⟨rfl, rfl, ?_⟩
          exact (symA_ok hd (getD_isSome (hlog r hr))).symm
        · intro r _ hkr
          simp only [Bool.not_eq_false', List.any_eq_true] at hkr
          obtain ⟨r', hr', hw⟩ := hkr
          exact ⟨_, List.mem_map_of_mem hr', hw⟩
      · -- output
        rw [a6, hd.output]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpo
        obtain ⟨hlen, hall⟩ := hpo
        have hlen' : A.outLen + L.fin.out.size ≤ pub.length := hlen
        show _ = List.take (A.outLen + L.fin.out.size) pub
        rw [List.take_add]
        congr 1
        apply List.ext_getElem
        · simp only [List.length_map, Array.length_toList, List.length_take, List.length_drop]; omega
        · intro j h1 h2
          simp only [List.length_map, Array.length_toList] at h1
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
          have hmem : (L.fin.out.toList[j]'(by simpa using h1), j) ∈ L.fin.out.toList.zipIdx :=
            List.mem_zipIdx_iff_getElem?.2 (by simp)
          have hj := hall _ hmem
          have hjl : A.outLen + j < pub.length := by omega
          have hpub : pub.getD (A.outLen + j) 0 = pub[A.outLen + j]'hjl := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; rfl
          generalize hy : L.fin.out.toList[j]'(by simpa using h1) = y at hj hmem
          cases y with
          | const c =>
            simp only [beq_iff_eq] at hj
            show c.setWidth 8 = _
            rw [hj, hpub]
          | reg i nz =>
            have hq := hpin (L.prog.outputs.idxOf i, (pub.getD (A.outLen + j) 0).setWidth 64)
              (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hmem, rfl⟩))
            have hi : i ∈ L.prog.outputs := of_decide_eq_true hj
            show (((List.range L.prog.outputs.length).map (W k)).getD (L.prog.outputs.idxOf i) 0).setWidth 8 = _
            rw [getD_range_map (List.idxOf_lt_length_of_mem hi), hq, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, hpub]
          | init r => simp at hj
          | off => simp at hj
    · cases hnx
  · cases hp

end

/-! ## The segment tier -/

/-- What an instance's `ArxCo` proof establishes of its program: its words are in the program's
relation for some advice words, with its linked inputs and its outputs. -/
def progRel : Dsig.Compiler.SlabPlan.Rel (Prog 64) :=
  fun p ins outs => ∃ adv, Rel p ins adv ((List.range p.outputs.length).map outs)

theorem expandReps_sound {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {W : Outs}
    {g : Seg} {cfg : Cfg} (hcode : cfg.code = e.codeWord) (hsrcs : cfg.srcs = g.srcs) {L0 : Lifted}
    (hL : lift cfg g.pc g.n g.dirs = some L0) :
    ∀ (r k : Nat) (A A' : AState) (xs : List (Inst (Prog 64))),
      expandReps e pub g cfg L0.flat r k A = some (A', xs) →
      (∀ j (h : j < xs.length), (xs[j]).Ok progRel W (k + j)) →
      ∀ s, Desc e pub W A s → Desc e pub W A' (run (r * g.n) s).2
  | 0, k, A, A', xs, h, _, s, hd => by
    simp only [expandReps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [run, runFrom] using hd
  | r + 1, k, A, A', xs, h, hok, s, hd => by
    simp only [expandReps] at h
    split at h
    · rename_i hc
      split at h
      · rename_i ls ps A1 hls hps hnx
        obtain ⟨⟨A2, ys⟩, hy, he2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he2
        obtain ⟨rfl, rfl⟩ := he2
        obtain ⟨⟨adv, hrel⟩, hpin⟩ := hok 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at hrel hpin
        have hd' := inst_sound he hd hcode hL hc hnx hps (by rw [hsrcs]; exact hls) hrel hpin
        have := expandReps_sound he hcode hsrcs hL r (k + 1) A1 A2 ys hy (fun j hj => by
          have := hok (j + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this) _ hd'
        rwa [show (r + 1) * g.n = g.n + r * g.n by rw [Nat.succ_mul, Nat.add_comm], run_add]
      · cases h
    · cases h

/-- The run from `s` passes through `s'`. -/
def Leads (s s' : State) : Prop := ∃ n, (run n s).2 = s'

theorem Leads.refl (s : State) : Leads s s := ⟨0, rfl⟩

theorem Leads.trans {s₁ s₂ s₃ : State} : Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by rw [run_add, ha, hb]⟩

/-- The RISC-V machine's interface to the plan protocol: the receiver's abstract states, and
`Desc`. -/
def iface (e : Elf) (pub : List (BitVec 8)) : Iface State := ⟨AState, fun A W s => Desc e pub W A s⟩

/-- **The segment tier.** A region is a segment (`Seg`); it expands by `segNext` (its region lifted
once at the abstract state where it starts, then its `reps` instances), and each instance's
template is the lifted program, proved by its `ArxCo` instance (`progRel`). `sound` is
`expandReps_sound`, which rests on `inst_sound` and `lift_out`. -/
def liftTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) :
    Tier Leads (iface e pub) (Prog 64) progRel where
  Region := Seg
  next := segNext e pub
  sound := by
    intro A k g A' xs hn W s hok hd
    simp only [segNext] at hn
    split at hn
    · rename_i L hL
      exact ⟨_, ⟨_, rfl⟩, expandReps_sound he rfl rfl hL g.reps k A A' xs hn hok s hd⟩
    · cases hn

theorem init_desc (e : Elf) (pub : List (BitVec 8)) (W : Outs) :
    Desc e pub W (AState.init e) (e.initState []) := by
  refine ⟨rfl, rfl, fun r => ?_, rfl, rfl, by simp [AState.init, Elf.initState]⟩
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


/-- At the exit call with code `0` and all of `pub` written, one step halts with code `0` and the
output `pub`. -/
theorem exits_halts {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {W : Outs} {A : AState}
    {s : State} (hd : Desc e pub W A s) (hex : A.exits e pub = true) :
    (run 1 s).2.status = .halted 0 ∧ (run 1 s).2.output = pub := by
  simp only [AState.exits, Bool.and_eq_true] at hex
  obtain ⟨⟨⟨⟨⟨hal, hdec⟩, h7⟩, h0⟩, hlen⟩, hlog⟩ := hex
  have hdec := beq_iff_eq.1 hdec
  have h7 := beq_iff_eq.1 h7
  have h0 := beq_iff_eq.1 h0
  have hlen := beq_iff_eq.1 hlen
  have hlog : ∀ r ∈ A.log, r.overlaps A.pc 4 = false := fun r hr => by
    simpa using List.all_eq_true.1 hlog r hr
  have hf : Fetched s .ecall := by
    refine ⟨hd.running, by rw [hd.pc]; exact hal, ?_⟩
    show decode (s.mem.read32 s.pc) = _
    rw [hd.mem, hd.pc, read32_storeMem _ _ _ _ hlog, initMem_fun he]
    exact hdec
  have hs := step_exit hf (by rw [hd.regs, h7]; rfl)
  have h1 : (run 1 s).2 = step s := by simp [run, runFrom, hd.running]
  refine ⟨?_, ?_⟩
  · rw [h1, hs]
    show State.status _ = _
    simp only [hd.regs, h0]; rfl
  · rw [h1, hs]
    show s.output = _
    rw [hd.output, hlen, List.take_length]

/-- **A plan of any tier over the RISC-V interface is a run.** For every tier `t` over `iface e pub`
(the segment tier, the one-instruction tier, their sum) and every plan: if the receiver's
`t.expand` from `AState.init e` gives the final abstract state `Af` and its instances, `Af` is the
exit call with code `0` and all of `pub` written (`AState.exits`), and every instance holds of the
outputs `W`, then the machine run from the ELF's initial state halts with exit code `0` and has
written exactly `pub`. A corollary of `Dsig.Compiler.SlabPlan.Tier.plan_run`. Who discharges the
hypotheses: `he` is checked by `Elf.parse`; `hx` and `hex` are the receiver's computations; `hok`
is `planKey_sat` of a witness of the plan's key. -/
theorem tier_run {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {T : Type}
    {rel : Dsig.Compiler.SlabPlan.Rel T} (t : Tier Leads (iface e pub) T rel) {plan : List t.Region}
    {Af : AState} {insts : List (Inst T)} (hx : t.expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) (W : Outs) (hok : ∀ k (h : k < insts.length), (insts[k]).Ok rel W k) :
    ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub := by
  obtain ⟨_, ⟨n, rfl⟩, hd⟩ := t.plan_run Leads.refl (fun _ _ _ => Leads.trans) plan _ 0 Af insts hx W _
    (fun j hj => by simpa using hok j hj) (init_desc e pub W)
  obtain ⟨h1, h2⟩ := exits_halts he hd hex
  exact ⟨n + 1, by rw [run_add]; exact h1, by rw [run_add]; exact h2⟩

/-- **The whole run.** If the receiver's expansion of `plan` by the segment tier succeeds and ends
at the exit call with code `0` and all of `pub` written, and every instance's words are in its
program's relation (`progRel`: some advice words, its links' values as inputs, `W k` as outputs) with
its pinned outputs as pinned, then the machine run from the ELF's initial state halts with exit code
`0` and has written exactly `pub`. `tier_run` at `liftTier`. -/
theorem plan_sound {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {plan : List Seg}
    {Af : AState} {insts : List (Inst (Prog 64))}
    (hx : (liftTier he pub).expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) (W : Outs)
    (hok : ∀ k (h : k < insts.length), (insts[k]).Ok progRel W k) :
    ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub :=
  tier_run he (liftTier he pub) hx hex W hok

#assert_std_axioms plan_sound tier_run exits_halts liftTier expandReps_sound inst_sound srcOf_ok byteC_ok
  symA_ok overlaps_of_span codeSpan_mem run_add init_desc conds_le

end RvLift.Arx

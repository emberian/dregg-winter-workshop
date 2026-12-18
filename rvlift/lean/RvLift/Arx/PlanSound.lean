import RvLift.Arx.Plan
import RvLift.Arx.Sound

/-!
# A whole run from its plan

`plan_sound`: if the receiver's `expand` of a plan over an ELF succeeds and ends at the exit call
with code `0` and the whole public output written (`AState.exits`), and every instance's words are
in its program's relation with its input words given by its links and its pinned output words as
pinned, then the machine run from the ELF's initial state halts with exit code `0` and its output is
exactly the public output.

Who discharges the hypotheses: `imageOk` is checked by `Elf.parse`; `expand` and `exits` are
computed by the receiver; for each instance `k`, `Rel` of its program on (inputs, advice, outputs)
is what that program's `ArxCo` proves for every instance of its coprocessor, the inputs being the
links' values is the slab's wiring (an input word equal to an earlier output word, or fixed to a
constant), and the pins are fixed words of the same wiring.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabPlan (AVal Outs)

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

/-! ## The whole plan -/

/-- Instance `k`'s words are in its program's relation with its links' values as inputs (`adv k`
the advice words, `W k` the outputs), and its pinned output words hold. -/
def InstOk (W : Outs) (adv : List (List Word)) (k : Nat) (x : Inst) : Prop :=
  Rel x.prog (x.links.map (AVal.eval W)) (adv.getD k []) ((List.range x.prog.outputs.length).map (W k)) ∧
    ∀ q ∈ x.pins, W k q.1 = q.2

/-- Every instance of the list is `InstOk`. -/
def AllOk (W : Outs) (adv : List (List Word)) (F : List Inst) : Prop := ∀ j x, F[j]? = some x → InstOk W adv j x

theorem AllOk.prefix {W : Outs} {adv : List (List Word)} {l F : List Inst} (h : l <+: F) (hF : AllOk W adv F) : AllOk W adv l := by
  obtain ⟨t, rfl⟩ := h
  intro j x hx
  apply hF j x
  have hj : j < l.length := by
    rcases Nat.lt_or_ge j l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  rw [List.getElem?_append_left hj, hx]

theorem expandReps_prefix {e : Elf} {pub : List (BitVec 8)} {gi : Nat} {g : Seg} {cfg : Cfg} {L : Lifted} :
    ∀ (r k : Nat) (A : AState) (acc : Array Inst) {res : Nat × AState × Array Inst},
      expandReps e pub gi g cfg L r k A acc = some res →
      acc.toList <+: res.2.2.toList ∧ res.2.2.toList.length = acc.toList.length + r ∧ res.1 = k + r
  | 0, k, A, acc, res, h => by
    simp only [expandReps, Option.some.injEq] at h; subst h
    exact ⟨List.prefix_refl _, rfl, rfl⟩
  | r + 1, k, A, acc, res, h => by
    simp only [expandReps] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ls, _, ps, _, A', _, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := expandReps_prefix r (k + 1) A' _ h
      refine ⟨List.IsPrefix.trans ⟨_, (Array.toList_push ..).symm⟩ h1, ?_, by omega⟩
      rw [h2, Array.toList_push, List.length_append]; simp; omega
    · cases h

theorem expandReps_sound {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {W : Outs} {adv : List (List Word)}
    {gi : Nat} {g : Seg} {cfg : Cfg} (hcode : cfg.code = e.codeWord) (hsrcs : cfg.srcs = g.srcs) {L0 : Lifted}
    (hL : lift cfg g.pc g.n g.dirs = some L0) :
    ∀ (r k : Nat) (A : AState) (acc : Array Inst) {res : Nat × AState × Array Inst},
      expandReps e pub gi g cfg L0.flat r k A acc = some res → acc.toList.length = k →
      AllOk W adv res.2.2.toList → ∀ s, Desc e pub W A s → Desc e pub W res.2.1 (run (r * g.n) s).2
  | 0, k, A, acc, res, h, _, _, s, hd => by
    simp only [expandReps, Option.some.injEq] at h; subst h
    simpa [run, runFrom] using hd
  | r + 1, k, A, acc, res, h, hk, hall, s, hd => by
    simp only [expandReps] at h
    split at h
    · rename_i hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ls, hls, ps, hps, A', hnx, h⟩ := h
      obtain ⟨h1, _, _⟩ := expandReps_prefix r (k + 1) A' _ h
      have hok := AllOk.prefix h1 hall k ⟨gi, L0.flat.prog, ls, ps⟩ (by rw [Array.toList_push, List.getElem?_append_right (by omega), hk]; simp)
      obtain ⟨hrel, hpin⟩ := hok
      have hd' := inst_sound he hd hcode hL hc hnx hps (by rw [hsrcs]; exact hls) hrel hpin
      have := expandReps_sound he hcode hsrcs hL r (k + 1) A' _ h (by rw [Array.toList_push]; simp [hk]) hall _ hd'
      rwa [show (r + 1) * g.n = g.n + r * g.n by rw [Nat.succ_mul, Nat.add_comm], run_add]
    · cases h

theorem go_sound {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {W : Outs} {adv : List (List Word)} :
    ∀ (gs : List Seg) (gi k : Nat) (A : AState) (Ls : Array Lifted) (acc : Array Inst)
      {res : Array Lifted × Array Inst × AState},
      expand.go e pub gs gi k A Ls acc = some res → acc.toList.length = k →
      acc.toList <+: res.2.1.toList ∧ (AllOk W adv res.2.1.toList → ∀ s, Desc e pub W A s →
        ∃ N, Desc e pub W res.2.2 (run N s).2)
  | [], gi, k, A, Ls, acc, res, h, _ => by
    simp only [expand.go, Option.some.injEq] at h; subst h
    exact ⟨List.prefix_refl _, fun _ s hd => ⟨0, by simpa [run, runFrom] using hd⟩⟩
  | g :: gs, gi, k, A, Ls, acc, res, h, hk => by
    simp only [expand.go, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨L0, hL, ⟨k', A', acc'⟩, hx, h⟩ := h
    obtain ⟨p1, p2, p3⟩ := expandReps_prefix _ _ _ _ hx
    obtain ⟨q1, q2⟩ := go_sound he gs (gi + 1) k' A' _ acc' h (by simp only at p2 p3; rw [p2, hk, p3])
    refine ⟨p1.trans q1, fun hall s hd => ?_⟩
    have hd' := expandReps_sound he (cfg := segCfg e A g) rfl rfl hL g.reps k A acc hx hk (AllOk.prefix q1 hall) s hd
    obtain ⟨N, hN⟩ := q2 hall _ hd'
    exact ⟨g.reps * g.n + N, by rw [run_add]; exact hN⟩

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

/-- **The whole run.** If the receiver's `expand` of `plan` over the ELF succeeds and ends at the
exit call with code `0` and all of `pub` written, and every instance `k` is `InstOk` (its program's
relation holds on its links' values, advice `adv k` and outputs `W k`, and its pinned outputs hold),
then the machine run from the ELF's initial state halts with exit code `0` and has written exactly
`pub`. -/
theorem plan_sound {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {plan : List Seg}
    {Ls : Array Lifted} {insts : Array Inst} {Af : AState} (hx : expand e pub plan = some (Ls, insts, Af))
    (hex : Af.exits e pub = true) (W : Outs) (adv : List (List Word))
    (hok : ∀ k (h : k < insts.size), InstOk W adv k insts[k]) :
    ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub := by
  have hall : AllOk W adv insts.toList := by
    intro j x hx
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    exact hok j (by simpa using hj)
  obtain ⟨_, h2⟩ := go_sound (W := W) (adv := adv) he plan 0 0 (AState.init e) #[] #[] hx rfl
  obtain ⟨N, hd⟩ := h2 hall _ (init_desc e pub W)
  simp only [AState.exits, Bool.and_eq_true] at hex
  obtain ⟨⟨⟨⟨⟨hal, hdec⟩, h7⟩, h0⟩, hlen⟩, hlog⟩ := hex
  have hdec := beq_iff_eq.1 hdec
  have h7 := beq_iff_eq.1 h7
  have h0 := beq_iff_eq.1 h0
  have hlen := beq_iff_eq.1 hlen
  have hlog : ∀ r ∈ Af.log, r.overlaps Af.pc 4 = false := fun r hr => by
    simpa using List.all_eq_true.1 hlog r hr
  generalize hsdef : (run N (e.initState [])).2 = s at hd
  have hf : Fetched s .ecall := by
    refine ⟨hd.running, by rw [hd.pc]; exact hal, ?_⟩
    show decode (s.mem.read32 s.pc) = _
    rw [hd.mem, hd.pc, read32_storeMem _ _ _ _ hlog, initMem_fun he]
    exact hdec
  have hs := step_exit hf (by rw [hd.regs, h7]; rfl)
  have h1 : (run 1 s).2 = step s := by simp [run, runFrom, hd.running]
  refine ⟨N + 1, ?_, ?_⟩
  · rw [run_add, hsdef, h1, hs]
    show State.status _ = _
    simp only [hd.regs, h0]; rfl
  · rw [run_add, hsdef, h1, hs]
    show s.output = _
    rw [hd.output, hlen, List.take_length]

#assert_std_axioms plan_sound go_sound expandReps_sound inst_sound srcOf_ok byteC_ok symA_ok overlaps_of_span
  codeSpan_mem run_add init_desc

end RvLift.Arx

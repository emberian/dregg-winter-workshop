-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.FallbackPorts

namespace RvLift.Cfg

open RvLift RvLift.Isa Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- The dispatch loop evaluates each opcode once, then masks its contribution
with the corresponding text tag. Only branch opcodes contribute to taken. -/
private structure Args where
  x : Wire
  y : Wire
  operand : Wire
  raw : Wire
  fall : Wire
  imm : Wire
  target : Wire
  div : Wire

private def Args.candidate (a : Args) (o : Op) : Build Wire :=
  match o with
  | .load l => Gate.ext l a.raw
  | .jal | .jalr => pure a.fall
  | .lui => pure a.imm
  | .auipc => pure a.target
  | .m .div | .m .divu | .m .rem | .m .remu
  | .mw .divw | .mw .divuw | .mw .remw | .mw .remuw => pure a.div
  | _ => Gate.alu o a.x a.operand

private def Args.value (a : Args) (v : Nat → Word) : Op → Word
  | .load l => l.ext (v a.raw)
  | .jal | .jalr => v a.fall
  | .lui => v a.imm
  | .auipc => v a.target
  | .m .div | .m .divu | .m .rem | .m .remu
  | .mw .divw | .mw .divuw | .mw .remw | .mw .remuw => v a.div
  | .r op => op.eval (v a.x) (v a.operand)
  | .rw op => op.eval (v a.x) (v a.operand)
  | .m op => op.eval (v a.x) (v a.operand)
  | .mw op => op.eval (v a.x) (v a.operand)
  | _ => 0#64

private def Args.taken (a : Args) (v : Nat → Word) : Op → Word
  | .branch b => bit (b.cond (v a.x) (v a.y))
  | _ => 0#64

private theorem candidate_spec (a : Args) (o : Op) (g : Net) :
    let p := (a.candidate o).run g
    PureSub g p.2 ∧ ∀ v : Nat → Word, p.2.circuit.Sat [] v → WireEnv v →
      v p.1 = a.value v o := by
  have h := alu_spec o a.x a.operand g
  cases o with
  | load l =>
    obtain ⟨hs,hv⟩ := ext_spec l a.raw g
    exact ⟨hs, fun v sat _ => hv v sat⟩
  | r op => exact ⟨h.1, fun v sat env => (h.2 v sat env).1 op rfl⟩
  | rw op => exact ⟨h.1, fun v sat env => (h.2 v sat env).2.1 op rfl⟩
  | m op =>
    cases op with
    | mul => exact ⟨h.1, fun v sat env => (h.2 v sat env).2.2.1 rfl⟩
    | mulh => exact ⟨h.1, fun v sat env => (h.2 v sat env).2.2.2.1 rfl⟩
    | mulhsu => exact ⟨h.1, fun v sat env => (h.2 v sat env).2.2.2.2.1 rfl⟩
    | mulhu => exact ⟨h.1, fun v sat env => (h.2 v sat env).2.2.2.2.2.1 rfl⟩
    | _ => exact ⟨PureSub.refl _, fun _ _ _ => rfl⟩
  | mw op =>
    cases op with
    | mulw => exact ⟨h.1, fun v sat env => (h.2 v sat env).2.2.2.2.2.2 rfl⟩
    | _ => exact ⟨PureSub.refl _, fun _ _ _ => rfl⟩
  | branch _ | store _ | fence | ecall | ebreak =>
    exact ⟨PureSub.refl _, fun _ _ env => env.zero_eq⟩
  | _ => exact ⟨PureSub.refl _, fun _ _ _ => rfl⟩

private def Args.dispatch (a : Args) (ms : Array Wire) (o : Op) (st : Wire × Wire) :
    Build (ForInStep (Wire × Wire)) :=
  match o with
  | .branch b => do
    let br ← Gate.branch b a.x a.y
    let bm ← Gate.band ms[o.tag]! br
    let t ← Gate.bx st.1 bm
    return .yield (t, st.2)
  | .store _ | .fence | .ecall | .ebreak => pure (.yield st)
  | _ => do
    let val ← a.candidate o
    let bm ← Gate.band ms[o.tag]! val
    let r ← Gate.bx st.2 bm
    return .yield (st.1, r)

private theorem dispatch_spec (a : Args) (ms : Array Wire) (o : Op) (t r : Wire) (g : Net) :
    ∃ t' r' g', (a.dispatch ms o (t,r)).run g = (.yield (t',r'),g') ∧ PureSub g g' ∧
      ∀ v : Nat → Word, g'.circuit.Sat [] v → WireEnv v →
        v t' = v t ^^^ (v ms[o.tag]! &&& a.taken v o) ∧
        v r' = v r ^^^ (v ms[o.tag]! &&& a.value v o) := by
  have result : ∀ u : Op,
      (∀ v, a.taken v u = 0#64) →
      (a.dispatch ms u (t,r) = do
        let val ← a.candidate u
        let bm ← Gate.band ms[u.tag]! val
        let r' ← Gate.bx r bm
        return .yield (t,r')) →
      ∃ t' r' g', (a.dispatch ms u (t,r)).run g = (.yield (t',r'),g') ∧ PureSub g g' ∧
        ∀ v : Nat → Word, g'.circuit.Sat [] v → WireEnv v →
          v t' = v t ^^^ (v ms[u.tag]! &&& a.taken v u) ∧
          v r' = v r ^^^ (v ms[u.tag]! &&& a.value v u) := by
    intro u ht heq
    obtain ⟨s1,v1⟩ := candidate_spec a u g
    rcases h1 : (a.candidate u).run g with ⟨val,g1⟩; rw [h1] at s1 v1
    obtain ⟨s2,v2⟩ := band_spec ms[u.tag]! val g1
    rcases h2 : (Gate.band ms[u.tag]! val).run g1 with ⟨bm,g2⟩; rw [h2] at s2 v2
    obtain ⟨s3,v3⟩ := bx_spec r bm g2
    rcases h3 : (Gate.bx r bm).run g2 with ⟨rr,g3⟩; rw [h3] at s3 v3
    refine ⟨t,rr,g3,?_,s1.trans (s2.trans s3),fun v sat env => ?_⟩
    · simp only [heq, Build.run_bind, Build.run_pure, h1,h2,h3]
    · rw [ht, v3 v sat, v2 v (s3.sat sat), v1 v (s2.sat (s3.sat sat)) env]
      simp
  cases o with
  | branch b =>
    obtain ⟨s1,v1⟩ := branch_spec b a.x a.y g
    rcases h1 : (Gate.branch b a.x a.y).run g with ⟨val,g1⟩; rw [h1] at s1 v1
    obtain ⟨s2,v2⟩ := band_spec ms[(Op.branch b).tag]! val g1
    rcases h2 : (Gate.band ms[(Op.branch b).tag]! val).run g1 with ⟨bm,g2⟩; rw [h2] at s2 v2
    obtain ⟨s3,v3⟩ := bx_spec t bm g2
    rcases h3 : (Gate.bx t bm).run g2 with ⟨tt,g3⟩; rw [h3] at s3 v3
    refine ⟨tt,r,g3,?_,s1.trans (s2.trans s3),fun v sat env => ?_⟩
    · simp only [Args.dispatch, Build.run_bind, Build.run_pure, h1,h2,h3]
    · rw [v3 v sat, v2 v (s3.sat sat), v1 v (s2.sat (s3.sat sat)) env]
      simp [Args.taken, Args.value]
  | store _ | fence | ecall | ebreak =>
    exact ⟨t,r,g,rfl,PureSub.refl g,fun _ _ _ => by simp [Args.value, Args.taken]⟩
  | _ => exact result _ (fun _ => rfl) rfl

private theorem dispatch_loop (a : Args) (ms : Array Wire) (os : List Op) (t r : Wire) (g : Net)
    (hsub : ∀ o ∈ os, o ∈ ops) (hnd : os.Nodup) :
    let p := (forIn (m := Build) os (t,r) (a.dispatch ms)).run g
    PureSub g p.2 ∧ ∀ (v : Nat → Word) (o : Op),
      p.2.circuit.Sat [] v → WireEnv v → o ∈ ops →
      (∀ j < 64, v ms[j]! = if o.tag = j then BitVec.allOnes 64 else 0#64) →
      v p.1.1 = v t ^^^ (if o ∈ os then a.taken v o else 0#64) ∧
      v p.1.2 = v r ^^^ (if o ∈ os then a.value v o else 0#64) := by
  induction os generalizing t r g with
  | nil => exact ⟨PureSub.refl _, fun _ _ _ _ _ _ => by simp [Build.run_pure]⟩
  | cons u us ih =>
    obtain ⟨une,nd⟩ := List.nodup_cons.1 hnd
    obtain ⟨t',r',g',heq,hs,hv⟩ := dispatch_spec a ms u t r g
    simp only [List.forIn_cons, Build.run_bind, heq]
    obtain ⟨hs',hv'⟩ := ih t' r' g' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) nd
    refine ⟨hs.trans hs',fun v o sat env ho hms => ?_⟩
    obtain ⟨ht,hr⟩ := hv v (hs'.sat sat) env
    obtain ⟨ht',hr'⟩ := hv' v o sat env ho hms
    have hu := hsub u List.mem_cons_self
    rw [ht',hr',ht,hr,hms _ (tag_lt_64 hu)]
    simp only [tag_inj ho hu]
    by_cases he : o = u
    · subst o
      simp only [List.mem_cons_self, ↓reduceIte, BitVec.allOnes_and, une, BitVec.xor_zero, and_self]
    · simp [he]


private def divCase (o : Op) : Bool :=
  match o with
  | .m .div | .m .divu | .m .rem | .m .remu
  | .mw .divw | .mw .divuw | .mw .remw | .mw .remuw => true
  | _ => false

private theorem value_isa (a : Args) (v : Nat → Word) (s : State) (t : TextRow)
    (hpc : s.pc = t.pc)
    (hx : v a.x = s.reg (unpack t.ins).rs1)
    (hy : v a.y = s.reg (unpack t.ins).rs2)
    (himm : v a.imm = (unpack t.ins).imm)
    (hfl : v a.fall = t.fall)
    (htg : v a.target = t.target)
    (hop : v a.operand = v a.y + (unpack t.ins).imm)
    (hld : ∀ lop, (unpack t.ins).op = .load lop →
      lop.ext (v a.raw) = lop.load s.mem (v a.x + (unpack t.ins).imm))
    (hdv : divCase (unpack t.ins).op → v a.div = instrResult s t.len t.ins) :
    a.value v (unpack t.ins).op = instrResult s t.len t.ins := by
  obtain ⟨pc,ins,len⟩ := t
  have hz0 : s.reg 0 = 0#64 := rfl
  cases ins with
  | load l rd r im =>
    have h := hld l rfl
    rw [hx] at h
    exact h
  | shiftiop op rd r sh =>
    have hex : (sh.setWidth 64).extractLsb' 0 6 = sh := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]; omega
    cases op <;> simp [Args.value, instrResult, hop, hx, hy, unpack, hz0, ROp.eval, SOp.eval, hex]
  | shiftiwop op rd r sh =>
    have hex : (sh.setWidth 64).extractLsb' 0 5 = sh := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]; omega
    cases op <;> simp [Args.value, instrResult, hop, hx, hy, unpack, hz0, RWOp.eval, SOp.evalW, hex]
  | mul mo _ _ _ =>
    cases mo <;> first | exact hdv rfl | simp [Args.value, instrResult, hop, hx, hy, unpack]
  | mulw mo _ _ _ =>
    cases mo <;> first | exact hdv rfl | simp [Args.value, instrResult, hop, hx, hy, unpack]
  | utype u _ _ =>
    cases u <;> simp [Args.value, instrResult, himm, htg, TextRow.target, hpc, unpack]
  | itype op _ _ _ =>
    cases op <;> simp [Args.value, instrResult, hop, hx, hy, unpack, hz0, ROp.eval, IOp.eval]
  | addiw _ _ _ =>
    simp [Args.value, instrResult, hop, hx, hy, unpack, hz0, RWOp.eval, addiwEval, Arx.lo32_sext]
  | _ => simp [Args.value, instrResult, hop, hx, hy, unpack, hfl, TextRow.fall, hpc]

set_option maxHeartbeats 1200000 in
open Classical in
private theorem fbPhase4_spec (ms dst : Array Wire)
    (x y imm fall target addr operand raw halt rd doneBytes more takeIn putOut : Wire) (g : Net) :
    let g₁ := ((fbPhase4 ms dst x y imm fall target addr operand raw halt rd doneBytes more takeIn putOut).run g).2
    PureSub g g₁ ∧
    ∀ (v : Nat → Word) (t : TextRow) (haltB rdB moreB takeInB putOutB : Bool),
      let f := unpack t.ins
      g₁.circuit.Sat [] v → WireEnv v →
      (∀ j < 64, v ms[j]! = if f.op.tag = j then BitVec.allOnes 64 else 0#64) →
      (∀ j < 32, v dst[j]! = if f.rd.val = j then BitVec.allOnes 64 else 0#64) →
      v halt = bit haltB → v rd = bit rdB → v more = bit moreB →
      v takeIn = bit takeInB → v putOut = bit putOutB →
      (moreB && haltB) = false →
      v 39 = bit (!haltB) ∧
      v 78 = bit haltB ∧
      v 80 = bit haltB ∧
      v 79 = (if haltB then v (Gate.reg 10) else 0#64) ∧
      v 76 = (if moreB then v doneBytes else 0#64) ∧
      (v 72).toNat = (v 33).toNat + 1 ∧
      v 73 = v g.clock ∧
      (v 74).toNat = (v 35).toNat + (if takeInB then 1 else 0) ∧
      (v 75).toNat = (v 36).toNat + (if putOutB then 1 else 0) ∧
      v 77 = v 38 ∧
      -- Next PC.
      (v 40 = if (moreB || haltB) then v 1
        else if f.op = .jalr then (v addr) &&& ~~~1
        else if (f.op = .jal ∨ ∃ bop, f.op = .branch bop ∧ bop.cond (v x) (v y) = true) then v target
        else v fall) ∧
      -- Output registers `40 + r` (`1 ≤ r < 32`).
      (∀ (s : State),
        s.pc = t.pc →
        v x = s.reg f.rs1 → v y = s.reg f.rs2 →
        v imm = f.imm → v fall = t.fall → v target = t.target →
        v operand = v y + f.imm →
        (∀ lop, f.op = .load lop → lop.ext (v raw) = lop.load s.mem (v x + f.imm)) →
        ∀ r : Reg, r ≠ 0 →
          v (40 + r.val) =
            if (rdB && !moreB) && decide (r.val = 10) then v doneBytes
            else if r = f.rd then instrResult s t.len t.ins
            else v (Gate.reg r.val)) := by
  unfold fbPhase4
  dsimp only
  obtain ⟨hs_sg, hv_sg⟩ := oneOf_spec ms [.m .div, .m .rem, .mw .divw, .mw .remw] (by simp [ops]) (by decide) g
  rcases h1 : (Gate.oneOf ms [.m .div, .m .rem, .mw .divw, .mw .remw]).run g with ⟨signedW, g1⟩
  rw [h1] at hs_sg hv_sg; rw [Build.run_bind, h1]; dsimp only
  obtain ⟨hs_nr, hv_nr⟩ := oneOf_spec ms [.mw .divw, .mw .remw, .mw .divuw, .mw .remuw] (by simp [ops]) (by decide) g1
  rcases h2 : (Gate.oneOf ms [.mw .divw, .mw .remw, .mw .divuw, .mw .remuw]).run g1 with ⟨narrowW, g2⟩
  rw [h2] at hs_nr hv_nr; rw [Build.run_bind, h2]; dsimp only
  obtain ⟨hs_rm, hv_rm⟩ := oneOf_spec ms [.m .rem, .m .remu, .mw .remw, .mw .remuw] (by simp [ops]) (by decide) g2
  rcases h3 : (Gate.oneOf ms [.m .rem, .m .remu, .mw .remw, .mw .remuw]).run g2 with ⟨remW, g3⟩
  rw [h3] at hs_rm hv_rm; rw [Build.run_bind, h3]; dsimp only
  obtain ⟨hs_dv, hv_dv⟩ := divide_spec x y signedW narrowW remW g3
  rcases h4 : (Gate.divide x y signedW narrowW remW).run g3 with ⟨divResult, g4⟩
  rw [h4] at hs_dv hv_dv; rw [Build.run_bind, h4]; dsimp only
  obtain ⟨hs_tk0, hv_tk0⟩ := oneOf_spec ms [.jal] (by simp [ops]) (by decide) g4
  rcases h5 : (Gate.oneOf ms [.jal]).run g4 with ⟨taken0, g5⟩
  rw [h5] at hs_tk0 hv_tk0; rw [Build.run_bind, h5]; dsimp only
  let a : Args := ⟨x,y,operand,raw,fall,imm,target,divResult⟩
  rw [Build.run_bind]
  generalize hos : ops = os
  have hsos : ∀ o ∈ os, o ∈ ops := by rw [← hos]; exact fun _ h => h
  obtain ⟨hs_aloop, hv_aloop⟩ := dispatch_loop a ms os taken0 Gate.zero g5 hsos (hos ▸ ops_nodup)
  rcases h6 : (forIn (m := Build) os (taken0, Gate.zero) (a.dispatch ms)).run g5 with ⟨⟨takenW, resW⟩, g6⟩
  rw [h6] at hs_aloop hv_aloop
  have hdisp : (fun (o : Op) (st : Wire × Wire) =>
      let m := ms[o.tag]!
      (do
        let mut taken := st.1
        let mut result := st.2
        match o with
        | .branch b => taken ← Gate.bx taken (← Gate.band m (← Gate.branch b x y))
        | .store _ | .fence | .ecall | .ebreak => pure ()
        | _ =>
          let val ← match o with
            | .load l => Gate.ext l raw
            | .jal | .jalr => pure fall
            | .lui => pure imm
            | .auipc => pure target
            | .m .div | .m .divu | .m .rem | .m .remu
            | .mw .divw | .mw .divuw | .mw .remw | .mw .remuw => pure divResult
            | _ => Gate.alu o x operand
          result ← Gate.bx result (← Gate.band m val)
        return ForInStep.yield (taken,result))) = a.dispatch ms := by
    funext o st
    cases o <;> try rfl
    case m op => cases op <;> rfl
    case mw op => cases op <;> rfl
  erw [hdisp, h6]; dsimp only
  obtain ⟨hs_bpc, hv_bpc⟩ := mux_spec takenW target fall g6
  rcases h7 : (Gate.mux takenW target fall).run g6 with ⟨basePc, g7⟩; rw [h7] at hs_bpc hv_bpc; rw [Build.run_bind, h7]; dsimp only
  obtain ⟨hs_jr, hv_jr⟩ := oneOf_spec ms [.jalr] (by simp [ops]) (by decide) g7
  rcases h8 : (Gate.oneOf ms [.jalr]).run g7 with ⟨isJalr, g8⟩; rw [h8] at hs_jr hv_jr; rw [Build.run_bind, h8]; dsimp only
  obtain ⟨hs_ma, hv_ma⟩ := mask_spec addr (~~~1) g8
  rcases h9 : (Gate.mask addr (~~~1)).run g8 with ⟨mAddr, g9⟩; rw [h9] at hs_ma hv_ma; rw [Build.run_bind, h9]; dsimp only
  obtain ⟨hs_jpc, hv_jpc⟩ := mux_spec isJalr mAddr basePc g9
  rcases h10 : (Gate.mux isJalr mAddr basePc).run g9 with ⟨jumpPc, g10⟩; rw [h10] at hs_jpc hv_jpc; rw [Build.run_bind, h10]; dsimp only
  obtain ⟨hs_mh, hv_mh⟩ := bx_spec more halt g10
  rcases h11 : (Gate.bx more halt).run g10 with ⟨mhW, g11⟩; rw [h11] at hs_mh hv_mh; rw [Build.run_bind, h11]; dsimp only
  obtain ⟨hs_nx, hv_nx⟩ := mux_spec mhW 1 jumpPc g11
  rcases h12 : (Gate.mux mhW 1 jumpPc).run g11 with ⟨nextW, g12⟩; rw [h12] at hs_nx hv_nx; rw [Build.run_bind, h12]; dsimp only
  -- Loop over `[1:32]` updating `xs`
  have hr31 : ([1:32] : Std.Legacy.Range).size = 31 := rfl
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hr31]
  have hdst_loop : ∀ (rs : List Nat) (xs : Array Wire) (g0 : Net),
      xs.size = 32 →
      let q := (forIn (m := Build) rs xs (fun i __s => do
        let d1 ← Gate.bx resW (Gate.reg i)
        let d2 ← Gate.band dst[i]! d1
        let vw ← Gate.bx (Gate.reg i) d2
        return ForInStep.yield (__s.set! i vw))).run g0
      PureSub g0 q.2 ∧ q.1.size = 32 ∧
      ∀ (v : Nat → Word) (rdVal : Nat),
        q.2.circuit.Sat [] v →
        (∀ j < 32, v dst[j]! = if rdVal = j then BitVec.allOnes 64 else 0#64) →
        (∀ k < 32, k ∉ rs → q.1[k]! = xs[k]!) ∧
        (∀ k ∈ rs, k < 32 → v q.1[k]! = if rdVal = k then v resW else v (Gate.reg k)) := by
    intro rs
    induction rs with
    | nil =>
      intro xs g0 hsz
      exact ⟨PureSub.refl g0, hsz, fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ h => nomatch h⟩⟩
    | cons i tail ih =>
      intro xs g0 hsz
      simp only [List.forIn_cons]
      obtain ⟨s1, v1⟩ := bx_spec resW (Gate.reg i) g0
      rcases r1 : (Gate.bx resW (Gate.reg i)).run g0 with ⟨d1, a1⟩; rw [r1] at s1 v1
      rw [Build.run_bind, Build.run_bind, r1]; dsimp only
      obtain ⟨s2, v2⟩ := band_spec dst[i]! d1 a1
      rcases r2 : (Gate.band dst[i]! d1).run a1 with ⟨d2, a2⟩; rw [r2] at s2 v2
      rw [Build.run_bind, r2]; dsimp only
      obtain ⟨s3, v3⟩ := bx_spec (Gate.reg i) d2 a2
      rcases r3 : (Gate.bx (Gate.reg i) d2).run a2 with ⟨vw, a3⟩; rw [r3] at s3 v3
      rw [Build.run_bind, r3]; simp only [Build.run_pure]
      have hsz1 : (xs.set! i vw).size = 32 := by simp [Array.size_set!, hsz]
      obtain ⟨s4, hsz4, v4⟩ := ih (xs.set! i vw) a3 hsz1
      refine ⟨s1.trans (s2.trans (s3.trans s4)), hsz4, fun v rdVal hsat hdst => ?_⟩
      have h3 := s4.sat hsat; have h2 := s3.sat h3; have h1 := s2.sat h2
      obtain ⟨hkeep, hset⟩ := v4 v rdVal hsat hdst
      have hget_set : ∀ k < 32, (xs.set! i vw)[k]! = if k = i then vw else xs[k]! := by
        intro k hk
        by_cases hi32 : i < 32
        · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ k (by simp [hsz, hk]), Array.getElem_setIfInBounds]
          split
          · rename_i heq; simp [heq]
          · rename_i hne; rw [ite_eq_right (Ne.symm hne)]; exact (getElem!_pos xs k (by rw [hsz]; exact hk)).symm
        · have hne : k ≠ i := by omega
          rw [ite_eq_right hne, Array.set!_eq_setIfInBounds]
          have hout : ¬ (i < xs.size) := by rw [hsz]; exact hi32
          simp [Array.setIfInBounds, hout]
      refine ⟨fun k hk32 hnot => ?_, fun k hk_in hk32 => ?_⟩
      · have hnot_i : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot_t : k ∉ tail := fun h => hnot (List.mem_cons_of_mem _ h)
        rw [hkeep k hk32 hnot_t, hget_set k hk32, ite_eq_right hnot_i]
      · by_cases hk_t : k ∈ tail
        · exact hset k hk_t hk32
        · rcases List.mem_cons.1 hk_in with rfl | h
          · rw [hkeep k hk32 hk_t, hget_set k hk32, ite_eq_left rfl,
                v3 v h3, v2 v h2, v1 v h1, hdst k hk32]
            by_cases hrd : rdVal = k
            · simp only [hrd, ↓reduceIte, BitVec.allOnes_and]
              apply BitVec.eq_of_getLsbD_eq; intro bit_i _
              simp only [BitVec.getLsbD_xor]
              cases (v resW).getLsbD bit_i <;> cases (v (Gate.reg k)).getLsbD bit_i <;> rfl
            · simp [hrd]
          · exact absurd h hk_t
  obtain ⟨hs_xs, hsz_xs, hv_xs⟩ := hdst_loop (List.range' 1 31) Gate.regs g12 (by simp [Gate.regs])
  rcases h13 : (forIn (m := Build) (List.range' 1 31) Gate.regs _).run g12 with ⟨xs1, g13⟩
  rw [h13] at hs_xs hsz_xs hv_xs; rw [Build.run_bind, h13]; dsimp only
  obtain ⟨hs_im, hv_im⟩ := inv_spec more g13
  rcases h14 : (Gate.inv more).run g13 with ⟨invMore, g14⟩; rw [h14] at hs_im hv_im; rw [Build.run_bind, h14]; dsimp only
  obtain ⟨hs_fr, hv_fr⟩ := band_spec rd invMore g14
  rcases h15 : (Gate.band rd invMore).run g14 with ⟨finRd, g15⟩; rw [h15] at hs_fr hv_fr; rw [Build.run_bind, h15]; dsimp only
  obtain ⟨hs_x10, hv_x10⟩ := mux_spec finRd doneBytes xs1[10]! g15
  rcases h16 : (Gate.mux finRd doneBytes xs1[10]!).run g15 with ⟨x10W, g16⟩; rw [h16] at hs_x10 hv_x10; rw [Build.run_bind, h16]; dsimp only
  let xs2 := xs1.set! 10 x10W
  obtain ⟨hs_cd, hv_cd⟩ := gated_spec halt (Gate.reg 10) g16
  rcases h17 : (Gate.gated halt (Gate.reg 10)).run g16 with ⟨codeW, g17⟩; rw [h17] at hs_cd hv_cd; rw [Build.run_bind, h17]; dsimp only
  obtain ⟨hs_io, hv_io⟩ := gated_spec more doneBytes g17
  rcases h18 : (Gate.gated more doneBytes).run g17 with ⟨ioW, g18⟩; rw [h18] at hs_io hv_io; rw [Build.run_bind, h18]; dsimp only
  obtain ⟨hs_fin, hv_fin⟩ := finish_spec nextW xs2 halt codeW ioW takeIn putOut g18
  have hPureAll : PureSub g ((Gate.finish nextW xs2 halt codeW ioW takeIn putOut).run g18).2 :=
    hs_sg.trans <| hs_nr.trans <| hs_rm.trans <| hs_dv.trans <| hs_tk0.trans <| hs_aloop.trans <|
    hs_bpc.trans <| hs_jr.trans <| hs_ma.trans <| hs_jpc.trans <| hs_mh.trans <| hs_nx.trans <|
    hs_xs.trans <| hs_im.trans <| hs_fr.trans <| hs_x10.trans <| hs_cd.trans <| hs_io.trans hs_fin
  refine ⟨hPureAll, fun v t haltB rdB moreB takeInB putOutB hsat henv hms hdst hhlt hrd hmr htk hpo hmh_disj => ?_⟩
  let f := unpack t.ins
  have hcur : f.op ∈ ops := unpack_op_mem t.ins
  have s18 := hs_fin.sat hsat; have s17 := hs_io.sat s18; have s16 := hs_cd.sat s17
  have s15 := hs_x10.sat s16;  have s14 := hs_fr.sat s15; have s13 := hs_im.sat s14
  have s12 := hs_xs.sat s13;   have s11 := hs_nx.sat s12; have s10 := hs_mh.sat s11
  have s9  := hs_jpc.sat s10;  have s8  := hs_ma.sat s9;  have s7  := hs_jr.sat s8
  have s6  := hs_bpc.sat s7;   have s5  := hs_aloop.sat s6; have s4 := hs_tk0.sat s5
  have s3  := hs_dv.sat s4;    have s2  := hs_rm.sat s3;  have s1  := hs_nr.sat s2
  obtain ⟨h39, h40, hregs_fin, h72, h73, h74, h75, h76, h77, h78, h79, h80⟩ :=
    hv_fin v haltB takeInB putOutB hsat henv hhlt htk hpo
  have h79_eq : v 79 = if haltB then v (Gate.reg 10) else 0#64 :=
    h79.trans (hv_cd v haltB s17 henv.zero_eq hhlt)
  have h76_eq : v 76 = if moreB then v doneBytes else 0#64 :=
    h76.trans (hv_io v moreB s18 henv.zero_eq hmr)
  have h73_eq : v 73 = v g.clock :=
    h73.trans (congrArg v (hs_sg.trans <| hs_nr.trans <| hs_rm.trans <| hs_dv.trans <| hs_tk0.trans <| hs_aloop.trans <|
      hs_bpc.trans <| hs_jr.trans <| hs_ma.trans <| hs_jpc.trans <| hs_mh.trans <| hs_nx.trans <|
      hs_xs.trans <| hs_im.trans <| hs_fr.trans <| hs_x10.trans <| hs_cd.trans hs_io).clock_eq)
  have hsg_b : v signedW = bit (decide (f.op ∈ [.m .div, .m .rem, .mw .divw, .mw .remw])) :=
    hv_sg v f.op s1 henv hcur hms
  have hnr_b : v narrowW = bit (decide (f.op ∈ [.mw .divw, .mw .remw, .mw .divuw, .mw .remuw])) :=
    hv_nr v f.op s2 henv hcur hms
  have hrm_b : v remW = bit (decide (f.op ∈ [.m .rem, .m .remu, .mw .remw, .mw .remuw])) :=
    hv_rm v f.op s3 henv hcur hms
  have hdv_val : ∀ (s : State), v x = s.reg f.rs1 → v y = s.reg f.rs2 →
      divCase f.op → v divResult = instrResult s t.len t.ins := by
    intro s hx hy hd
    have hdv := hv_dv v _ _ _ s4 henv hsg_b hnr_b hrm_b
    rw [hx, hy] at hdv
    dsimp only at hdv
    cases hi : t.ins <;> simp [f, unpack, hi, divCase] at hd
    case utype u _ _ => cases u <;> simp [divCase] at hd
    case mul mo _ _ _ =>
      cases mo <;> simp [divCase] at hd <;> simp [f, unpack, hi, instrResult] at hdv ⊢ <;> exact hdv
    case mulw mwo _ _ _ =>
      cases mwo <;> simp [divCase] at hd <;> simp [f, unpack, hi, instrResult] at hdv ⊢ <;> exact hdv
  -- The selected branch and the JAL indicator determine the PC mux.
  have htk0_b : v taken0 = bit (decide (f.op = .jal)) := by
    simpa using hv_tk0 v f.op s5 henv hcur hms
  obtain ⟨htk_eq,hres_eq⟩ := hv_aloop v f.op s6 henv hcur hms
  dsimp only at htk_eq hres_eq
  rw [ite_eq_left (show f.op ∈ os from hos ▸ hcur)] at htk_eq hres_eq
  rw [henv.zero_eq, BitVec.zero_xor] at hres_eq
  refine ⟨h39, h78, h80, h79_eq, h76_eq, h72, h73_eq, h74, h75, h77, ?_, ?_⟩
  · let tkB : Bool := decide (f.op = .jal) || (match f.op with | .branch b => b.cond (v x) (v y) | _ => false)
    have hv_tkW : v takenW = bit tkB := by
      rw [htk_eq, htk0_b]
      cases hop_c : f.op <;> simp [tkB, hop_c, Args.taken, bit, a]
    have hv_bpc_eq : v basePc = if tkB then v target else v fall :=
      hv_bpc v tkB s7 henv.zero_eq hv_tkW
    have hv_jr_eq : v isJalr = bit (decide (f.op = .jalr)) := by
      simpa using hv_jr v f.op s8 henv hcur hms
    have hv_jpc_eq : v jumpPc = if decide (f.op = .jalr) then (v addr) &&& ~~~1 else v basePc := by
      rw [hv_jpc v (decide (f.op = .jalr)) s10 henv.zero_eq hv_jr_eq, hv_ma v s9]
    have hv_mh_eq : v mhW = bit (moreB || haltB) := by
      rw [hv_mh v s11, hmr, hhlt]; cases moreB <;> cases haltB <;> simp [bit] at hmh_disj ⊢
    rw [h40, hv_nx v (moreB || haltB) s12 henv.zero_eq hv_mh_eq, hv_jpc_eq, hv_bpc_eq]
    cases hop_c : (unpack t.ins).op <;> simp [tkB, f, hop_c]
  · intro s hpc hx hy himm hfl htg hop hld r hr0
    have hv_eq : v resW = instrResult s t.len t.ins :=
      hres_eq.trans (value_isa a v s t hpc hx hy himm hfl htg hop hld (hdv_val s hx hy))
    obtain ⟨hxs_keep, hxs_in⟩ := hv_xs v f.rd.val s13 hdst
    have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
    have hmem_r : r.val ∈ List.range' 1 31 := List.mem_range'.2 ⟨r.val - 1, by omega, by omega⟩
    have hv_im_eq : v invMore = bit (!moreB) := by rw [hv_im v s14 henv.en_eq, hmr]; cases moreB <;> rfl
    have hv_fr_eq : v finRd = bit (rdB && !moreB) := by
      rw [hv_fr v s15, hrd, hv_im_eq]; cases rdB <;> cases moreB <;> rfl
    have hxs2_get : xs2[r.val]! = if r.val = 10 then x10W else xs1[r.val]! := by
      simp only [xs2]
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ r.val (by simp [hsz_xs, r.isLt]), Array.getElem_setIfInBounds]
      split
      · rename_i heq; simp [heq.symm]
      · rename_i hne; rw [ite_eq_right (Ne.symm hne)]; exact (getElem!_pos xs1 r.val (by rw [hsz_xs]; exact r.isLt)).symm
    rw [hregs_fin r.val hr1 r.isLt, hxs2_get]
    have hxs1_val : ∀ k ∈ List.range' 1 31, k < 32 →
        v xs1[k]! = if f.rd.val = k then instrResult s t.len t.ins else v (Gate.reg k) := by
      intro k hk_in hk32
      rw [hxs_in k hk_in hk32, hv_eq]
    have hrd : f.rd.val = r.val ↔ r = (unpack t.ins).rd :=
      ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    by_cases hr10 : r.val = 10
    · rw [ite_eq_left hr10, hv_x10 v (rdB && !moreB) s16 henv.zero_eq hv_fr_eq,
          hxs1_val 10 (List.mem_range'.2 ⟨9, by decide, rfl⟩) (by decide)]
      rw [hr10] at hrd
      simp only [hr10, decide_true, Bool.and_true, hrd]
    · rw [ite_eq_right hr10, hxs1_val r.val hmem_r r.isLt]
      simp [hr10, hrd]

set_option maxHeartbeats 2200000 in
open Classical in
/-- An enabled fallback lane executes one ordinary instruction, a complete
exit or marker, or a single byte of a read or write. The count and EOF
conditions determine whether the same program counter must be linked again. -/
theorem r_step_sound {e : Elf} {book : CfgBook} {input output padding : List UInt8}
    {memOps : List Arx.PW} {v : Nat → Word}
    (he : e.imageOk = true)
    (hbook : book.elf = e ∧ book.text = textOf e)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hsat : R_step.circuit.Sat [] v)
    (hen : v Gate.en = 1#64)
    (hText : TextPortsOk book v R_step.text.toList)
    (hRom : RomPortsOk e v R_step.rom.toList)
    (hMem : MemPortsOk memOps v R_step.mem.toList)
    (hIn : InPortsOk (input ++ padding) v R_step.ins.toList)
    (hOut : OutPortsOk output v R_step.outs.toList)
    (hc_le : (v 34).toNat ≤ memOps.length)
    (hin_len : (v 38).toNat = input.length) :
    (v 72).toNat = (v 33).toNat + 1 ∧
    (v 73).toNat ≤ memOps.length ∧
    v 77 = v 38 ∧
    v 78 = v 80 ∧
    ∃ t ∈ textOf e,
      t.pc = v 1 ∧
      ((t.ins ≠ .ecall ∧
        v 37 = 0#64 ∧ v 39 = 1#64 ∧ v 80 = 0#64 ∧ v 76 = 0#64 ∧
        (v 74).toNat = (v 35).toNat ∧ (v 75).toNat = (v 36).toNat ∧
        ∀ s : State,
          s.status = .running → s.pc = v 1 →
          (∀ r : Reg, r ≠ 0 → s.reg r = v (Gate.reg r.val)) →
          s.mem = Arx.portMem e.imageByte (memOps.take (v 34).toNat) →
          (step s).status = .running ∧
          (step s).pc = v 40 ∧
          (∀ r : Reg, r ≠ 0 → (step s).reg r = v (40 + r.val)) ∧
          (step s).mem = Arx.portMem e.imageByte (memOps.take (v 73).toNat) ∧
          (step s).input = s.input ∧ (step s).output = s.output) ∨
       (t.ins = .ecall ∧ t.len = 4#64 ∧
        -- 4 mutually exclusive ECALL subcases.
        ((v (Gate.reg 17) = ABI.callExit ∧
          v 37 = 0#64 ∧ v 80 = 1#64 ∧ v 39 = 0#64 ∧ v 79 = v (Gate.reg 10) ∧
          (v 73).toNat = (v 34).toNat ∧ (v 74).toNat = (v 35).toNat ∧ (v 75).toNat = (v 36).toNat ∧
          ∀ s : State, s.status = .running → s.pc = v 1 →
            (∀ r : Reg, r ≠ 0 → s.reg r = v (Gate.reg r.val)) →
            s.mem = Arx.portMem e.imageByte (memOps.take (v 34).toNat) →
            step s = { s with status := .halted (v (Gate.reg 10)) }) ∨
         (v (Gate.reg 17) = ABI.callMarker ∧
          v 37 = 0#64 ∧ v 80 = 0#64 ∧ v 39 = 1#64 ∧ v 76 = 0#64 ∧
          (v 73).toNat = (v 34).toNat ∧ (v 74).toNat = (v 35).toNat ∧ (v 75).toNat = (v 36).toNat ∧
          v 40 = v 1 + 4#64 ∧ (∀ r : Reg, r ≠ 0 → v (40 + r.val) = v (Gate.reg r.val)) ∧
          ∀ s : State, s.status = .running → s.pc = v 1 →
            (∀ r : Reg, r ≠ 0 → s.reg r = v (Gate.reg r.val)) →
            s.mem = Arx.portMem e.imageByte (memOps.take (v 34).toNat) →
            step s = { s with pc := v 1 + 4#64 }) ∨
         (v (Gate.reg 17) = ABI.callWrite ∧ v (Gate.reg 10) = 1#64 ∧
          v 80 = 0#64 ∧ v 39 = 1#64 ∧ (v 74).toNat = (v 35).toNat ∧
          Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
            Arx.portMem e.imageByte (memOps.take (v 34).toNat) ∧
          (∀ r : Reg, r ≠ 0 → v (40 + r.val) = v (Gate.reg r.val)) ∧
          (if (v 37).toNat < (v (Gate.reg 12)).toNat then
            (v 75).toNat = (v 36).toNat + 1 ∧
            (∃ b : UInt8, output[(v 36).toNat]? = some b ∧
              b.toBitVec = (Arx.portMem e.imageByte (memOps.take (v 34).toNat)) (v (Gate.reg 11) + v 37)) ∧
            (if (v 37).toNat + 1 < (v (Gate.reg 12)).toNat then
              v 40 = v 1 ∧ (v 76).toNat = (v 37).toNat + 1 ∧ v 76 = v 37 + 1#64
             else
              (v 37).toNat + 1 = (v (Gate.reg 12)).toNat ∧ v 40 = v 1 + 4#64 ∧ v 76 = 0#64)
           else
            (v 75).toNat = (v 36).toNat ∧ v 40 = v 1 + 4#64 ∧ v 76 = 0#64)) ∨
         (v (Gate.reg 17) = ABI.callRead ∧ v (Gate.reg 10) = 0#64 ∧
          v 80 = 0#64 ∧ v 39 = 1#64 ∧ (v 75).toNat = (v 36).toNat ∧
          (∀ r : Reg, r ≠ 0 → r ≠ ABI.regA0 → v (40 + r.val) = v (Gate.reg r.val)) ∧
          (if (v 37).toNat < (v (Gate.reg 12)).toNat ∧ (v 35).toNat < input.length then
            (v 74).toNat = (v 35).toNat + 1 ∧
            (∃ b : UInt8, input[(v 35).toNat]? = some b ∧
              Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
                (Arx.portMem e.imageByte (memOps.take (v 34).toNat)).write8 (v (Gate.reg 11) + v 37) b.toBitVec) ∧
            (if (v 37).toNat + 1 < (v (Gate.reg 12)).toNat ∧ (v 35).toNat + 1 < input.length then
              v 40 = v 1 ∧ (v 76).toNat = (v 37).toNat + 1 ∧ v 76 = v 37 + 1#64 ∧ v (40 + 10) = 0#64
             else
              v 40 = v 1 + 4#64 ∧ v 76 = 0#64 ∧
              v (40 + 10) = BitVec.ofNat 64 ((v 37).toNat + 1))
           else
            (v 74).toNat = (v 35).toNat ∧
            Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
              Arx.portMem e.imageByte (memOps.take (v 34).toNat) ∧
            v 40 = v 1 + 4#64 ∧ v 76 = 0#64 ∧ v (40 + 10) = v 37))))) := by
  unfold R_step at hsat hText hRom hMem hIn hOut
  rw [fallback_eq_phases] at hsat hText hRom hMem hIn hOut
  obtain ⟨hs1, hclk1, _, _, _, _, hfn1⟩ := fbPhase1_spec book
  rw [Build.run_bind] at hsat hText hRom hMem hIn hOut
  rcases p1 : fbPhase1.run {} with ⟨⟨fields, ms, dst, x, y, imm, fall, target, addr, operand⟩, g1⟩
  rw [p1] at hs1 hclk1 hfn1 hsat hText hRom hMem hIn hOut
  dsimp only at hsat hText hRom hMem hIn hOut
  obtain ⟨hs2, hclk2, htx2, _, _, _, hfn2⟩ := fbPhase2_spec ms g1
  rw [Build.run_bind] at hsat hText hRom hMem hIn hOut
  rcases p2 : (fbPhase2 ms).run g1 with ⟨⟨halt, rd, wr, mark, takeIn, putOut, io, doneBytes, more, byte⟩, g2⟩
  rw [p2] at hs2 hclk2 htx2 hfn2 hsat hText hRom hMem hIn hOut
  dsimp only at hsat hText hRom hMem hIn hOut
  obtain ⟨hs3, htx3, hin3, hfn3⟩ := fbPhase3_spec ms takeIn putOut io addr byte y g2
  rw [Build.run_bind] at hsat hText hRom hMem hIn hOut
  rcases p3 : (fbPhase3 ms takeIn putOut io addr byte y).run g2 with ⟨⟨raw, outW⟩, g3⟩
  rw [p3] at hs3 htx3 hin3 hfn3 hsat hText hRom hMem hIn hOut
  dsimp only at hsat hText hRom hMem hIn hOut
  obtain ⟨hs4, hfn4⟩ := fbPhase4_spec ms dst x y imm fall target addr operand raw halt rd doneBytes more takeIn putOut g3
  have s3 := hs4.sat hsat; have s2 := hs3.sat s3; have s1 := hs2.sat s2
  have hText1 : TextPortsOk book v g1.text.toList :=
    htx2 ▸ (htx3 ▸ (hs4.text_eq ▸ hText))
  have hIn2 : InPortsOk (input ++ padding) v g2.ins.toList :=
    hin3 ▸ (hs4.ins_eq ▸ hIn)
  have hRom3 : RomPortsOk e v g3.rom.toList := hs4.rom_eq ▸ hRom
  have hMem3 : MemPortsOk memOps v g3.mem.toList := hs4.mem_eq ▸ hMem
  have hOut3 : OutPortsOk output v g3.outs.toList := hs4.outs_eq ▸ hOut
  obtain ⟨henv, t, ht_book, hv1, hms, hdst, hvx, hvy, hvimm, hvfall, hvtgt, hvaddr, hvop⟩ :=
    hfn1 v s1 hen hText1
  have ht_mem : t ∈ textOf e := hbook.2 ▸ ht_book
  have ht_props := textOf_mem_props he ht_mem
  let f := unpack t.ins
  have hcur : f.op ∈ ops := unpack_op_mem t.ins
  obtain ⟨hno_ebk, hsys_cases, hrd_a0, hwr_a0, h37_zero, hv_halt, hv_rd, hv_wr, _,
          hv_takeIn, hv_putOut, hv_io, hdone_nat, hdone_bv, ⟨moreB, hv_more, hmore_def⟩, hin_port⟩ :=
    hfn2 (input ++ padding) v f.op s2 henv hIn2 hcur hms
  let sysB  := decide (f.op = .ecall)
  let haltB := sysB && (v (Gate.reg 17) == ABI.callExit)
  let rdB   := sysB && (v (Gate.reg 17) == ABI.callRead)
  let wrB   := sysB && (v (Gate.reg 17) == ABI.callWrite)
  let wantB := (v 37).ult (v (Gate.reg 12))
  let takeInB := rdB && (wantB && (v 35).ult (v 38))
  let putOutB := wrB && wantB
  change (rdB ^^ wrB) = false → v 37 = 0#64 at h37_zero
  change (v doneBytes).toNat = (v 37).toNat + (if takeInB ^^ putOutB then 1 else 0) at hdone_nat
  change v doneBytes = v 37 + bit (takeInB ^^ putOutB) at hdone_bv
  change moreB = ((v doneBytes).ult (v (Gate.reg 12)) &&
    ((takeInB && (BitVec.ofNat 64 ((v 35).toNat + (if takeInB then 1 else 0))).ult (v 38)) ^^ putOutB)) at hmore_def
  have hrd_wr_disj : (rdB && wrB) = false := by
    by_cases h1 : v (Gate.reg 17) == ABI.callRead
    · have heq : v (Gate.reg 17) = ABI.callRead := beq_iff_eq.1 h1
      have h2 : (v (Gate.reg 17) == ABI.callWrite) = false := by rw [heq]; decide
      simp [rdB, wrB, h2]
    · simp [rdB, h1]
  have htk_po_disj : (takeInB && putOutB) = false := by
    cases h1 : rdB <;> cases h2 : wrB <;> simp [takeInB, putOutB, h1, h2] at hrd_wr_disj ⊢
  have hio_ecall : (takeInB || putOutB) = true → f.op = .ecall := by
    intro h
    by_cases hs : f.op = .ecall
    · exact hs
    · simp [takeInB, putOutB, rdB, wrB, sysB, hs] at h
  have hmh_disj : (moreB && haltB) = false := by
    by_cases hh : haltB = true
    · have heq : v (Gate.reg 17) = ABI.callExit :=
        beq_iff_eq.mp (Eq.mp (Bool.and_eq_true _ _) hh).2
      have f1 : (v (Gate.reg 17) == ABI.callRead) = false := by rw [heq]; decide
      have f2 : (v (Gate.reg 17) == ABI.callWrite) = false := by rw [heq]; decide
      simp [hmore_def, takeInB, putOutB, rdB, wrB, f1, f2]
    · simp [hh]
  have hclk2_eq : g2.clock = 34 := hclk2.trans hclk1
  obtain ⟨hc3_le, hld_m, hst_m, hnoop_m, hread_m, hwrite_m⟩ :=
    hfn3 e memOps output v f.op takeInB putOutB s3 henv hRom3 hMem3 hOut3 hrun
      hcur hms hv_takeIn hv_putOut htk_po_disj hio_ecall hv_io (by rw [hclk2_eq]; exact hc_le)
  dsimp only at hc3_le hld_m hst_m hnoop_m hread_m hwrite_m
  rw [hclk2_eq] at hld_m hst_m hnoop_m hread_m hwrite_m
  obtain ⟨h39, h78, h80, h79, h76, h72, h73, h74, h75, h77, h40, hregs_out⟩ :=
    hfn4 v t haltB rdB moreB takeInB putOutB hsat henv hms hdst
      hv_halt hv_rd hv_more hv_takeIn hv_putOut hmh_disj
  change v 40 = (if (moreB || haltB) then v 1 else if f.op = .jalr then v addr &&& ~~~1
    else if (f.op = .jal ∨ ∃ bop, f.op = .branch bop ∧ bop.cond (v x) (v y) = true) then v target
    else v fall) at h40
  have hc73_le : (v 73).toNat ≤ memOps.length := by rw [h73]; exact hc3_le
  refine ⟨h72, hc73_le, h77, h78.trans h80.symm, t, ht_mem, hv1.symm, ?_⟩
  by_cases hecall : t.ins = .ecall
  · -- `t.ins = .ecall`
    right
    have ht_len4 : t.len = 4#64 := ht_props.2.2.2.2.1 hecall
    have hf_ec : f.op = .ecall := by simp [f, hecall, unpack]
    have hsysT : sysB = true := decide_eq_true hf_ec
    have hf_rd0 : f.rd = 0 := by simp [f, hecall, unpack]
    have hfall4 : v fall = v 1 + 4#64 := by rw [hvfall, TextRow.fall, hv1, ht_len4]
    -- An ECALL has no decoded register operands or destination.
    let sEc : State := ⟨t.pc, fun r => v (Gate.reg r.val), fun _ => 0, [], [], .running⟩
    have hregs_ec : ∀ r : Reg, r ≠ 0 →
        v (40 + r.val) = if (rdB && !moreB) && decide (r.val = 10) then v doneBytes else v (Gate.reg r.val) := by
      intro r hr0
      have hro := hregs_out sEc rfl (by simp [f, hecall, unpack, hvx, State.reg]) (by simp [f, hecall, unpack, hvy, State.reg])
        hvimm hvfall hvtgt hvop (fun lop h => by rw [hf_ec] at h; cases h) r hr0
      rw [hf_rd0, ite_eq_right hr0] at hro
      exact hro
    refine ⟨hecall, ht_len4, ?_⟩
    rcases hsys_cases hf_ec with hEx | hRd | hWr | hMk
    · -- `ABI.callExit` (`93`)
      left
      have hhltT : haltB = true := by simp [haltB, hsysT, hEx]
      have hrdF  : rdB = false := by simp [rdB, hEx, hsysT] <;> decide
      have hwrF  : wrB = false := by simp [wrB, hEx, hsysT] <;> decide
      have htkF  : takeInB = false := by simp [takeInB, hrdF]
      have hpoF  : putOutB = false := by simp [putOutB, hwrF]
      have hmrF  : moreB = false := by simp [hmore_def, htkF, hpoF]
      have hc_eq : (v 73).toNat = (v 34).toNat := by
        rw [h73]; exact (hnoop_m (by simp [hf_ec]) (by simp [hf_ec]) htkF hpoF).1
      refine ⟨hEx, h37_zero (by simp [hrdF, hwrF]), by simp [h80, hhltT, bit],
        by simp [h39, hhltT, bit], by simp [h79, hhltT], hc_eq,
        by simp [h74, htkF], by simp [h75, hpoF], ?_⟩
      intro s hs_run hs_pc hs_regs hs_mem
      have hf_s : FetchedLen s .ecall t.len :=
        hecall ▸ fetchedLen_of_textOf he ht_mem hs_run (hs_pc.trans hv1)
          (hs_mem ▸ rom_eq_of_portRun (v 34).toNat hrun)
      rw [step_exit hf_s (by rw [hs_regs ABI.regA7 (by decide)]; exact hEx),
          hs_regs ABI.regA0 (by decide)]
      rfl
    · -- `ABI.callRead` (`63`)
      right; right; right
      have hrdT : rdB = true := by simp [rdB, hsysT, hRd]
      have ha0_0 : v (Gate.reg 10) = 0#64 := hrd_a0 hrdT
      have hhltF : haltB = false := by simp [haltB, hRd, hsysT] <;> decide
      have hwrF  : wrB = false := by simp [wrB, hRd, hsysT] <;> decide
      have hpoF  : putOutB = false := by simp [putOutB, hwrF]
      refine ⟨hRd, ha0_0, by simp [h80, hhltF, bit], by simp [h39, hhltF, bit],
        by simp [h75, hpoF],
        fun r hr0 hr10 => by
          have hr10v : r.val ≠ 10 := fun h => hr10 (Fin.ext h)
          simpa [hr10v] using hregs_ec r hr0,
        ?_⟩
      have hlt_in_iff : (v 35).ult (v 38) = decide ((v 35).toNat < input.length) := by
        rw [BitVec.ult_eq_decide, hin_len]
      have hwant_iff : wantB = decide ((v 37).toNat < (v (Gate.reg 12)).toNat) :=
        BitVec.ult_eq_decide ..
      by_cases hcond : (v 37).toNat < (v (Gate.reg 12)).toNat ∧ (v 35).toNat < input.length
      · rw [ite_eq_left hcond]
        have htkT : takeInB = true := by
          simp [takeInB, hrdT, hwant_iff, hlt_in_iff, hcond.1, hcond.2]
        obtain ⟨h35_fit, b, hb_in, hb_val⟩ := hin_port htkT
        -- The circuit tests the linked length before it consumes a byte.
        rw [List.getElem?_append_left hcond.2] at hb_in
        have hm_step := hread_m htkT
        rw [hb_val] at hm_step
        have hm_wr8 : SWidth.sb.store (Arx.portMem e.imageByte (memOps.take (v 34).toNat))
            (v (Gate.reg 11) + v 37) (b.toBitVec.setWidth 64) =
            (Arx.portMem e.imageByte (memOps.take (v 34).toNat)).write8 (v (Gate.reg 11) + v 37) b.toBitVec := by
          simp [SWidth.store]
        rw [← h73] at hm_step
        have hdone_1 : (v doneBytes).toNat = (v 37).toNat + 1 := by
          simpa [htkT, hpoF] using hdone_nat
        have hdone_bv1 : v doneBytes = v 37 + 1#64 := by
          simpa [htkT, hpoF, bit] using hdone_bv
        have hmore_iff : moreB = decide ((v 37).toNat + 1 < (v (Gate.reg 12)).toNat ∧ (v 35).toNat + 1 < input.length) := by
          rw [hmore_def]
          simp only [htkT, hpoF, Bool.true_and, Bool.xor_false, BitVec.ult_eq_decide,
            hdone_1, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h35_fit, hin_len]
          by_cases c1 : (v 37).toNat + 1 < (v (Gate.reg 12)).toNat <;>
            by_cases c2 : (v 35).toNat + 1 < input.length <;> simp [c1, c2]
        refine ⟨by simpa [htkT] using h74, ⟨b, hb_in, hm_step.trans hm_wr8⟩, ?_⟩
        by_cases hcont : (v 37).toNat + 1 < (v (Gate.reg 12)).toNat ∧ (v 35).toNat + 1 < input.length
        · have hmrT : moreB = true := hmore_iff.trans (decide_eq_true hcont)
          rw [ite_eq_left hcont]
          have ha0_out := hregs_ec ABI.regA0 (by decide)
          simp only [hrdT, hmrT, Bool.not_true, Bool.and_false, ↓reduceIte] at ha0_out
          exact ⟨by simp [h40, hmrT], by rw [h76, ite_eq_left hmrT, hdone_1],
                 by rw [h76, ite_eq_left hmrT, hdone_bv1], ha0_out.trans ha0_0⟩
        · have hmrF : moreB = false := hmore_iff.trans (decide_eq_false hcont)
          rw [ite_eq_right hcont]
          have ha0_out := hregs_ec ABI.regA0 (by decide)
          simp only [ABI.regA0, hrdT, hmrF, Bool.not_false, Bool.and_true, decide_true, ↓reduceIte] at ha0_out
          have hdone_ofNat : v doneBytes = BitVec.ofNat 64 ((v 37).toNat + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [hdone_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (v doneBytes).isLt; omega)]
          exact ⟨by simp [h40, hmrF, hhltF, hf_ec, hfall4],
                 by simp [h76, hmrF], ha0_out.trans hdone_ofNat⟩
      · rw [ite_eq_right hcond]
        have htkF : takeInB = false := by
          by_cases c1 : (v 37).toNat < (v (Gate.reg 12)).toNat
          · have c2 : ¬ ((v 35).toNat < input.length) := fun h => hcond ⟨c1, h⟩
            simp [takeInB, hwant_iff, hlt_in_iff, c1, c2]
          · simp [takeInB, hwant_iff, c1]
        have hmrF : moreB = false := by simp [hmore_def, htkF, hpoF]
        have hm_eq : Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
            Arx.portMem e.imageByte (memOps.take (v 34).toNat) := by
          rw [h73]; exact (hnoop_m (by simp [hf_ec]) (by simp [hf_ec]) htkF hpoF).2
        have hdone_0 : v doneBytes = v 37 := by simpa [htkF, hpoF, bit] using hdone_bv
        have ha0_out := hregs_ec ABI.regA0 (by decide)
        simp only [ABI.regA0, hrdT, hmrF, Bool.not_false, Bool.and_true, decide_true, ↓reduceIte] at ha0_out
        exact ⟨by simpa [htkF] using h74, hm_eq,
               by simp [h40, hmrF, hhltF, hf_ec, hfall4],
               by simp [h76, hmrF], ha0_out.trans hdone_0⟩
    · -- `ABI.callWrite` (`64`)
      right; right; left
      have hwrT : wrB = true := by simp [wrB, hsysT, hWr]
      have ha0_1 : v (Gate.reg 10) = 1#64 := hwr_a0 hwrT
      have hhltF : haltB = false := by simp [haltB, hWr, hsysT] <;> decide
      have hrdF  : rdB = false := by simp [rdB, hWr, hsysT] <;> decide
      have htkF  : takeInB = false := by simp [takeInB, hrdF]
      have hwant_iff : wantB = decide ((v 37).toNat < (v (Gate.reg 12)).toNat) :=
        BitVec.ult_eq_decide ..
      have hm_unch : Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
          Arx.portMem e.imageByte (memOps.take (v 34).toNat) := by
        rw [h73]
        cases hpo : putOutB
        · exact (hnoop_m (by simp [hf_ec]) (by simp [hf_ec]) htkF hpo).2
        · exact (hwrite_m hpo).1
      refine ⟨hWr, ha0_1, by simp [h80, hhltF, bit], by simp [h39, hhltF, bit],
        by simpa [htkF] using h74, hm_unch,
        fun r hr0 => by simpa [hrdF] using hregs_ec r hr0, ?_⟩
      by_cases hcond : (v 37).toNat < (v (Gate.reg 12)).toNat
      · rw [ite_eq_left hcond]
        have hpoT : putOutB = true := by simp [putOutB, hwrT, hwant_iff, hcond]
        obtain ⟨_, b, hb_out, hb_byte⟩ := hwrite_m hpoT
        have hdone_1 : (v doneBytes).toNat = (v 37).toNat + 1 := by
          simpa [htkF, hpoT] using hdone_nat
        have hdone_bv1 : v doneBytes = v 37 + 1#64 := by
          simpa [htkF, hpoT, bit] using hdone_bv
        have hmore_iff : moreB = decide ((v 37).toNat + 1 < (v (Gate.reg 12)).toNat) := by
          rw [hmore_def]; simp [htkF, hpoT, BitVec.ult_eq_decide, hdone_1]
        refine ⟨by simpa [hpoT] using h75, ⟨b, hb_out, hb_byte⟩, ?_⟩
        by_cases hcont : (v 37).toNat + 1 < (v (Gate.reg 12)).toNat
        · have hmrT : moreB = true := hmore_iff.trans (decide_eq_true hcont)
          rw [ite_eq_left hcont]
          exact ⟨by simp [h40, hmrT], by rw [h76, ite_eq_left hmrT, hdone_1],
                 by rw [h76, ite_eq_left hmrT, hdone_bv1]⟩
        · have hmrF : moreB = false := hmore_iff.trans (decide_eq_false hcont)
          rw [ite_eq_right hcont]
          exact ⟨by omega, by simp [h40, hmrF, hhltF, hf_ec, hfall4], by simp [h76, hmrF]⟩
      · rw [ite_eq_right hcond]
        have hpoF : putOutB = false := by simp [putOutB, hwrT, hwant_iff, hcond]
        have hmrF : moreB = false := by simp [hmore_def, htkF, hpoF]
        exact ⟨by simpa [hpoF] using h75, by simp [h40, hmrF, hhltF, hf_ec, hfall4],
               by simp [h76, hmrF]⟩
    · -- `ABI.callMarker` (`0x100`)
      right; left
      have hhltF : haltB = false := by simp [haltB, hMk, hsysT] <;> decide
      have hrdF  : rdB = false := by simp [rdB, hMk, hsysT] <;> decide
      have hwrF  : wrB = false := by simp [wrB, hMk, hsysT] <;> decide
      have htkF  : takeInB = false := by simp [takeInB, hrdF]
      have hpoF  : putOutB = false := by simp [putOutB, hwrF]
      have hmrF  : moreB = false := by simp [hmore_def, htkF, hpoF]
      have hc_eq : (v 73).toNat = (v 34).toNat := by
        rw [h73]; exact (hnoop_m (by simp [hf_ec]) (by simp [hf_ec]) htkF hpoF).1
      refine ⟨hMk, h37_zero (by simp [hrdF, hwrF]), by simp [h80, hhltF, bit],
        by simp [h39, hhltF, bit], by simp [h76, hmrF], hc_eq,
        by simp [h74, htkF], by simp [h75, hpoF],
        by simp [h40, hmrF, hhltF, hf_ec, hfall4],
        fun r hr0 => by simpa [hrdF] using hregs_ec r hr0, ?_⟩
      intro s hs_run hs_pc hs_regs hs_mem
      have hf_s : FetchedLen s .ecall t.len :=
        hecall ▸ fetchedLen_of_textOf he ht_mem hs_run (hs_pc.trans hv1)
          (hs_mem ▸ rom_eq_of_portRun (v 34).toNat hrun)
      have ha7 : s.reg ABI.regA7 = ABI.callMarker := (hs_regs ABI.regA7 (by decide)).trans hMk
      rw [step_of_fetchedLen hf_s]
      simp only [execLen, semAt, Sem.run, ecallExec, ha7,
        show ABI.callMarker ≠ ABI.callExit by decide, show ABI.callMarker ≠ ABI.callWrite by decide,
        show ABI.callMarker ≠ ABI.callRead by decide, ↓reduceIte, State.nextPc, hs_pc]
      rfl
  · -- `t.ins ≠ .ecall`
    left
    have hf_nec : f.op ≠ .ecall := by
      intro hh; apply hecall; cases hi : t.ins <;> simp [f, unpack, hi] at hh
      case utype u _ _ => cases u <;> simp at hh
      case ecall => rfl
    have hns_ebk : t.ins ≠ .ebreak := by
      intro hh; apply hno_ebk; simp [f, hh, unpack]
    have hsysF : sysB = false := decide_eq_false hf_nec
    have hhltF : haltB = false := by simp [haltB, hsysF]
    have hrdF  : rdB = false := by simp [rdB, hsysF]
    have hwrF  : wrB = false := by simp [wrB, hsysF]
    have htkF  : takeInB = false := by simp [takeInB, hrdF]
    have hpoF  : putOutB = false := by simp [putOutB, hwrF]
    have hmrF  : moreB = false := by simp [hmore_def, htkF, hpoF]
    refine ⟨hecall, h37_zero (by simp [hrdF, hwrF]),
      by simp [h39, hhltF, bit], by simp [h80, hhltF, bit], by simp [h76, hmrF],
      by simp [h74, htkF], by simp [h75, hpoF], ?_⟩
    intro s hs_run hs_pc hs_regs hs_mem
    have hf_s : FetchedLen s t.ins t.len :=
      fetchedLen_of_textOf he ht_mem hs_run (hs_pc.trans hv1)
        (hs_mem ▸ rom_eq_of_portRun (v 34).toNat hrun)
    obtain ⟨hst_run, hst_in, hst_out, hst_pc, hst_regs, hst_mem⟩ :=
      step_non_system hf_s (hs_pc.trans hv1 ▸ ht_props.1) ht_props.2.2.1 ⟨hecall, hns_ebk⟩
    have hx_s : v x = s.reg f.rs1 := by
      change v x = s.reg f.rs1; rw [hvx]; change (if f.rs1 = 0 then 0#64 else v (Gate.reg f.rs1.val)) = _; by_cases h0 : f.rs1 = 0
      · rw [h0]; rfl
      · simp [h0, hs_regs f.rs1 h0]
    have hy_s : v y = s.reg f.rs2 := by
      change v y = s.reg f.rs2; rw [hvy]; change (if f.rs2 = 0 then 0#64 else v (Gate.reg f.rs2.val)) = _; by_cases h0 : f.rs2 = 0
      · rw [h0]; rfl
      · simp [h0, hs_regs f.rs2 h0]
    have hld_s : ∀ lop, f.op = .load lop → lop.ext (v raw) = lop.load s.mem (v x + f.imm) := by
      intro lop hlop
      rw [hs_mem, ← hvaddr]
      exact (hld_m lop hlop).1
    refine ⟨hst_run, ?_, ?_, ?_, hst_in, hst_out⟩
    · rw [hst_pc, h40]
      simp only [hmrF, hhltF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases hi : t.ins <;> simp [f, instrNextPc, unpack, hi, hvaddr, hx_s, hy_s, hvfall, hvtgt, TextRow.fall, TextRow.target, hs_pc, hv1]
      case utype u _ _ => cases u <;> simp
    · intro r hr0
      rw [hst_regs r, hregs_out s (hs_pc.trans hv1) hx_s hy_s hvimm hvfall hvtgt hvop hld_s r hr0]
      have hreg := hs_regs r hr0
      simp [hrdF, hr0, hreg, f]
    · rw [hst_mem, h73]
      cases hi : t.ins
      case store sw rs1 rs2 im =>
        have hsw : f.op = .store sw := by simp [f, hi, unpack]
        rw [(hst_m sw hsw), hs_mem, hvaddr, hx_s, hy_s]
        simp [f, hi, unpack]
      case load lop rd rs1 im =>
        have hlop : f.op = .load lop := by simp [f, hi, unpack]
        rw [(hld_m lop hlop).2, hs_mem]
      all_goals
        have hn : (v g3.clock).toNat = (v 34).toNat ∧ _ :=
          hnoop_m (by simp [f, hi, unpack]; try (split <;> simp)) (by simp [f, hi, unpack]; try (split <;> simp)) htkF hpoF
        rw [hn.2, hs_mem]

#assert_std_axioms r_step_sound
end RvLift.Cfg

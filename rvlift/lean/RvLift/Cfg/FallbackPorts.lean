-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.RegionSound

namespace RvLift.Cfg

open RvLift RvLift.Isa Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# Port constraints of the universal RV64IMC region

Split the state transformer at the text lookup, syscall flags, memory
access and output selection. The bind equations preserve the original
circuit and its port order. Each phase preserves the rows already emitted.
-/

def fbPhase1 :
    Build (Array Wire × Array Wire × Array Wire × Wire × Wire × Wire × Wire × Wire × Wire × Wire) := do
  Gate.start
  let mut fields := #[]
  for j in [1:7] do
    let w ← Gate.fresh fun f => f.text[j]!
    fields := fields.push w
  modify fun g => {g with text := g.text.push ([Gate.en, Gate.en, 1] ++ fields.toList)}
  let ms ← Gate.masks fields[0]! 6
  let dst ← Gate.masks fields[1]! 5
  let x ← Gate.pickReg fields[2]!
  let y ← Gate.pickReg fields[3]!
  let imm := fields[4]!
  let fall ← Gate.add 1 fields[5]!
  let target ← Gate.add 1 imm
  let addr ← Gate.add x imm
  let operand ← Gate.add y imm
  return (fields, ms, dst, x, y, imm, fall, target, addr, operand)

def fbPhase2 (ms : Array Wire) :
    Build (Wire × Wire × Wire × Wire × Wire × Wire × Wire × Wire × Wire × Wire) := do
  let sys ← Gate.oneOf ms [.ecall]
  Gate.same (← Gate.oneOf ms [.ebreak]) Gate.zero
  let halt ← Gate.band sys (← Gate.eqC (Gate.reg 17) ABI.callExit)
  let rd ← Gate.band sys (← Gate.eqC (Gate.reg 17) ABI.callRead)
  let wr ← Gate.band sys (← Gate.eqC (Gate.reg 17) ABI.callWrite)
  let mark ← Gate.band sys (← Gate.eqC (Gate.reg 17) ABI.callMarker)
  Gate.same sys (← Gate.bx (← Gate.bx halt mark) (← Gate.bx rd wr))
  Gate.same (← Gate.gated rd (Gate.reg 10)) Gate.zero
  Gate.same (← Gate.gated wr (Gate.reg 10)) wr
  Gate.same (← Gate.gated (← Gate.inv (← Gate.bx rd wr)) 37) Gate.zero
  let want ← Gate.lt 37 (Gate.reg 12)
  let takeIn ← Gate.band rd (← Gate.band want (← Gate.lt 35 38))
  let putOut ← Gate.band wr want
  let io ← Gate.bx takeIn putOut
  let doneBytes ← Gate.add 37 io true
  let remaining ← Gate.lt doneBytes (Gate.reg 12)
  let moreIn ← Gate.band takeIn (← Gate.lt (← Gate.add 35 takeIn true) 38)
  let more ← Gate.band remaining (← Gate.bx moreIn putOut)
  let byte ← Gate.fresh fun f => (f.input[(f.atW 35).toNat]?.getD 0).toBitVec.setWidth 64
  modify fun g => {g with ins := g.ins.push [takeIn, 35, byte]}
  return (halt, rd, wr, mark, takeIn, putOut, io, doneBytes, more, byte)

def fbPhase3 (ms : Array Wire) (takeIn putOut io addr byte y : Wire) :
    Build (Wire × Wire) := do
  let mut load := putOut
  let mut store := takeIn
  let mut width ← Gate.gated io (← Gate.lit 255)
  for o in ops do
    match o with
    | .load l =>
      load ← Gate.bx load (← Gate.mask ms[o.tag]! 1)
      width ← Gate.bx width (← Gate.mask ms[o.tag]! (widthMask l.width.bytes))
    | .store s =>
      store ← Gate.bx store (← Gate.mask ms[o.tag]! 1)
      width ← Gate.bx width (← Gate.mask ms[o.tag]! (widthMask s.bytes))
    | _ => pure ()
  let ptr ← Gate.mux io (← Gate.add (Gate.reg 11) 37) addr
  let raw ← Gate.access (← Gate.bx load store) store ptr width (← Gate.mux takeIn byte y)
  let out ← Gate.mask raw 255
  modify fun g => {g with outs := g.outs.push [putOut, 36, out]}
  Gate.act fun f => if f.atW putOut == 0 then f else
    {f with output := f.output.push (f.atW out).toNat.toUInt8}
  return (raw, out)

def fbPhase4 (ms dst : Array Wire)
    (x y imm fall target addr operand raw halt rd doneBytes more takeIn putOut : Wire) :
    Build Unit := do
  let signed ← Gate.oneOf ms [.m .div, .m .rem, .mw .divw, .mw .remw]
  let narrow ← Gate.oneOf ms [.mw .divw, .mw .remw, .mw .divuw, .mw .remuw]
  let rem ← Gate.oneOf ms [.m .rem, .m .remu, .mw .remw, .mw .remuw]
  let divResult ← Gate.divide x y signed narrow rem
  let mut taken ← Gate.oneOf ms [.jal]
  let mut result := Gate.zero
  for o in ops do
    let m := ms[o.tag]!
    match o with
    | .branch b => taken ← Gate.bx taken (← Gate.band m (← Gate.branch b x y))
    | .store _ | .fence | .ecall | .ebreak => pure ()
    | _ =>
      let v ← match o with
        | .load l => Gate.ext l raw
        | .jal | .jalr => pure fall
        | .lui => pure imm
        | .auipc => pure target
        | .m .div | .m .divu | .m .rem | .m .remu
        | .mw .divw | .mw .divuw | .mw .remw | .mw .remuw => pure divResult
        | _ => Gate.alu o x operand
      result ← Gate.bx result (← Gate.band m v)
  let basePc ← Gate.mux taken target fall
  let jumpPc ← Gate.mux (← Gate.oneOf ms [.jalr]) (← Gate.mask addr (~~~1)) basePc
  let next ← Gate.mux (← Gate.bx more halt) 1 jumpPc
  let mut xs := Gate.regs
  for i in [1:32] do
    let v ← Gate.bx (Gate.reg i) (← Gate.band dst[i]! (← Gate.bx result (Gate.reg i)))
    xs := xs.set! i v
  let finishRead ← Gate.band rd (← Gate.inv more)
  xs := xs.set! 10 (← Gate.mux finishRead doneBytes xs[10]!)
  Gate.finish next xs halt (← Gate.gated halt (Gate.reg 10)) (← Gate.gated more doneBytes) takeIn putOut

theorem fallback_eq_phases :
    Gate.fallback = (do
      let (fields, ms, dst, x, y, imm, fall, target, addr, operand) ← fbPhase1
      let (halt, rd, wr, mark, takeIn, putOut, io, doneBytes, more, byte) ← fbPhase2 ms
      let (raw, _) ← fbPhase3 ms takeIn putOut io addr byte y
      fbPhase4 ms dst x y imm fall target addr operand raw halt rd doneBytes more takeIn putOut) := by
  unfold Gate.fallback fbPhase1 fbPhase2 fbPhase3 fbPhase4
  dsimp only
  simp only [bind_assoc, pure_bind]
  rfl

set_option maxHeartbeats 1100000 in
theorem fbPhase1_spec (book : CfgBook) :
    let p := fbPhase1.run {}
    NetSub {} p.2 ∧
    p.2.clock = 34 ∧ p.2.rom = #[] ∧ p.2.mem = #[] ∧ p.2.ins = #[] ∧ p.2.outs = #[] ∧
    ∀ (v : Nat → Word),
      p.2.circuit.Sat [] v → v Gate.en = 1#64 →
      TextPortsOk book v p.2.text.toList →
      let (_, ms, dst, x, y, imm, fall, target, addr, operand) := p.1
      WireEnv v ∧
      ∃ t ∈ book.text,
        let f := unpack t.ins
        v 1 = t.pc ∧
        (∀ j < 64, v ms[j]! = if f.op.tag = j then BitVec.allOnes 64 else 0#64) ∧
        (∀ j < 32, v dst[j]! = if f.rd.val = j then BitVec.allOnes 64 else 0#64) ∧
        v x = (if f.rs1 = 0 then 0#64 else v (Gate.reg f.rs1.val)) ∧
        v y = (if f.rs2 = 0 then 0#64 else v (Gate.reg f.rs2.val)) ∧
        v imm = f.imm ∧
        v fall = t.fall ∧
        v target = t.target ∧
        v addr = v x + f.imm ∧
        v operand = v y + f.imm := by
  unfold fbPhase1
  dsimp only
  have hr6 : ([1:7] : Std.Legacy.Range).size = 6 := rfl
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hr6]
  have h6list : List.range' 1 6 = [1, 2, 3, 4, 5, 6] := rfl
  rw [h6list]
  obtain ⟨hs0, hv0⟩ := start_spec
  rcases h0 : Gate.start.run {} with ⟨_, g0⟩; rw [h0] at hs0 hv0
  rw [Build.run_bind, h0]; dsimp only
  -- Unroll the 6 `fresh` allocations explicitly
  simp only [List.forIn_cons, List.forIn_nil, bind_pure]
  obtain ⟨hf1, _, _⟩ := fresh_sub (fun f => f.text[1]!) g0
  rcases k1 : (Gate.fresh (fun f => f.text[1]!)).run g0 with ⟨w1, a1⟩; rw [k1] at hf1
  obtain ⟨hf2, _, _⟩ := fresh_sub (fun f => f.text[2]!) a1
  rcases k2 : (Gate.fresh (fun f => f.text[2]!)).run a1 with ⟨w2, a2⟩; rw [k2] at hf2
  obtain ⟨hf3, _, _⟩ := fresh_sub (fun f => f.text[3]!) a2
  rcases k3 : (Gate.fresh (fun f => f.text[3]!)).run a2 with ⟨w3, a3⟩; rw [k3] at hf3
  obtain ⟨hf4, _, _⟩ := fresh_sub (fun f => f.text[4]!) a3
  rcases k4 : (Gate.fresh (fun f => f.text[4]!)).run a3 with ⟨w4, a4⟩; rw [k4] at hf4
  obtain ⟨hf5, _, _⟩ := fresh_sub (fun f => f.text[5]!) a4
  rcases k5 : (Gate.fresh (fun f => f.text[5]!)).run a4 with ⟨w5, a5⟩; rw [k5] at hf5
  obtain ⟨hf6, _, _⟩ := fresh_sub (fun f => f.text[6]!) a5
  rcases k6 : (Gate.fresh (fun f => f.text[6]!)).run a5 with ⟨w6, a6⟩; rw [k6] at hf6
  simp only [Build.run_pure, Build.run_bind, Build.run_modify, Build.run_map, k1,k2,k3,k4,k5,k6]
  have eqarr : ((((((#[] : Array Wire).push w1).push w2).push w3).push w4).push w5).push w6 = #[w1,w2,w3,w4,w5,w6] := rfl
  rw [eqarr]
  let a7 : Net := {a6 with text := a6.text.push [Gate.en, Gate.en, 1, w1, w2, w3, w4, w5, w6]}
  have hs_tx : NetSub a6 a7 :=
    ⟨fun _ h => h, fun _ h => h, ⟨[[Gate.en, Gate.en, 1, w1, w2, w3, w4, w5, w6]], by simp [a7, Array.toList_push]⟩,
     List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  obtain ⟨hs_ms, _, hv_ms⟩ := masks_spec w1 6 (by decide) a7
  rcases m1 : (Gate.masks w1 6).run a7 with ⟨ms, b1⟩; rw [m1] at hs_ms hv_ms
  erw [m1]
  obtain ⟨hs_dst, _, hv_dst⟩ := masks_spec w2 5 (by decide) b1
  rcases m2 : (Gate.masks w2 5).run b1 with ⟨dst, b2⟩; rw [m2] at hs_dst hv_dst
  erw [m2]
  obtain ⟨hs_x, hv_x⟩ := pickReg_spec w3 b2
  rcases m3 : (Gate.pickReg w3).run b2 with ⟨x, b3⟩; rw [m3] at hs_x hv_x
  erw [m3]
  obtain ⟨hs_y, hv_y⟩ := pickReg_spec w4 b3
  rcases m4 : (Gate.pickReg w4).run b3 with ⟨y, b4⟩; rw [m4] at hs_y hv_y
  erw [m4]
  obtain ⟨hs_fl, hv_fl⟩ := add_spec 1 w6 b4
  rcases m5 : (Gate.add 1 w6 false).run b4 with ⟨fall, b5⟩; rw [m5] at hs_fl hv_fl
  erw [m5]
  obtain ⟨hs_tg, hv_tg⟩ := add_spec 1 w5 b5
  rcases m6 : (Gate.add 1 w5 false).run b5 with ⟨target, b6⟩; rw [m6] at hs_tg hv_tg
  erw [m6]
  obtain ⟨hs_ad, hv_ad⟩ := add_spec x w5 b6
  rcases m7 : (Gate.add x w5 false).run b6 with ⟨addr, b7⟩; rw [m7] at hs_ad hv_ad
  erw [m7]
  obtain ⟨hs_op, hv_op⟩ := add_spec y w5 b7
  rcases m8 : (Gate.add y w5 false).run b7 with ⟨operand, b8⟩; rw [m8] at hs_op hv_op
  erw [m8]
  have hPre6 : PureSub {} a6 :=
    hs0.trans (hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans hf6)))))
  have hPost7 : PureSub a7 b8 :=
    hs_ms.trans (hs_dst.trans (hs_x.trans (hs_y.trans (hs_fl.trans (hs_tg.trans (hs_ad.trans hs_op))))))
  refine ⟨hPre6.toNetSub.trans (hs_tx.trans hPost7.toNetSub),
    hPost7.clock_eq.trans hPre6.clock_eq,
    hPost7.rom_eq.trans hPre6.rom_eq,
    hPost7.mem_eq.trans hPre6.mem_eq,
    hPost7.ins_eq.trans hPre6.ins_eq,
    hPost7.outs_eq.trans hPre6.outs_eq,
    fun v hsat hen hText => ?_⟩
  have sb7 := hs_op.sat hsat; have sb6 := hs_ad.sat sb7; have sb5 := hs_tg.sat sb6
  have sb4 := hs_fl.sat sb5;  have sb3 := hs_y.sat sb4;  have sb2 := hs_x.sat sb3
  have sb1 := hs_dst.sat sb2; have sa7 := hs_ms.sat sb1; have sa6 := hs_tx.sat sa7
  have sg0 := (hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans hf6))))).sat sa6
  have henv : WireEnv v := hv0 v sg0 hen
  have htx_in : [Gate.en, Gate.en, 1, w1, w2, w3, w4, w5, w6] ∈ b8.text.toList := by
    rw [hPost7.text_eq]; simp [a7, Array.toList_push]
  have hen_nz : v Gate.en ≠ 0#64 := by rw [hen]; decide
  obtain ⟨t, ht_mem, _, hwords⟩ := hText [Gate.en, Gate.en, 1, w1, w2, w3, w4, w5, w6] htx_in hen_nz
  let f := unpack t.ins
  have hw_idx : ∀ k < 7, #[v 1, v w1, v w2, v w3, v w4, v w5, v w6][k]! = t.words[k]! :=
    fun k _ => congrArg (fun arr => arr[k]!) hwords
  have hv1  : v 1  = t.pc := hw_idx 0 (by decide)
  have hvw1 : v w1 = BitVec.ofNat 64 f.op.tag := hw_idx 1 (by decide)
  have hvw2 : v w2 = BitVec.ofNat 64 f.rd.val := hw_idx 2 (by decide)
  have hvw3 : v w3 = BitVec.ofNat 64 f.rs1.val := hw_idx 3 (by decide)
  have hvw4 : v w4 = BitVec.ofNat 64 f.rs2.val := hw_idx 4 (by decide)
  have hvw5 : v w5 = f.imm := hw_idx 5 (by decide)
  have hvw6 : v w6 = t.len := hw_idx 6 (by decide)
  have htag_mod : (v w1).toNat % 64 = f.op.tag := by
    rw [hvw1, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ ⟨2 ^ 58, by decide⟩,
        Nat.mod_eq_of_lt (tag_lt_64 (unpack_op_mem t.ins))]
  have hrd_mod : (v w2).toNat % 32 = f.rd.val := by
    rw [hvw2, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ ⟨2 ^ 59, by decide⟩,
        Nat.mod_eq_of_lt f.rd.isLt]
  refine ⟨henv, t, ht_mem, hv1,
    fun j hj => by simpa [htag_mod] using hv_ms v sb1 henv j hj,
    fun j hj => by simpa [hrd_mod] using hv_dst v sb2 henv j hj,
    hv_x v f.rs1 sb3 henv hvw3,
    hv_y v f.rs2 sb4 henv hvw4,
    hvw5,
    by rw [hv_fl v sb5, hv1, hvw6]; rfl,
    by rw [hv_tg v sb6, hv1, hvw5]; rfl,
    by rw [hv_ad v sb7, hvw5],
    by rw [hv_op v hsat, hvw5]⟩

theorem fbPhase2_spec (ms : Array Wire) (g : Net) :
    let p := (fbPhase2 ms).run g
    NetSub g p.2 ∧
    p.2.clock = g.clock ∧ p.2.text = g.text ∧ p.2.rom = g.rom ∧ p.2.mem = g.mem ∧ p.2.outs = g.outs ∧
    ∀ (input : List UInt8) (v : Nat → Word) (curOp : Op),
      p.2.circuit.Sat [] v → WireEnv v →
      InPortsOk input v p.2.ins.toList →
      curOp ∈ ops →
      (∀ j < 64, v ms[j]! = if curOp.tag = j then BitVec.allOnes 64 else 0#64) →
      let (halt, rd, wr, mark, takeIn, putOut, io, doneBytes, more, byte) := p.1
      let sysB  := decide (curOp = .ecall)
      let haltB := sysB && (v (Gate.reg 17) == ABI.callExit)
      let rdB   := sysB && (v (Gate.reg 17) == ABI.callRead)
      let wrB   := sysB && (v (Gate.reg 17) == ABI.callWrite)
      let markB := sysB && (v (Gate.reg 17) == ABI.callMarker)
      let wantB := (v 37).ult (v (Gate.reg 12))
      let takeInB := rdB && (wantB && (v 35).ult (v 38))
      let putOutB := wrB && wantB
      let ioB := takeInB ^^ putOutB
      curOp ≠ .ebreak ∧
      (curOp = .ecall →
        v (Gate.reg 17) = ABI.callExit ∨
        v (Gate.reg 17) = ABI.callRead ∨
        v (Gate.reg 17) = ABI.callWrite ∨
        v (Gate.reg 17) = ABI.callMarker) ∧
      (rdB = true → v (Gate.reg 10) = 0#64) ∧
      (wrB = true → v (Gate.reg 10) = 1#64) ∧
      ((rdB ^^ wrB) = false → v 37 = 0#64) ∧
      v halt = bit haltB ∧ v rd = bit rdB ∧ v wr = bit wrB ∧ v mark = bit markB ∧
      v takeIn = bit takeInB ∧ v putOut = bit putOutB ∧ v io = bit ioB ∧
      (v doneBytes).toNat = (v 37).toNat + (if ioB then 1 else 0) ∧
      v doneBytes = v 37 + bit ioB ∧
      (∃ moreB : Bool,
        v more = bit moreB ∧
        moreB = ((v doneBytes).ult (v (Gate.reg 12)) &&
          ((takeInB && (BitVec.ofNat 64 ((v 35).toNat + (if takeInB then 1 else 0))).ult (v 38)) ^^ putOutB))) ∧
      (takeInB = true → (v 35).toNat + 1 < 2 ^ 64 ∧
        ∃ b : UInt8, input[(v 35).toNat]? = some b ∧ v byte = b.toBitVec.setWidth 64) := by
  unfold fbPhase2
  obtain ⟨hs1, hv1⟩ := oneOf_spec ms [.ecall] (by simp [ops]) (by decide) g
  rcases h1 : (Gate.oneOf ms [.ecall]).run g with ⟨sys, g1⟩; rw [h1] at hs1 hv1; rw [Build.run_bind, h1]; dsimp only
  obtain ⟨hs2, hv2⟩ := oneOf_spec ms [.ebreak] (by simp [ops]) (by decide) g1
  rcases h2 : (Gate.oneOf ms [.ebreak]).run g1 with ⟨ebk, g2⟩; rw [h2] at hs2 hv2; rw [Build.run_bind, h2]; dsimp only
  obtain ⟨hs3, hv3⟩ := same_spec ebk Gate.zero g2
  rcases h3 : (Gate.same ebk Gate.zero).run g2 with ⟨_, g3⟩; rw [h3] at hs3 hv3; rw [Build.run_bind, h3]; dsimp only
  obtain ⟨hs4, hv4⟩ := eqC_spec (Gate.reg 17) ABI.callExit g3
  rcases h4 : (Gate.eqC (Gate.reg 17) ABI.callExit).run g3 with ⟨cEx, g4⟩; rw [h4] at hs4 hv4; rw [Build.run_bind, h4]; dsimp only
  obtain ⟨hs5, hv5⟩ := band_spec sys cEx g4
  rcases h5 : (Gate.band sys cEx).run g4 with ⟨halt, g5⟩; rw [h5] at hs5 hv5; rw [Build.run_bind, h5]; dsimp only
  obtain ⟨hs6, hv6⟩ := eqC_spec (Gate.reg 17) ABI.callRead g5
  rcases h6 : (Gate.eqC (Gate.reg 17) ABI.callRead).run g5 with ⟨cRd, g6⟩; rw [h6] at hs6 hv6; rw [Build.run_bind, h6]; dsimp only
  obtain ⟨hs7, hv7⟩ := band_spec sys cRd g6
  rcases h7 : (Gate.band sys cRd).run g6 with ⟨rd, g7⟩; rw [h7] at hs7 hv7; rw [Build.run_bind, h7]; dsimp only
  obtain ⟨hs8, hv8⟩ := eqC_spec (Gate.reg 17) ABI.callWrite g7
  rcases h8 : (Gate.eqC (Gate.reg 17) ABI.callWrite).run g7 with ⟨cWr, g8⟩; rw [h8] at hs8 hv8; rw [Build.run_bind, h8]; dsimp only
  obtain ⟨hs9, hv9⟩ := band_spec sys cWr g8
  rcases h9 : (Gate.band sys cWr).run g8 with ⟨wr, g9⟩; rw [h9] at hs9 hv9; rw [Build.run_bind, h9]; dsimp only
  obtain ⟨hs10, hv10⟩ := eqC_spec (Gate.reg 17) ABI.callMarker g9
  rcases h10 : (Gate.eqC (Gate.reg 17) ABI.callMarker).run g9 with ⟨cMk, g10⟩; rw [h10] at hs10 hv10; rw [Build.run_bind, h10]; dsimp only
  obtain ⟨hs11, hv11⟩ := band_spec sys cMk g10
  rcases h11 : (Gate.band sys cMk).run g10 with ⟨mark, g11⟩; rw [h11] at hs11 hv11; rw [Build.run_bind, h11]; dsimp only
  obtain ⟨hs12, hv12⟩ := bx_spec halt mark g11
  rcases h12 : (Gate.bx halt mark).run g11 with ⟨hmW, g12⟩; rw [h12] at hs12 hv12; rw [Build.run_bind, h12]; dsimp only
  obtain ⟨hs13, hv13⟩ := bx_spec rd wr g12
  rcases h13 : (Gate.bx rd wr).run g12 with ⟨rwW, g13⟩; rw [h13] at hs13 hv13; rw [Build.run_bind, h13]; dsimp only
  obtain ⟨hs14, hv14⟩ := bx_spec hmW rwW g13
  rcases h14 : (Gate.bx hmW rwW).run g13 with ⟨allSys, g14⟩; rw [h14] at hs14 hv14; rw [Build.run_bind, h14]; dsimp only
  obtain ⟨hs15, hv15⟩ := same_spec sys allSys g14
  rcases h15 : (Gate.same sys allSys).run g14 with ⟨_, g15⟩; rw [h15] at hs15 hv15; rw [Build.run_bind, h15]; dsimp only
  obtain ⟨hs16, hv16⟩ := gated_spec rd (Gate.reg 10) g15
  rcases h16 : (Gate.gated rd (Gate.reg 10)).run g15 with ⟨grd10, g16⟩; rw [h16] at hs16 hv16; rw [Build.run_bind, h16]; dsimp only
  obtain ⟨hs17, hv17⟩ := same_spec grd10 Gate.zero g16
  rcases h17 : (Gate.same grd10 Gate.zero).run g16 with ⟨_, g17⟩; rw [h17] at hs17 hv17; rw [Build.run_bind, h17]; dsimp only
  obtain ⟨hs18, hv18⟩ := gated_spec wr (Gate.reg 10) g17
  rcases h18 : (Gate.gated wr (Gate.reg 10)).run g17 with ⟨gwr10, g18⟩; rw [h18] at hs18 hv18; rw [Build.run_bind, h18]; dsimp only
  obtain ⟨hs19, hv19⟩ := same_spec gwr10 wr g18
  rcases h19 : (Gate.same gwr10 wr).run g18 with ⟨_, g19⟩; rw [h19] at hs19 hv19; rw [Build.run_bind, h19]; dsimp only
  obtain ⟨hs20, hv20⟩ := bx_spec rd wr g19
  rcases h20 : (Gate.bx rd wr).run g19 with ⟨rwW2, g20⟩; rw [h20] at hs20 hv20; rw [Build.run_bind, h20]; dsimp only
  obtain ⟨hs21, hv21⟩ := inv_spec rwW2 g20
  rcases h21 : (Gate.inv rwW2).run g20 with ⟨irwW, g21⟩; rw [h21] at hs21 hv21; rw [Build.run_bind, h21]; dsimp only
  obtain ⟨hs22, hv22⟩ := gated_spec irwW 37 g21
  rcases h22 : (Gate.gated irwW 37).run g21 with ⟨g37W, g22⟩; rw [h22] at hs22 hv22; rw [Build.run_bind, h22]; dsimp only
  obtain ⟨hs23, hv23⟩ := same_spec g37W Gate.zero g22
  rcases h23 : (Gate.same g37W Gate.zero).run g22 with ⟨_, g23⟩; rw [h23] at hs23 hv23; rw [Build.run_bind, h23]; dsimp only
  obtain ⟨hs24, hv24⟩ := lt_spec 37 (Gate.reg 12) false g23
  rcases h24 : (Gate.lt 37 (Gate.reg 12) false).run g23 with ⟨want, g24⟩; rw [h24] at hs24 hv24; rw [Build.run_bind, h24]; dsimp only
  obtain ⟨hs25, hv25⟩ := lt_spec 35 38 false g24
  rcases h25 : (Gate.lt 35 38 false).run g24 with ⟨inLt, g25⟩; rw [h25] at hs25 hv25; rw [Build.run_bind, h25]; dsimp only
  obtain ⟨hs26, hv26⟩ := band_spec want inLt g25
  rcases h26 : (Gate.band want inLt).run g25 with ⟨wIn, g26⟩; rw [h26] at hs26 hv26; rw [Build.run_bind, h26]; dsimp only
  obtain ⟨hs27, hv27⟩ := band_spec rd wIn g26
  rcases h27 : (Gate.band rd wIn).run g26 with ⟨takeIn, g27⟩; rw [h27] at hs27 hv27; rw [Build.run_bind, h27]; dsimp only
  obtain ⟨hs28, hv28⟩ := band_spec wr want g27
  rcases h28 : (Gate.band wr want).run g27 with ⟨putOut, g28⟩; rw [h28] at hs28 hv28; rw [Build.run_bind, h28]; dsimp only
  obtain ⟨hs29, hv29⟩ := bx_spec takeIn putOut g28
  rcases h29 : (Gate.bx takeIn putOut).run g28 with ⟨io, g29⟩; rw [h29] at hs29 hv29; rw [Build.run_bind, h29]; dsimp only
  obtain ⟨hs30, hv30⟩ := add_checked_spec 37 io g29
  rcases h30 : (Gate.add 37 io true).run g29 with ⟨doneBytes, g30⟩; rw [h30] at hs30 hv30; rw [Build.run_bind, h30]; dsimp only
  obtain ⟨hs31, hv31⟩ := lt_spec doneBytes (Gate.reg 12) false g30
  rcases h31 : (Gate.lt doneBytes (Gate.reg 12) false).run g30 with ⟨remaining, g31⟩; rw [h31] at hs31 hv31; rw [Build.run_bind, h31]; dsimp only
  obtain ⟨hs32, hv32⟩ := add_checked_spec 35 takeIn g31
  rcases h32 : (Gate.add 35 takeIn true).run g31 with ⟨nextIn, g32⟩; rw [h32] at hs32 hv32; rw [Build.run_bind, h32]; dsimp only
  obtain ⟨hs33, hv33⟩ := lt_spec nextIn 38 false g32
  rcases h33 : (Gate.lt nextIn 38 false).run g32 with ⟨ltNextIn, g33⟩; rw [h33] at hs33 hv33; rw [Build.run_bind, h33]; dsimp only
  obtain ⟨hs34, hv34⟩ := band_spec takeIn ltNextIn g33
  rcases h34 : (Gate.band takeIn ltNextIn).run g33 with ⟨moreIn, g34⟩; rw [h34] at hs34 hv34; rw [Build.run_bind, h34]; dsimp only
  obtain ⟨hs35, hv35⟩ := bx_spec moreIn putOut g34
  rcases h35 : (Gate.bx moreIn putOut).run g34 with ⟨mOrOut, g35⟩; rw [h35] at hs35 hv35; rw [Build.run_bind, h35]; dsimp only
  obtain ⟨hs36, hv36⟩ := band_spec remaining mOrOut g35
  rcases h36 : (Gate.band remaining mOrOut).run g35 with ⟨more, g36⟩; rw [h36] at hs36 hv36; rw [Build.run_bind, h36]; dsimp only
  obtain ⟨hs37, _, _⟩ := fresh_sub (fun f => (f.input[(f.atW 35).toNat]?.getD 0).toBitVec.setWidth 64) g36
  rcases h37 : (Gate.fresh _).run g36 with ⟨byte, g37⟩; rw [h37] at hs37
  rw [Build.run_bind, h37]; simp only [Build.run_bind, Build.run_modify, Build.run_pure]
  let g38 : Net := {g37 with ins := g37.ins.push [takeIn, 35, byte]}
  have hs38 : NetSub g37 g38 :=
    ⟨fun _ h => h, fun _ h => h, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
     ⟨[[takeIn, 35, byte]], by simp [g38, Array.toList_push]⟩, List.prefix_refl _⟩
  have hPure37 : PureSub g g37 :=
    hs1.trans <| hs2.trans <| hs3.trans <| hs4.trans <| hs5.trans <| hs6.trans <| hs7.trans <|
    hs8.trans <| hs9.trans <| hs10.trans <| hs11.trans <| hs12.trans <| hs13.trans <| hs14.trans <|
    hs15.trans <| hs16.trans <| hs17.trans <| hs18.trans <| hs19.trans <| hs20.trans <| hs21.trans <|
    hs22.trans <| hs23.trans <| hs24.trans <| hs25.trans <| hs26.trans <| hs27.trans <| hs28.trans <|
    hs29.trans <| hs30.trans <| hs31.trans <| hs32.trans <| hs33.trans <| hs34.trans <| hs35.trans <|
    hs36.trans hs37
  refine ⟨hPure37.toNetSub.trans hs38, hPure37.clock_eq, hPure37.text_eq, hPure37.rom_eq,
    hPure37.mem_eq, hPure37.outs_eq,
    fun input v curOp hsat henv hIn hcur hms => ?_⟩
  have s37 := hs38.sat hsat; have s36 := hs37.sat s37; have s35 := hs36.sat s36
  have s34 := hs35.sat s35;  have s33 := hs34.sat s34; have s32 := hs33.sat s33
  have s31 := hs32.sat s32;  have s30 := hs31.sat s31; have s29 := hs30.sat s30
  have s28 := hs29.sat s29;  have s27 := hs28.sat s28; have s26 := hs27.sat s27
  have s25 := hs26.sat s26;  have s24 := hs25.sat s25; have s23 := hs24.sat s24
  have s22 := hs23.sat s23;  have s21 := hs22.sat s22; have s20 := hs21.sat s21
  have s19 := hs20.sat s20;  have s18 := hs19.sat s19; have s17 := hs18.sat s18
  have s16 := hs17.sat s17;  have s15 := hs16.sat s16; have s14 := hs15.sat s15
  have s13 := hs14.sat s14;  have s12 := hs13.sat s13; have s11 := hs12.sat s12
  have s10 := hs11.sat s11;  have s9  := hs10.sat s10; have s8  := hs9.sat s9
  have s7  := hs8.sat s8;    have s6  := hs7.sat s7;   have s5  := hs6.sat s6
  have s4  := hs5.sat s5;    have s3  := hs4.sat s4;   have s2  := hs3.sat s3
  have s1  := hs2.sat s2
  have bit_and_bit : ∀ b1 b2 : Bool, bit b1 &&& bit b2 = bit (b1 && b2) := by
    intro b1 b2; cases b1 <;> cases b2 <;> rfl
  have bit_xor_bit : ∀ b1 b2 : Bool, bit b1 ^^^ bit b2 = bit (b1 ^^ b2) := by
    intro b1 b2; cases b1 <;> cases b2 <;> rfl
  let sysB  := decide (curOp = .ecall)
  let haltB := sysB && (v (Gate.reg 17) == ABI.callExit)
  let rdB   := sysB && (v (Gate.reg 17) == ABI.callRead)
  let wrB   := sysB && (v (Gate.reg 17) == ABI.callWrite)
  let markB := sysB && (v (Gate.reg 17) == ABI.callMarker)
  let wantB := (v 37).ult (v (Gate.reg 12))
  let takeInB := rdB && (wantB && (v 35).ult (v 38))
  let putOutB := wrB && wantB
  let ioB := takeInB ^^ putOutB
  have hv_sys : v sys = bit sysB := by simpa [sysB] using hv1 v curOp s1 henv hcur hms
  have hno_ebk : curOp ≠ .ebreak := by
    intro hebk
    have h1 := hv2 v curOp s2 henv hcur hms
    have h0 := (hv3 v s3).trans henv.zero_eq
    rw [hebk] at h1; simp [bit] at h1
    rw [h1] at h0; exact absurd h0 (by decide)
  have hv_halt : v halt = bit haltB := by
    rw [hv5 v s5, hv_sys, hv4 v s4 henv, bit_and_bit]
  have hv_rd : v rd = bit rdB := by
    rw [hv7 v s7, hv_sys, hv6 v s6 henv, bit_and_bit]
  have hv_wr : v wr = bit wrB := by
    rw [hv9 v s9, hv_sys, hv8 v s8 henv, bit_and_bit]
  have hv_mark : v mark = bit markB := by
    rw [hv11 v s11, hv_sys, hv10 v s10 henv, bit_and_bit]
  have hsys_cases : curOp = .ecall →
      v (Gate.reg 17) = ABI.callExit ∨ v (Gate.reg 17) = ABI.callRead ∨
      v (Gate.reg 17) = ABI.callWrite ∨ v (Gate.reg 17) = ABI.callMarker := by
    intro hec
    have hsys1 : v sys = 1#64 := by simp [hv_sys, sysB, hec, bit]
    have hall : v allSys = bit ((haltB ^^ markB) ^^ (rdB ^^ wrB)) := by
      rw [hv14 v s14, hv12 v s12, hv13 v s13, hv_halt, hv_mark, hv_rd, hv_wr, bit_xor_bit, bit_xor_bit, bit_xor_bit]
    have hEq := hsys1.symm.trans ((hv15 v s15).trans hall)
    by_cases hA : v (Gate.reg 17) = ABI.callExit
    · exact Or.inl hA
    · by_cases hB : v (Gate.reg 17) = ABI.callRead
      · exact Or.inr (Or.inl hB)
      · by_cases hC : v (Gate.reg 17) = ABI.callWrite
        · exact Or.inr (Or.inr (Or.inl hC))
        · by_cases hD : v (Gate.reg 17) = ABI.callMarker
          · exact Or.inr (Or.inr (Or.inr hD))
          · exfalso
            have fA : (v (Gate.reg 17) == ABI.callExit) = false := beq_eq_false_iff_ne.2 hA
            have fB : (v (Gate.reg 17) == ABI.callRead) = false := beq_eq_false_iff_ne.2 hB
            have fC : (v (Gate.reg 17) == ABI.callWrite) = false := beq_eq_false_iff_ne.2 hC
            have fD : (v (Gate.reg 17) == ABI.callMarker) = false := beq_eq_false_iff_ne.2 hD
            simp [haltB, rdB, wrB, markB, fA, fB, fC, fD, bit] at hEq
  have hrd_a0 : rdB = true → v (Gate.reg 10) = 0#64 := by
    intro hrdT
    have h1 := hv16 v rdB s16 henv.zero_eq hv_rd
    rw [if_pos hrdT] at h1
    exact h1.symm.trans ((hv17 v s17).trans henv.zero_eq)
  have hwr_a0 : wrB = true → v (Gate.reg 10) = 1#64 := by
    intro hwrT
    have h1 := hv18 v wrB s18 henv.zero_eq hv_wr
    rw [if_pos hwrT] at h1
    exact h1.symm.trans ((hv19 v s19).trans (by simp [hv_wr, hwrT, bit]))
  have h37_zero : (rdB ^^ wrB) = false → v 37 = 0#64 := by
    intro hrwF
    have hvrw2 : v rwW2 = bit (rdB ^^ wrB) := by rw [hv20 v s20, hv_rd, hv_wr, bit_xor_bit]
    have hvirw : v irwW = bit (!(rdB ^^ wrB)) := by
      rw [hv21 v s21 henv.en_eq, hvrw2]; cases (rdB ^^ wrB) <;> rfl
    have hg37 := hv22 v (!(rdB ^^ wrB)) s22 henv.zero_eq hvirw
    rw [hrwF] at hg37; dsimp only [Bool.not_false, ↓reduceIte] at hg37
    exact hg37.symm.trans ((hv23 v s23).trans henv.zero_eq)
  have hv_want : v want = bit wantB := by simpa [wantB] using hv24 v s24
  have hv_inLt : v inLt = bit ((v 35).ult (v 38)) := by simpa using hv25 v s25
  have hv_wIn  : v wIn  = bit (wantB && (v 35).ult (v 38)) := by rw [hv26 v s26, hv_want, hv_inLt, bit_and_bit]
  have hv_takeIn : v takeIn = bit takeInB := by rw [hv27 v s27, hv_rd, hv_wIn, bit_and_bit]
  have hv_putOut : v putOut = bit putOutB := by rw [hv28 v s28, hv_wr, hv_want, bit_and_bit]
  have hv_io : v io = bit ioB := by rw [hv29 v s29, hv_takeIn, hv_putOut, bit_xor_bit]
  obtain ⟨hdone_bv, hdone_nat⟩ := hv30 v s30
  have hdone_nat' : (v doneBytes).toNat = (v 37).toNat + (if ioB then 1 else 0) := by
    rw [← hdone_nat, hv_io]; cases ioB <;> rfl
  obtain ⟨hnextIn_bv, hnextIn_nat⟩ := hv32 v s32
  have hnextIn_nat' : (v nextIn).toNat = (v 35).toNat + (if takeInB then 1 else 0) := by
    rw [← hnextIn_nat, hv_takeIn]; cases takeInB <;> rfl
  have hnextIn_eq : v nextIn = BitVec.ofNat 64 ((v 35).toNat + (if takeInB then 1 else 0)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hnextIn_nat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (v nextIn).isLt; omega)]
  let moreB := (v doneBytes).ult (v (Gate.reg 12)) &&
    ((takeInB && (BitVec.ofNat 64 ((v 35).toNat + (if takeInB then 1 else 0))).ult (v 38)) ^^ putOutB)
  have hv_more : v more = bit moreB := by
    have hrem_v : v remaining = bit ((v doneBytes).ult (v (Gate.reg 12))) := by simpa using hv31 v s31
    have hltN_v : v ltNextIn = bit ((v nextIn).ult (v 38)) := by simpa using hv33 v s33
    have hmIn_v : v moreIn = bit (takeInB && (v nextIn).ult (v 38)) := by
      rw [hv34 v s34, hv_takeIn, hltN_v, bit_and_bit]
    have hmOr_v : v mOrOut = bit ((takeInB && (v nextIn).ult (v 38)) ^^ putOutB) := by
      rw [hv35 v s35, hmIn_v, hv_putOut, bit_xor_bit]
    rw [hv36 v s36, hrem_v, hmOr_v, bit_and_bit, hnextIn_eq]
  have hin_port : takeInB = true → (v 35).toNat + 1 < 2 ^ 64 ∧
      ∃ b : UInt8, input[(v 35).toNat]? = some b ∧ v byte = b.toBitVec.setWidth 64 := by
    intro htkT
    have hlt64 : (v 35).toNat + 1 < 2 ^ 64 := by
      have := (v nextIn).isLt; rw [hnextIn_nat', if_pos htkT] at this; exact this
    have hin_mem : [takeIn, 35, byte] ∈ g38.ins.toList := by simp [g38, Array.toList_push]
    have htk_nz : v takeIn ≠ 0#64 := by rw [hv_takeIn, htkT]; decide
    exact ⟨hlt64, hIn [takeIn, 35, byte] hin_mem htk_nz⟩
  exact ⟨hno_ebk, hsys_cases, hrd_a0, hwr_a0, h37_zero, hv_halt, hv_rd, hv_wr, hv_mark,
    hv_takeIn, hv_putOut, hv_io, hdone_nat', by rw [hdone_bv, hv_io], ⟨moreB, hv_more, rfl⟩, hin_port⟩

set_option maxHeartbeats 900000 in
theorem fbPhase3_spec (ms : Array Wire) (takeIn putOut io addr byte y : Wire) (g : Net) :
    let p := (fbPhase3 ms takeIn putOut io addr byte y).run g
    NetSub g p.2 ∧
    p.2.text = g.text ∧ p.2.ins = g.ins ∧
    ∀ (e : Elf) (memOps : List Arx.PW) (output : List UInt8) (v : Nat → Word)
      (curOp : Op) (takeInB putOutB : Bool),
      p.2.circuit.Sat [] v → WireEnv v →
      RomPortsOk e v p.2.rom.toList →
      MemPortsOk memOps v p.2.mem.toList →
      OutPortsOk output v p.2.outs.toList →
      Arx.PortRun e.portKey e.imageByte memOps →
      curOp ∈ ops →
      (∀ j < 64, v ms[j]! = if curOp.tag = j then BitVec.allOnes 64 else 0#64) →
      v takeIn = bit takeInB → v putOut = bit putOutB →
      (takeInB && putOutB) = false →
      ((takeInB || putOutB) = true → curOp = .ecall) →
      v io = bit (takeInB ^^ putOutB) →
      (v g.clock).toNat ≤ memOps.length →
      let c := (v g.clock).toNat
      let c' := (v p.2.clock).toNat
      let M := Arx.portMem e.imageByte (memOps.take c)
      let M' := Arx.portMem e.imageByte (memOps.take c')
      let raw := p.1.1
      c' ≤ memOps.length ∧
      -- 1. Load instruction.
      (∀ lop, curOp = .load lop → lop.ext (v raw) = lop.load M (v addr) ∧ M' = M) ∧
      -- 2. Store instruction.
      (∀ sw, curOp = .store sw → M' = sw.store M (v addr) (v y)) ∧
      -- 3. Non-load, non-store, no IO.
      ((∀ lop, curOp ≠ .load lop) → (∀ sw, curOp ≠ .store sw) →
        takeInB = false → putOutB = false → c' = c ∧ M' = M) ∧
      -- 4. ECALL read byte (`takeInB = true`).
      (takeInB = true → M' = SWidth.sb.store M (v (Gate.reg 11) + v 37) (v byte)) ∧
      -- 5. ECALL write byte (`putOutB = true`).
      (putOutB = true → M' = M ∧
        ∃ b : UInt8, output[(v 36).toNat]? = some b ∧
          b.toBitVec = M (v (Gate.reg 11) + v 37)) := by
  unfold fbPhase3
  dsimp only
  obtain ⟨hs_l255, hv_l255⟩ := lit_spec 255 g
  rcases h1 : (Gate.lit 255).run g with ⟨w255, g1⟩; rw [h1] at hs_l255 hv_l255; rw [Build.run_bind, h1]; dsimp only
  obtain ⟨hs_gw, hv_gw⟩ := gated_spec io w255 g1
  rcases h2 : (Gate.gated io w255).run g1 with ⟨width0, g2⟩; rw [h2] at hs_gw hv_gw; rw [Build.run_bind, h2]; dsimp only
  -- Loop over `ops` updating `(load, store, width)`
  have hmem_ops : ∀ (os : List Op) (ldW stW wdW : Wire) (g0 : Net),
      (∀ o ∈ os, o ∈ ops) → os.Nodup →
      let q := (forIn (m := Build) os (ldW, stW, wdW) (fun o __s =>
        have load := __s.1; have store := __s.2.1; have width := __s.2.2
        match o with
        | .load l => do
          let m1 ← Gate.mask ms[o.tag]! 1
          let load' ← Gate.bx load m1
          let m2 ← Gate.mask ms[o.tag]! (widthMask l.width.bytes)
          let width' ← Gate.bx width m2
          return ForInStep.yield (load', store, width')
        | .store s => do
          let m1 ← Gate.mask ms[o.tag]! 1
          let store' ← Gate.bx store m1
          let m2 ← Gate.mask ms[o.tag]! (widthMask s.bytes)
          let width' ← Gate.bx width m2
          return ForInStep.yield (load, store', width')
        | _ => pure (ForInStep.yield (load, store, width)))).run g0
      PureSub g0 q.2 ∧
      ∀ (v : Nat → Word) (curOp : Op),
        q.2.circuit.Sat [] v → curOp ∈ ops →
        (∀ j < 64, v ms[j]! = if curOp.tag = j then BitVec.allOnes 64 else 0#64) →
        v q.1.1 = v ldW ^^^ (match curOp with | .load _ => if curOp ∈ os then 1#64 else 0#64 | _ => 0#64) ∧
        v q.1.2.1 = v stW ^^^ (match curOp with | .store _ => if curOp ∈ os then 1#64 else 0#64 | _ => 0#64) ∧
        v q.1.2.2 = v wdW ^^^ (match curOp with
          | .load l => if curOp ∈ os then widthMask l.width.bytes else 0#64
          | .store s => if curOp ∈ os then widthMask s.bytes else 0#64
          | _ => 0#64) := by
    intro os
    induction os with
    | nil =>
      intro ldW stW wdW g0 _ _
      refine ⟨PureSub.refl g0, fun v curOp _ _ _ => ?_⟩
      cases curOp <;> simp
    | cons o rest ih =>
      intro ldW stW wdW g0 hos hnd
      obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.1 hnd
      have ho_mem : o ∈ ops := hos o List.mem_cons_self
      have hrest_mem : ∀ x ∈ rest, x ∈ ops := fun x hx => hos x (List.mem_cons_of_mem _ hx)
      cases o with
      | load l =>
        simp only [List.forIn_cons]
        obtain ⟨s1, v1⟩ := mask_spec ms[(Op.load l).tag]! 1 g0
        rcases r1 : (Gate.mask ms[(Op.load l).tag]! 1).run g0 with ⟨m1, a1⟩; rw [r1] at s1 v1
        rw [Build.run_bind, Build.run_bind, r1]; dsimp only
        obtain ⟨s2, v2⟩ := bx_spec ldW m1 a1
        rcases r2 : (Gate.bx ldW m1).run a1 with ⟨ld1, a2⟩; rw [r2] at s2 v2
        rw [Build.run_bind, r2]; dsimp only
        obtain ⟨s3, v3⟩ := mask_spec ms[(Op.load l).tag]! (widthMask l.width.bytes) a2
        rcases r3 : (Gate.mask ms[(Op.load l).tag]! (widthMask l.width.bytes)).run a2 with ⟨m2, a3⟩; rw [r3] at s3 v3
        rw [Build.run_bind, r3]; dsimp only
        obtain ⟨s4, v4⟩ := bx_spec wdW m2 a3
        rcases r4 : (Gate.bx wdW m2).run a3 with ⟨wd1, a4⟩; rw [r4] at s4 v4
        rw [Build.run_bind, r4]; simp only [Build.run_pure]
        obtain ⟨s5, v5⟩ := ih ld1 stW wd1 a4 hrest_mem hnd_rest
        refine ⟨s1.trans (s2.trans (s3.trans (s4.trans s5))), fun v curOp hsat hcur hms => ?_⟩
        have h4 := s5.sat hsat; have h3 := s4.sat h4; have h2 := s3.sat h3; have h1 := s2.sat h2
        obtain ⟨ihL, ihS, ihW⟩ := v5 v curOp hsat hcur hms
        rw [ihL, ihS, ihW, v2 v h2, v1 v h1, v4 v h4, v3 v h3, hms _ (tag_lt_64 ho_mem)]
        by_cases heq : curOp = .load l
        · subst heq; simp [hnot_in, BitVec.allOnes_and]
        · have hne_t : ¬ (curOp.tag = (Op.load l).tag) := fun h => heq ((tag_inj hcur ho_mem).1 h)
          cases curOp <;> simp [heq, hne_t, List.mem_cons]
      | store s =>
        simp only [List.forIn_cons]
        obtain ⟨s1, v1⟩ := mask_spec ms[(Op.store s).tag]! 1 g0
        rcases r1 : (Gate.mask ms[(Op.store s).tag]! 1).run g0 with ⟨m1, a1⟩; rw [r1] at s1 v1
        rw [Build.run_bind, Build.run_bind, r1]; dsimp only
        obtain ⟨s2, v2⟩ := bx_spec stW m1 a1
        rcases r2 : (Gate.bx stW m1).run a1 with ⟨st1, a2⟩; rw [r2] at s2 v2
        rw [Build.run_bind, r2]; dsimp only
        obtain ⟨s3, v3⟩ := mask_spec ms[(Op.store s).tag]! (widthMask s.bytes) a2
        rcases r3 : (Gate.mask ms[(Op.store s).tag]! (widthMask s.bytes)).run a2 with ⟨m2, a3⟩; rw [r3] at s3 v3
        rw [Build.run_bind, r3]; dsimp only
        obtain ⟨s4, v4⟩ := bx_spec wdW m2 a3
        rcases r4 : (Gate.bx wdW m2).run a3 with ⟨wd1, a4⟩; rw [r4] at s4 v4
        rw [Build.run_bind, r4]; simp only [Build.run_pure]
        obtain ⟨s5, v5⟩ := ih ldW st1 wd1 a4 hrest_mem hnd_rest
        refine ⟨s1.trans (s2.trans (s3.trans (s4.trans s5))), fun v curOp hsat hcur hms => ?_⟩
        have h4 := s5.sat hsat; have h3 := s4.sat h4; have h2 := s3.sat h3; have h1 := s2.sat h2
        obtain ⟨ihL, ihS, ihW⟩ := v5 v curOp hsat hcur hms
        rw [ihL, ihS, ihW, v2 v h2, v1 v h1, v4 v h4, v3 v h3, hms _ (tag_lt_64 ho_mem)]
        by_cases heq : curOp = .store s
        · subst heq; simp [hnot_in, BitVec.allOnes_and]
        · have hne_t : ¬ (curOp.tag = (Op.store s).tag) := fun h => heq ((tag_inj hcur ho_mem).1 h)
          cases curOp <;> simp [heq, hne_t, List.mem_cons]
      | r _ | rw _ | m _ | mw _ | branch _ | lui | auipc | jal | jalr | fence | ecall | ebreak =>
        simp only [List.forIn_cons, Build.run_bind, Build.run_pure]
        obtain ⟨s5, v5⟩ := ih ldW stW wdW g0 hrest_mem hnd_rest
        refine ⟨s5, fun v curOp hsat hcur hms => ?_⟩
        obtain ⟨ihL, ihS, ihW⟩ := v5 v curOp hsat hcur hms
        rw [ihL, ihS, ihW]
        cases curOp <;> simp [List.mem_cons]
  obtain ⟨hs_lp, hv_lp⟩ := hmem_ops ops putOut takeIn width0 g2 (fun _ h => h) ops_nodup
  rcases h3 : (forIn (m := Build) ops (putOut, takeIn, width0) _).run g2 with ⟨⟨loadW, storeW, widthW⟩, g3⟩
  rw [h3] at hs_lp hv_lp
  rw [Build.run_bind, h3]; dsimp only
  obtain ⟨hs_p1, hv_p1⟩ := add_spec (Gate.reg 11) 37 g3
  rcases h4 : (Gate.add (Gate.reg 11) 37 false).run g3 with ⟨a11_37, g4⟩; rw [h4] at hs_p1 hv_p1; rw [Build.run_bind, h4]; dsimp only
  obtain ⟨hs_ptr, hv_ptr⟩ := mux_spec io a11_37 addr g4
  rcases h5 : (Gate.mux io a11_37 addr).run g4 with ⟨ptr, g5⟩; rw [h5] at hs_ptr hv_ptr; rw [Build.run_bind, h5]; dsimp only
  obtain ⟨hs_actW, hv_actW⟩ := bx_spec loadW storeW g5
  rcases h6 : (Gate.bx loadW storeW).run g5 with ⟨actW, g6⟩; rw [h6] at hs_actW hv_actW; rw [Build.run_bind, h6]; dsimp only
  obtain ⟨hs_valW, hv_valW⟩ := mux_spec takeIn byte y g6
  rcases h7 : (Gate.mux takeIn byte y).run g6 with ⟨valW, g7⟩; rw [h7] at hs_valW hv_valW; rw [Build.run_bind, h7]; dsimp only
  obtain ⟨hs_acc, htx_acc, hin_acc, _, hacc_fn⟩ := access_spec actW storeW ptr widthW valW none g7
  rcases h8 : (Gate.access actW storeW ptr widthW valW none).run g7 with ⟨raw, g8⟩
  rw [h8] at hs_acc htx_acc hin_acc hacc_fn; rw [Build.run_bind, h8]; dsimp only
  obtain ⟨hs_out, hv_out⟩ := mask_spec raw 255 g8
  rcases h9 : (Gate.mask raw 255).run g8 with ⟨outW, g9⟩; rw [h9] at hs_out hv_out
  rw [Build.run_bind, h9]; simp only [Build.run_bind, Build.run_modify]
  let g10 : Net := {g9 with outs := g9.outs.push [putOut, 36, outW]}
  have hs10 : NetSub g9 g10 :=
    ⟨fun _ h => h, fun _ h => h, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
     List.prefix_refl _, ⟨[[putOut, 36, outW]], by simp [g10, Array.toList_push]⟩⟩
  let outAct : Frame → Frame := fun f => if f.atW putOut == 0 then f else
    {f with output := f.output.push (f.atW outW).toNat.toUInt8}
  have hs11 := act_sub outAct g10
  rcases h11 : (Gate.act outAct).run g10 with ⟨_, g11⟩; rw [h11] at hs11
  simp only [Build.run_pure]
  have hPre7 : PureSub g g7 :=
    hs_l255.trans (hs_gw.trans (hs_lp.trans (hs_p1.trans (hs_ptr.trans (hs_actW.trans hs_valW)))))
  refine ⟨hPre7.toNetSub.trans (hs_acc.trans (hs_out.toNetSub.trans (hs10.trans hs11.toNetSub))),
    hs11.text_eq.trans (hs_out.text_eq.trans (htx_acc.trans hPre7.text_eq)),
    hs11.ins_eq.trans (hs_out.ins_eq.trans (hin_acc.trans hPre7.ins_eq)),
    fun e memOps output v curOp takeInB putOutB hsat henv hRom hMem hOut hrun hcur hms htk hpo hdisj_io hio_ecall hv_io hc_le => ?_⟩
  have s9 := hs10.sat (hs11.sat hsat); have s8 := hs_out.sat s9; have s7 := hs_acc.sat s8
  have s6 := hs_valW.sat s7; have s5 := hs_actW.sat s6; have s4 := hs_ptr.sat s5
  have s3 := hs_p1.sat s4;   have s2 := hs_lp.sat s3;   have s1 := hs_gw.sat s2
  have hclk8_11 : g11.clock = g8.clock := hs11.clock_eq.trans hs_out.clock_eq
  have hRom8 : RomPortsOk e v g8.rom.toList := hs_out.rom_eq ▸ (hs11.rom_eq ▸ hRom)
  have hMem8 : MemPortsOk memOps v g8.mem.toList := hs_out.mem_eq ▸ (hs11.mem_eq ▸ hMem)
  obtain ⟨hld_v, hst_v, hwd_v⟩ := hv_lp v curOp s3 hcur hms
  dsimp only at hld_v hst_v hwd_v
  have hwd0 : v width0 = if (takeInB ^^ putOutB) then 255#64 else 0#64 := by
    rw [hv_gw v (takeInB ^^ putOutB) s2 henv.zero_eq hv_io, hv_l255 v s1 henv]; rfl
  let isLoadB := match curOp with | .load _ => true | _ => false
  let isStoreB := match curOp with | .store _ => true | _ => false
  let ldB := putOutB ^^ isLoadB
  let stB := takeInB ^^ isStoreB
  have bit_xor_bit : ∀ b1 b2 : Bool, bit b1 ^^^ bit b2 = bit (b1 ^^ b2) := by
    intro b1 b2; cases b1 <;> cases b2 <;> rfl
  have hv_ld : v loadW = bit ldB := by
    rw [hld_v, hpo]; cases curOp <;> simp [ldB, isLoadB, hcur, bit_xor_bit, bit]
    all_goals cases putOutB <;> rfl
  have hv_st : v storeW = bit stB := by
    rw [hst_v, htk]; cases curOp <;> simp [stB, isStoreB, hcur, bit_xor_bit, bit]
    all_goals cases takeInB <;> rfl
  have hv_act : v actW = bit (ldB ^^ stB) := by
    rw [hv_actW v s6, hv_ld, hv_st, bit_xor_bit]
  have hv_ptr_eq : v ptr = if (takeInB ^^ putOutB) then v (Gate.reg 11) + v 37 else v addr := by
    rw [hv_ptr v (takeInB ^^ putOutB) s5 henv.zero_eq hv_io, hv_p1 v s4]
  have hv_val_eq : v valW = if takeInB then v byte else v y :=
    hv_valW v takeInB s7 henv.zero_eq htk
  obtain ⟨hc8_le, hacc_dis, hacc_ld, hacc_st⟩ :=
    hacc_fn e memOps v (ldB ^^ stB) stB s8 henv hRom8 hMem8 hrun hv_act hv_st
      (by rw [hPre7.clock_eq]; exact hc_le)
  dsimp only at hc8_le hacc_dis hacc_ld hacc_st ⊢
  rw [hPre7.clock_eq] at hacc_dis hacc_ld hacc_st
  rw [hclk8_11]
  refine ⟨hc8_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro lop hlop
    have htkF : takeInB = false := by
      cases h : takeInB; rfl; exfalso; have := hio_ecall (by simp [h]); rw [hlop] at this; cases this
    have hpoF : putOutB = false := by
      cases h : putOutB; rfl; exfalso; have := hio_ecall (by simp [h]); rw [hlop] at this; cases this
    have hldT : ldB = true := by simp [ldB, isLoadB, hlop, hpoF]
    have hstF : stB = false := by simp [stB, isStoreB, hlop, htkF]
    have hwd_eq : v widthW = widthMask lop.width.bytes := by
      rw [hwd_v, hwd0]; simp [htkF, hpoF, hlop, show Op.load lop ∈ ops from hlop ▸ hcur]
    have hptr_a : v ptr = v addr := by simp [hv_ptr_eq, htkF, hpoF]
    obtain ⟨hext, hm'⟩ := hacc_ld (by simp [hldT, hstF]) hstF lop hwd_eq (fun _ h => nomatch h)
    exact ⟨by rwa [hptr_a] at hext, hm'⟩
  · intro sw hsw
    have htkF : takeInB = false := by
      cases h : takeInB; rfl; exfalso; have := hio_ecall (by simp [h]); rw [hsw] at this; cases this
    have hpoF : putOutB = false := by
      cases h : putOutB; rfl; exfalso; have := hio_ecall (by simp [h]); rw [hsw] at this; cases this
    have hldF : ldB = false := by simp [ldB, isLoadB, hsw, hpoF]
    have hstT : stB = true := by simp [stB, isStoreB, hsw, htkF]
    have hwd_eq : v widthW = widthMask sw.bytes := by
      rw [hwd_v, hwd0]; simp [htkF, hpoF, hsw, show Op.store sw ∈ ops from hsw ▸ hcur]
    have hptr_a : v ptr = v addr := by simp [hv_ptr_eq, htkF, hpoF]
    have hval_y : v valW = v y := by simp [hv_val_eq, htkF]
    obtain ⟨hm', _⟩ := hacc_st (by simp [hldF, hstT]) hstT sw hwd_eq (fun _ h => nomatch h)
    rwa [hptr_a, hval_y] at hm'
  · intro hnl hns htkF hpoF
    have hldF : ldB = false := by
      cases h : curOp <;> simp [ldB, isLoadB, h, hpoF]
      exact (hnl _ h).elim
    have hstF : stB = false := by
      cases h : curOp <;> simp [stB, isStoreB, h, htkF]
      exact (hns _ h).elim
    exact hacc_dis (by simp [hldF, hstF])
  · intro htkT
    have hpoF : putOutB = false := by cases putOutB <;> simp_all only [Bool.and_true, Bool.true_and, Bool.true_eq_false]
    have hec : curOp = .ecall := hio_ecall (by simp [htkT])
    have hldF : ldB = false := by simp [ldB, isLoadB, hec, hpoF]
    have hstT : stB = true := by simp [stB, isStoreB, hec, htkT]
    have hwd_eq : v widthW = widthMask SWidth.sb.bytes := by
      rw [hwd_v, hwd0]; simp [htkT, hpoF, hec]; decide
    have hptr_io : v ptr = v (Gate.reg 11) + v 37 := by simp [hv_ptr_eq, htkT, hpoF]
    have hval_b : v valW = v byte := by simp [hv_val_eq, htkT]
    obtain ⟨hm', _⟩ := hacc_st (by simp [hldF, hstT]) hstT .sb hwd_eq (fun _ h => nomatch h)
    rwa [hptr_io, hval_b] at hm'
  · intro hpoT
    have htkF : takeInB = false := by cases takeInB <;> simp_all only [Bool.and_true, Bool.true_and, Bool.true_eq_false]
    have hec : curOp = .ecall := hio_ecall (by simp [hpoT])
    have hldT : ldB = true := by simp [ldB, isLoadB, hec, hpoT]
    have hstF : stB = false := by simp [stB, isStoreB, hec, htkF]
    have hwd_eq : v widthW = widthMask LOp.lbu.width.bytes := by
      rw [hwd_v, hwd0]; simp [htkF, hpoT, hec]; decide
    have hptr_io : v ptr = v (Gate.reg 11) + v 37 := by simp [hv_ptr_eq, htkF, hpoT]
    obtain ⟨hext, hm'⟩ := hacc_ld (by simp [hldT, hstF]) hstF .lbu hwd_eq (fun _ h => nomatch h)
    rw [hptr_io] at hext
    have hout_val : v outW = LOp.lbu.ext (v raw) := by
      have he := (ext_spec .lbu raw g8).2
      change ∀ v : Nat → Word, ((Gate.mask raw 255).run g8).2.circuit.Sat [] v →
        v ((Gate.mask raw 255).run g8).1 = LOp.lbu.ext (v raw) at he
      rw [h9] at he
      exact he v s9
    have hout_mem : [putOut, 36, outW] ∈ g11.outs.toList := by
      rw [hs11.outs_eq]; simp [g10, Array.toList_push]
    have hpo_nz : v putOut ≠ 0#64 := by rw [hpo, hpoT]; decide
    obtain ⟨b, hb_get, hb_val⟩ := hOut [putOut, 36, outW] hout_mem hpo_nz
    have hb_eq : b.toBitVec = (Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) (v (Gate.reg 11) + v 37) := by
      have h64 : b.toBitVec.setWidth 64 = ((Arx.portMem e.imageByte (memOps.take (v g.clock).toNat)) (v (Gate.reg 11) + v 37)).setWidth 64 :=
        hb_val.symm.trans (hout_val.trans hext)
      have he := congrArg (fun z : Word => z.setWidth 8) h64
      simpa using he
    exact ⟨hm', b, hb_get, hb_eq⟩

#assert_std_axioms
  fallback_eq_phases
  fbPhase1_spec
  fbPhase2_spec
  fbPhase3_spec

end RvLift.Cfg

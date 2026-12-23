-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierEnv
import PanZk.ZkLean.KernelDen

/-!
# PanZk.ZkLean.AgileVerifierValues — what the constants of the verifier statements stand for in a set model

The programs a cell's verifier is written in, `Tm`, `Fm`, `Code`, and the lists `Tms`, `Nats`, `Ports` and `Lbls` are plain inductive types: each
is described (`tmData` …), and is the set of numbers by a code that every number is of one term (`tmCode`, `tmAt`). A constructor and a
definition denote Lean's own, and a recursor is its description's. `vals M` gives every name of `AgileVerifierEnv.env` its value.
-/

namespace PanZk.ZkLean.AgileVerifierModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.AgileVerifierEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Nats Ports Lbls)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## Codes -/

def tmData : Data :=
  ⟨iTm, iTmRec, 0, [(iTmLit, [.of iBits]), (iTmReg, [.of iNat]), (iTmRd, [.self, .self]), (iTmHash, [.self, .self]), (iTmAdd, [.self, .self]), (iTmMul, [.self, .self]), (iTmOp, [.of iBits, .self, .self]), (iTmSig, [.self, .self, .self, .self]), (iTmExt, [.of iNat])]⟩

def tmCode : Tm → Nat
  | .lit a => tmData.con 0 [bitsCode a]
  | .reg a => tmData.con 1 [a]
  | .rd a b => tmData.con 2 [tmCode a, tmCode b]
  | .hash a b => tmData.con 3 [tmCode a, tmCode b]
  | .add a b => tmData.con 4 [tmCode a, tmCode b]
  | .mul a b => tmData.con 5 [tmCode a, tmCode b]
  | .op a b c => tmData.con 6 [bitsCode a, tmCode b, tmCode c]
  | .sig a b c d => tmData.con 7 [tmCode a, tmCode b, tmCode c, tmCode d]
  | .ext a => tmData.con 8 [a]

def tmAlg : Nat → List Nat → List Tm → Tm
  | 0, [a], _ => .lit (bitsAt a)
  | 1, [a], _ => .reg a
  | 2, [_, _], [a, b] => .rd a b
  | 3, [_, _], [a, b] => .hash a b
  | 4, [_, _], [a, b] => .add a b
  | 5, [_, _], [a, b] => .mul a b
  | 6, [a, _, _], [b, c] => .op (bitsAt a) b c
  | 7, [_, _, _, _], [a, b, c, d] => .sig a b c d
  | 8, [a], _ => .ext a
  | _, _, _ => .lit (bitsAt 0)

abbrev tmAt : Nat → Tm := tmData.fold rfl tmAlg

theorem tmAt_code (t : Tm) : tmAt (tmCode t) = t := by have := @bitsAt_code; induction t <;> code_case

theorem tm_surj : ∀ n, ∃ t, tmCode t = n :=
  Data.ind_ctors (S := tmData) rfl
    ⟨fun a => let ⟨a, ha⟩ := bits_surj a; ⟨.lit a, ha ▸ rfl⟩,
     fun a => ⟨.reg a, rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.rd a b, ha ▸ hb ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.hash a b, ha ▸ hb ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.add a b, ha ▸ hb ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.mul a b, ha ▸ hb ▸ rfl⟩,
     fun a _ ⟨b, hb⟩ _ ⟨c, hc⟩ => let ⟨a, ha⟩ := bits_surj a; ⟨.op a b c, ha ▸ hb ▸ hc ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ _ ⟨c, hc⟩ _ ⟨d, hd⟩ => ⟨.sig a b c d, ha ▸ hb ▸ hc ▸ hd ▸ rfl⟩,
     fun a => ⟨.ext a, rfl⟩, trivial⟩

noncomputable instance : Rep M Tm := .coded tmCode tmAt tmAt_code (enc_dec tmAt_code tm_surj)
instance : IsCode M Tm tmCode := ⟨rfl, fun _ => rfl, tm_surj⟩

def fmData : Data :=
  ⟨iFm, iFmRec, 1, [(iFmTt, []), (iFmEq, [.of iTm, .of iTm]), (iFmAnd, [.self, .self]), (iFmOr, [.self, .self])]⟩

def fmCode : Fm → Nat
  | .tt => fmData.con 0 []
  | .eq a b => fmData.con 1 [tmCode a, tmCode b]
  | .and a b => fmData.con 2 [fmCode a, fmCode b]
  | .or a b => fmData.con 3 [fmCode a, fmCode b]

def fmAlg : Nat → List Nat → List Fm → Fm
  | 0, _, _ => .tt
  | 1, [a, b], _ => .eq (tmAt a) (tmAt b)
  | 2, [_, _], [a, b] => .and a b
  | 3, [_, _], [a, b] => .or a b
  | _, _, _ => .tt

abbrev fmAt : Nat → Fm := fmData.fold rfl fmAlg

theorem fmAt_code (t : Fm) : fmAt (fmCode t) = t := by have := @tmAt_code; induction t <;> code_case

theorem fm_surj : ∀ n, ∃ t, fmCode t = n :=
  Data.ind_ctors (S := fmData) rfl
    ⟨⟨.tt, rfl⟩,
     fun a b => let ⟨a, ha⟩ := tm_surj a; let ⟨b, hb⟩ := tm_surj b; ⟨.eq a b, ha ▸ hb ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.and a b, ha ▸ hb ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.or a b, ha ▸ hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Fm := .coded fmCode fmAt fmAt_code (enc_dec fmAt_code fm_surj)
instance : IsCode M Fm fmCode := ⟨rfl, fun _ => rfl, fm_surj⟩

def codeData : Data :=
  ⟨iCode, iCodeRec, 0, [(iCodeSet, [.of iTm]), (iCodeAssert, [.of iFm]), (iCodeSeq, [.self, .self]), (iCodeLoop, [.of iBits, .self])]⟩

def codeCode : Code → Nat
  | .set a => codeData.con 0 [tmCode a]
  | .assert a => codeData.con 1 [fmCode a]
  | .seq a b => codeData.con 2 [codeCode a, codeCode b]
  | .loop a b => codeData.con 3 [bitsCode a, codeCode b]

def codeAlg : Nat → List Nat → List Code → Code
  | 0, [a], _ => .set (tmAt a)
  | 1, [a], _ => .assert (fmAt a)
  | 2, [_, _], [a, b] => .seq a b
  | 3, [a, _], [b] => .loop (bitsAt a) b
  | _, _, _ => .set (tmAt 0)

abbrev codeAt : Nat → Code := codeData.fold rfl codeAlg

theorem codeAt_code (t : Code) : codeAt (codeCode t) = t := by have := @tmAt_code; have := @fmAt_code; have := @bitsAt_code; induction t <;> code_case

theorem code_surj : ∀ n, ∃ t, codeCode t = n :=
  Data.ind_ctors (S := codeData) rfl
    ⟨fun a => let ⟨a, ha⟩ := tm_surj a; ⟨.set a, ha ▸ rfl⟩,
     fun a => let ⟨a, ha⟩ := fm_surj a; ⟨.assert a, ha ▸ rfl⟩,
     fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨.seq a b, ha ▸ hb ▸ rfl⟩,
     fun a _ ⟨b, hb⟩ => let ⟨a, ha⟩ := bits_surj a; ⟨.loop a b, ha ▸ hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Code := .coded codeCode codeAt codeAt_code (enc_dec codeAt_code code_surj)
instance : IsCode M Code codeCode := ⟨rfl, fun _ => rfl, code_surj⟩

def tmsData : Data :=
  ⟨iTms, iTmsRec, 1, [(iTmsNil, []), (iTmsCons, [.of iTm, .self])]⟩

def tmsCode : Tms → Nat
  | .nil => tmsData.con 0 []
  | .cons a b => tmsData.con 1 [tmCode a, tmsCode b]

def tmsAlg : Nat → List Nat → List Tms → Tms
  | 0, _, _ => .nil
  | 1, [a, _], [b] => .cons (tmAt a) b
  | _, _, _ => .nil

abbrev tmsAt : Nat → Tms := tmsData.fold rfl tmsAlg

theorem tmsAt_code (t : Tms) : tmsAt (tmsCode t) = t := by have := @tmAt_code; induction t <;> code_case

theorem tms_surj : ∀ n, ∃ t, tmsCode t = n :=
  Data.ind_ctors (S := tmsData) rfl
    ⟨⟨.nil, rfl⟩,
     fun a _ ⟨b, hb⟩ => let ⟨a, ha⟩ := tm_surj a; ⟨.cons a b, ha ▸ hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Tms := .coded tmsCode tmsAt tmsAt_code (enc_dec tmsAt_code tms_surj)
instance : IsCode M Tms tmsCode := ⟨rfl, fun _ => rfl, tms_surj⟩

def natsData : Data :=
  ⟨iNats, iNatsRec, 1, [(iNatsNil, []), (iNatsCons, [.of iNat, .self])]⟩

def natsCode : Nats → Nat
  | .nil => natsData.con 0 []
  | .cons a b => natsData.con 1 [a, natsCode b]

def natsAlg : Nat → List Nat → List Nats → Nats
  | 0, _, _ => .nil
  | 1, [a, _], [b] => .cons a b
  | _, _, _ => .nil

abbrev natsAt : Nat → Nats := natsData.fold rfl natsAlg

theorem natsAt_code (t : Nats) : natsAt (natsCode t) = t := by induction t <;> code_case

theorem nats_surj : ∀ n, ∃ t, natsCode t = n :=
  Data.ind_ctors (S := natsData) rfl
    ⟨⟨.nil, rfl⟩,
     fun a _ ⟨b, hb⟩ => ⟨.cons a b, hb ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Nats := .coded natsCode natsAt natsAt_code (enc_dec natsAt_code nats_surj)
instance : IsCode M Nats natsCode := ⟨rfl, fun _ => rfl, nats_surj⟩

def portsData : Data :=
  ⟨iPorts, iPortsRec, 1, [(iPortsNil, []), (iPortsCons, [.of iNat, .of iBits, .self])]⟩

def portsCode : Ports → Nat
  | .nil => portsData.con 0 []
  | .cons a b c => portsData.con 1 [a, bitsCode b, portsCode c]

def portsAlg : Nat → List Nat → List Ports → Ports
  | 0, _, _ => .nil
  | 1, [a, b, _], [c] => .cons a (bitsAt b) c
  | _, _, _ => .nil

abbrev portsAt : Nat → Ports := portsData.fold rfl portsAlg

theorem portsAt_code (t : Ports) : portsAt (portsCode t) = t := by have := @bitsAt_code; induction t <;> code_case

theorem ports_surj : ∀ n, ∃ t, portsCode t = n :=
  Data.ind_ctors (S := portsData) rfl
    ⟨⟨.nil, rfl⟩,
     fun a b _ ⟨c, hc⟩ => let ⟨b, hb⟩ := bits_surj b; ⟨.cons a b c, hb ▸ hc ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Ports := .coded portsCode portsAt portsAt_code (enc_dec portsAt_code ports_surj)
instance : IsCode M Ports portsCode := ⟨rfl, fun _ => rfl, ports_surj⟩

def lblsData : Data :=
  ⟨iLbls, iLblsRec, 1, [(iLblsNil, []), (iLblsCons, [.of iNat, .of iCode, .self])]⟩

def lblsCode : Lbls → Nat
  | .nil => lblsData.con 0 []
  | .cons a b c => lblsData.con 1 [a, codeCode b, lblsCode c]

def lblsAlg : Nat → List Nat → List Lbls → Lbls
  | 0, _, _ => .nil
  | 1, [a, b, _], [c] => .cons a (codeAt b) c
  | _, _, _ => .nil

abbrev lblsAt : Nat → Lbls := lblsData.fold rfl lblsAlg

theorem lblsAt_code (t : Lbls) : lblsAt (lblsCode t) = t := by have := @codeAt_code; induction t <;> code_case

theorem lbls_surj : ∀ n, ∃ t, lblsCode t = n :=
  Data.ind_ctors (S := lblsData) rfl
    ⟨⟨.nil, rfl⟩,
     fun a b _ ⟨c, hc⟩ => let ⟨b, hb⟩ := code_surj b; ⟨.cons a b c, hb ▸ hc ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Lbls := .coded lblsCode lblsAt lblsAt_code (enc_dec lblsAt_code lbls_surj)
instance : IsCode M Lbls lblsCode := ⟨rfl, fun _ => rfl, lbls_surj⟩

/-! ## The constants -/

variable (M) in
noncomputable def constVal (i : Nat) (ns : List Nat) : Pt M :=
  match i with
  | iTm | iFm | iCode | iTms | iNats | iPorts | iLbls => (M.nat, M.U 1)
  | iPortsNil => lean M Ports.nil
  | iPortsCons => lean M Ports.cons
  | iPortsRec => portsData.recV rfl (ns.getD 0 0)
  | iNatsNil => lean M Nats.nil
  | iNatsCons => lean M Nats.cons
  | iNatsRec => natsData.recV rfl (ns.getD 0 0)
  | iCodeSet => lean M Code.set
  | iCodeAssert => lean M Code.assert
  | iCodeSeq => lean M Code.seq
  | iCodeLoop => lean M Code.loop
  | iCodeRec => codeData.recV rfl (ns.getD 0 0)
  | iTmLit => lean M Tm.lit
  | iTmReg => lean M Tm.reg
  | iTmRd => lean M Tm.rd
  | iTmHash => lean M Tm.hash
  | iTmAdd => lean M Tm.add
  | iTmMul => lean M Tm.mul
  | iTmOp => lean M Tm.op
  | iTmSig => lean M Tm.sig
  | iTmExt => lean M Tm.ext
  | iTmRec => tmData.recV rfl (ns.getD 0 0)
  | iFmTt => lean M Fm.tt
  | iFmEq => lean M Fm.eq
  | iFmAnd => lean M Fm.and
  | iFmOr => lean M Fm.or
  | iFmRec => fmData.recV rfl (ns.getD 0 0)
  | iTmsNil => lean M Tms.nil
  | iTmsCons => lean M Tms.cons
  | iTmsRec => tmsData.recV rfl (ns.getD 0 0)
  | iLblsNil => lean M Lbls.nil
  | iLblsCons => lean M Lbls.cons
  | iLblsRec => lblsData.recV rfl (ns.getD 0 0)
  | iAbsurd => lean M AgileVerifier.Absurd
  | iEither => lean M AgileVerifier.Either
  | iMemL => lean M AgileVerifier.MemL
  | iMemN => lean M AgileVerifier.MemN
  | iWithin => lean M AgileVerifier.Within
  | iLt => lean M AgileVerifier.Lt
  | iTwo64 => lean M AgileVerifier.two64
  | iMul => lean M VkRefinement.mul
  | iLe => lean M AgileVerifier.Le
  | iLawful => lean M AgileVerifier.Lawful
  | iPushT => lean M AgileVerifier.pushT
  | iTapes => lean M AgileVerifier.tapes
  | iZeros => lean M AgileVerifier.zeros
  | iNoMsgs => lean M AgileVerifier.noMsgs
  | iSingle => lean M AgileVerifier.single
  | iVal => lean M AgileVerifier.val
  | iSat => lean M AgileVerifier.sat
  | iPush => lean M AgileVerifier.push
  | iExec => lean M AgileVerifier.exec
  | iRun => lean M AgileVerifier.run
  | iAcc => lean M AgileVerifier.Acc
  | iExtOk => lean M AgileVerifier.ExtOk
  | iHolds => lean M AgileVerifier.Holds
  | iTab => lean M AgileVerifier.tab
  | iOwn => lean M AgileVerifier.own
  | iLook => lean M AgileVerifier.look
  | iInvHolds => lean M AgileVerifier.holds
  | iDistinct => lean M AgileVerifier.Distinct
  | iSound => lean M AgileVerifier.Sound
  | iPair => lean M AgileVerifier.pair
  | iRoot => lean M AgileVerifier.root
  | iSigned => lean M AgileVerifier.Signed
  | iKindAt => lean M AgileVerifier.kindAt
  | iNoneOut => lean M AgileVerifier.NoneOut
  | iFloorAt => lean M AgileVerifier.FloorAt
  | iCapAt => lean M AgileVerifier.capAt
  | iFloor => lean M AgileVerifier.Floor
  | iShift => lean M AgileVerifier.shift
  | iFlows => lean M AgileVerifier.flows
  | iDig => lean M AgileVerifier.dig
  | iKept => lean M AgileVerifier.Kept
  | iClash => lean M AgileVerifier.Clash
  | iCage => lean M AgileVerifier.Cage
  | iLeaves => lean M AgileVerifier.Leaves
  | iAuthd => lean M AgileVerifier.Authd
  | iWins => lean M AgileVerifier.Wins
  | iFireExit => lean M AgileVerifier.FireExit
  | iAdmitsVerifier => lean M AgileVerifier.AdmitsVerifier
  | iCagedVerifier => lean M AgileVerifier.CagedVerifier
  | iRefines => lean M AgileVerifier.Refines
  | iCarried => lean M AgileVerifier.Carried
  | iMigrates => lean M AgileVerifier.Migrates
  | _ => preludeVal M i ns

variable (M) in
/-- No structure of the environment has projections but `And`, whose fields are proofs. -/
noncomputable def vals : Vals M := { const := constVal M }

instance : HasPrelude (vals M) where
  val i ns h := match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | i + 26, h => absurd h (by omega)

end PanZk.ZkLean.AgileVerifierModel

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Statement
import PanZk.Zkvm.SbpfSparseSound.Nodes
import PanZk.Zkvm.SbpfChipletSound.WholeBook

/-!
# `PanZk.Zkvm.SbpfSparseSound.Entry`: what `sbpf_sparse_entry` binds and starts

`SparseHeader`: the ranges the entry checks of the header and of the tables' first rows. `SparseRuns`: the opcode table,
the opened nodes, the decoded table, the program, the call records' chain and the touched words were run from it, and the
record it returns is the root over what they returned. `sparse_entry_spec`: a lane that does not trap has checked it.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SbpfChiplets (rCodeHash rOpTab rDecode rDict callTapeCell domSbpfCalls)
open PanZk.Zkvm.GigacircuitSparseRam
open PanZk.Zkvm.SbpfWordSem (Dig domCalls)
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-- The header's seed block. -/
def seedAt (mem : Heap) : Payload :=
  (((mem 26#64).1, (mem 0#64).2, (mem 1#64).2, (mem 1#64).1),
    ((mem 3#64).1, (mem 18#64).1, (mem 18#64).2, (mem 26#64).2 <<< 1 + (mem 19#64).1))

/-- What the entry region checks of the header. -/
structure SparseHeader (mem : Heap) : Prop where
  ver : (mem 0#64).2.toNat < 4
  entry : (mem 1#64).1.toNat < (mem 1#64).2.toNat
  gaps : (mem 19#64).1.toNat < 2
  table : 30 < (mem 9#64).2.toNat
  budget : (mem 12#64).1.toNat < 2 ^ 31
  small : ∀ v ∈ [(mem 1#64).1, (mem 1#64).2, (mem 2#64).1, (mem 3#64).1, (mem 3#64).2, (mem 9#64).1, (mem 9#64).2,
    (mem 10#64).1, (mem 10#64).2, (mem 12#64).2, (mem 22#64).1, (mem 22#64).2, (mem 23#64).1, (mem 23#64).2, (mem 25#64).1,
    (mem 25#64).2, (mem 26#64).1, (mem 26#64).2, (mem 27#64).1, (mem 27#64).2, (mem 28#64).1, (mem 28#64).2], v.toNat < 2 ^ 31
  lens : ∀ v ∈ [(mem 19#64).2, (mem 20#64).1, (mem 20#64).2], v.toNat < 2 ^ 32
  gapped : (mem 19#64).1.getLsbD 0 = true → (mem 19#64).2 &&& 0x80000FFF#64 = 0#64
  ro : (mem 18#64).2.toNat < 2 ^ 33
  roEnd : ((mem 18#64).2 + (mem 3#64).1).toNat ≤ 2 ^ 33
  winIn : ((mem 27#64).2 <<< 6 + (mem 28#64).1).toNat ≤ (mem 3#64).1.toNat
  winRows : ((mem 27#64).1 <<< 6 + (mem 28#64).1).toNat ≤ ((mem 25#64).2 <<< 6).toNat
  winHead : (mem 28#64).1 ≠ 0#64 → (mem ((mem 25#64).1 + (mem 27#64).1)).1 = (mem 26#64).2 + (mem 27#64).2
  rows : (1#64 : BitVec 64).toNat < (mem 25#64).2.toNat
  start : (mem 28#64).2.toNat < (mem 23#64).2.toNat
  trap : (mem 24#64).1 = BitVec.ofNat 64 (PanZk.Zkvm.SbpfChiplets.reg PanZk.Zkvm.SbpfChiplets.rNone)
  root : (mem (mem 25#64).1).1 = 1#64
  entryAt : (mem ((mem 23#64).1 + (mem 28#64).2)).1 = (mem 1#64).1

/-- The program's digest, from the header and the root's payload. -/
def progAt (H : Dig → Dig → Dig) (mem : Heap) : Dig :=
  H (H (seedAt mem).1 (seedAt mem).2) (H (payAt mem (mem 2#64).1).1 (payAt mem (mem 2#64).1).2)

/-- The salt of the root. -/
def saltAt (mem : Heap) : Dig := ((mem 29#64).1, (mem 29#64).2, (mem 30#64).1, (mem 30#64).2)

/-- What the entry region ran, and the record it returns. -/
def SparseRuns (b : SemBook) (mem : Heap) (sponge : SpongeRel) (H : Dig → Dig → Dig) (K : Nat) (ret : BitVec 64) : Prop :=
  ∃ q1 q2 q3 : BitVec 64,
    RunsTo b mem sponge K (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 [(mem 12#64).2] q1 ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rOpen) 1#64 (mem 25#64).2 [(mem 25#64).1, (mem 2#64).1, (mem 27#64).1, 1#64] q2 ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) 0#64 (mem 23#64).2
      [(mem 23#64).1, (mem 25#64).1, (mem 2#64).1, (mem 12#64).2, (mem 10#64).2, (mem 1#64).2, (mem 25#64).2, (mem 26#64).1] q3 ∧
    Queried H sponge (seedAt mem) ∧ Queried H sponge (payAt mem (mem 2#64).1) ∧
    Queried H sponge (H (seedAt mem).1 (seedAt mem).2, H (payAt mem (mem 2#64).1).1 (payAt mem (mem 2#64).1).2) ∧
    ∃ c out t top : BitVec 64,
      RunPart b mem sponge K ((mem 10#64).2 + (mem 28#64).2) ((mem 2#64).1 + (mem 27#64).1 <<< 2) (mem 28#64).1
        ((mem 18#64).2 + (mem 27#64).2 <<< 6) c out ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rCodeHash) 0#64 (mem 22#64).2 [(mem 22#64).1, domCalls, 0#64, 0#64, 0#64] t ∧
      ((mem 9#64).1 ≠ 0#64 → RunsTo b mem sponge K (BitVec.ofNat 64 rDict) 0#64 (mem 9#64).1
        ([0#64] ++ words zeroD ++ [(mem 9#64).2, (mem 9#64).2 + (mem 9#64).1 <<< 1 + (mem 10#64).1 <<< 1]) top) ∧
      (let regs := regsDigest H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1;
        let dict := if (mem 9#64).1 ≠ 0#64 then rec4 mem top else zeroD;
        let calls := H (rec4 mem t) (callsBlock (rec4 mem t) (mem 22#64).2).2;
        let root := sparseRootOf H (progAt H mem) regs dict calls (rec4 mem out).1 (rec4 mem out).2.1 (mem 9#64).1;
        rec4 mem ret = H root (saltAt mem) ∧ Queried H sponge (root, saltAt mem) ∧
        (∀ x ∈ sparseRootBlocks H (progAt H mem) regs dict calls (rec4 mem out).1 (rec4 mem out).2.1 (mem 9#64).1, Queried H sponge x) ∧
        Queried H sponge (callsBlock (rec4 mem t) (mem 22#64).2) ∧
        ∀ x ∈ regsBlocks H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1, Queried H sponge x)

/-- **`R_0`.** -/
theorem sparse_entry_spec {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge) {K : Nat}
    {a0 a1 fi : BitVec 64} {rs : List Reply} (hst : (evalSrc sparseEntrySrc a0 a1 fi [] rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc sparseEntrySrc a0 a1 fi [] rs).log, EnvLogOk mem sponge (Enters b mem sponge K) q) :
    SparseHeader mem ∧ SparseRuns b mem sponge H K (evalSrc sparseEntrySrc a0 a1 fi [] rs).ret := by
  unfold sparseEntrySrc SP.region at hst hlog ⊢
  refine evalSrc_spec (Q := fun ret => SparseHeader mem ∧ SparseRuns b mem sponge H K ret) (by decide +kernel) rfl hst hlog
    fun w _ => ?_
  clear hst hlog
  -- The header.
  refine spec_bind (spec_const _) fun one => spec_bind (spec_const _) fun z => spec_bind (spec_readCellsSP _ _ _) fun h0 =>
    spec_bind (spec_const _) fun k4 => spec_bind (spec_readCellsSP _ _ _) fun rgs => spec_bind (spec_const _) fun k9 =>
    spec_bind (spec_readCellsSP _ _ _) fun h9 => spec_bind (spec_const _) fun k18 =>
    spec_bind (spec_readCellsSP _ _ _) fun lay => spec_bind (spec_const _) fun k21 => spec_bind (spec_readCellsSP _ _ _) fun hgt =>
    spec_bind (spec_const _) fun k22 => spec_bind (spec_readCellsSP _ _ _) fun cal => spec_bind (spec_orAllSP _) fun big =>
    spec_bind (spec_orAllSP _) fun lens => spec_bind (spec_bit0 _) fun gapped => spec_bind (spec_shl _ _) fun wo => ?_
  refine spec_bind (spec_const _) fun q1 => spec_bind (spec_ltu _ _) fun q2 => spec_bind (spec_isZero _) fun t1 =>
    spec_bind (spec_ltu _ _) fun q3 => spec_bind (spec_isZero _) fun t2 => spec_bind (spec_const _) fun q4 =>
    spec_bind (spec_ltu _ _) fun q5 => spec_bind (spec_isZero _) fun t3 => spec_bind (spec_const _) fun q6 =>
    spec_bind (spec_ltu _ _) fun t4 => spec_bind (spec_shr _ _) fun q7 => spec_bind (spec_neZero _) fun t5 =>
    spec_bind (spec_shr _ _) fun q8 => spec_bind (spec_neZero _) fun t6 => spec_bind (spec_shr _ _) fun q9 =>
    spec_bind (spec_neZero _) fun t7 => spec_bind (spec_const _) fun q10 => spec_bind (spec_and _ _) fun q11 =>
    spec_bind (spec_neZero _) fun q12 => spec_bind (spec_and _ _) fun t8 => spec_bind (spec_const _) fun q13 =>
    spec_bind (spec_ltu _ _) fun q14 => spec_bind (spec_isZero _) fun t9 => spec_bind (spec_const _) fun q15 =>
    spec_bind (spec_add _ _) fun q16 => spec_bind (spec_ltu _ _) fun t10 => spec_bind (spec_orAllSP _) fun t =>
    spec_bind (spec_trapIf _) fun _ => ?_
  -- The window and the tables' first rows.
  refine spec_bind (spec_add _ _) fun p1 => spec_bind (spec_consRead _ _) fun hr => spec_bind (spec_consRead _ _) fun h1 =>
    spec_bind (spec_add _ _) fun p2 => spec_bind (spec_consRead _ _) fun se => spec_bind (spec_add _ _) fun g01 =>
    spec_bind (spec_ltu _ _) fun y1 => spec_bind (spec_shl _ _) fun g02 => spec_bind (spec_shl _ _) fun g03 =>
    spec_bind (spec_add _ _) fun g04 => spec_bind (spec_ltu _ _) fun y2 => spec_bind (spec_neZero _) fun g05 =>
    spec_bind (spec_add _ _) fun g06 => spec_bind (spec_xor _ _) fun g07 => spec_bind (spec_neZero _) fun g08 =>
    spec_bind (spec_and _ _) fun y3 => spec_bind (spec_ltu _ _) fun g09 => spec_bind (spec_isZero _) fun y4 =>
    spec_bind (spec_ltu _ _) fun g10 => spec_bind (spec_isZero _) fun y5 => spec_bind (spec_const _) fun g11 =>
    spec_bind (spec_neqWordsSP _ _) fun y6 => spec_bind (spec_orAllSP _) fun u1 => spec_bind (spec_trapIf _) fun _ => ?_
  -- The program's digest and the tables.
  refine spec_bind (spec_shl _ _) fun rt1 => spec_bind (spec_add _ _) fun rtg => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun sd =>
    spec_bind (spec_readCellsSP _ _ _) fun r0c => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun tpd =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun pd => spec_bind (spec_callRow0 _ _ _ _ _) fun ot =>
    spec_bind (spec_callRow0 _ _ _ _ _) fun nt => spec_bind (spec_callRow0 _ _ _ _ _) fun dt => ?_
  -- The entry state's digest and the configuration.
  refine spec_bind (spec_const _) fun dR => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun r0 =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun r1 => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun r2 =>
    spec_bind (spec_xor _ _) fun v1 => spec_bind (spec_isZero _) fun v2 => spec_bind (spec_const _) fun v3 =>
    spec_bind (spec_xor _ _) fun v4 => spec_bind (spec_isZero _) fun v5 => spec_bind (spec_or _ _) fun man =>
    spec_bind (spec_const _) fun b1 => spec_bind (spec_const _) fun b2 => spec_bind (spec_mux _ _ _) fun b3 =>
    spec_bind (spec_mux _ _ _) fun bmp => spec_bind (spec_hashAlloc _ _ _ _ _) fun c => spec_bind (spec_shl _ _) fun rr4 =>
    spec_bind (spec_add _ _) fun rob => spec_bind (spec_hashAlloc _ _ _ _ _) fun c' => spec_bind (spec_add _ _) fun wva =>
    spec_bind (spec_consAlloc _ _ _) fun c'' => spec_bind (spec_and _ _) fun e1 => spec_bind (spec_addK _ _) fun e2 =>
    spec_bind (spec_addK _ _) fun e3 => spec_bind (spec_neqWordsSP _ _) fun u2 => spec_bind (spec_trapIf _) fun _ => ?_
  -- The run.
  refine spec_bind (spec_shl _ _) fun f1 => spec_bind (spec_add _ _) fun opB => spec_bind (spec_shl _ _) fun f2 =>
    spec_bind (spec_add _ _) fun rEnd => spec_bind (spec_add _ _) fun first => spec_bind (spec_consRead _ _) fun di =>
    spec_bind (spec_shr _ _) fun f3 => spec_bind (spec_const _) fun f4 => spec_bind (spec_and _ _) fun reg =>
    spec_bind (spec_callC _ _ _ _ _) fun out => spec_bind (spec_hashRead _ _) fun fin => spec_bind (spec_addK _ _) fun g1 =>
    spec_bind (spec_consRead _ _) fun nx => spec_bind (spec_addK _ _) fun g2 => spec_bind (spec_add _ _) fun g3 =>
    spec_bind (spec_neqWordsSP _ _) fun u3 => spec_bind (spec_ltu _ _) fun u4 => spec_bind (spec_orAllSP _) fun u5 =>
    spec_bind (spec_trapIf _) fun _ => ?_
  -- The records' digest, the touched words and the root.
  refine spec_bind (spec_const _) fun kC => spec_bind (spec_const _) fun dC => spec_bind (spec_callC _ _ _ _ _) fun tp =>
    spec_bind (spec_hashRead _ _) fun td => spec_bind (spec_const _) fun dC' =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun cd => spec_bind (spec_neZero _) fun hasD => spec_bind (spec_const _) fun kD =>
    spec_bind (spec_callC _ _ _ _ _) fun top => spec_bind (spec_hashRead _ _) fun dw => ?_
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine spec_bind (spec_mux _ _ _) fun dd0 => spec_bind (spec_mux _ _ _) fun dd1 => spec_bind (spec_mux _ _ _) fun dd2 =>
    spec_bind (spec_mux _ _ _) fun dd3 => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun prd =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun dcd => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun ald =>
    spec_bind (spec_const _) fun dS => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun rt =>
    spec_bind (spec_const _) fun k29 => spec_bind (spec_readCellsSP _ _ _) fun slt =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun sr =>
    spec_mono (spec_hashAlloc _ _ _ _ _) fun ret => ?_
  intro eret esr eslt ek29 ert edS eald edcd eprd edd3 edd2 edd1 edd0 edw etop ekD ehasD ecd edC' etd etp edC ekC hT5 eu5 eu4 eu3 eg3 eg2 enx eg1 efin eout ereg ef4 ef3 edi
    efirst erEnd ef2 eopB ef1 hT4 eu2 ee3 ee2 ee1 ec'' ewva ec' erob err4 ec ebmp eb3 eb2 eb1 eman ev5 ev4 ev3 ev2 ev1 er2 er1 er0 edR edt ent eot
    epd etpd er0c esd ertg ert1 hT2 eu1 ey6 eg11 ey5 eg10 ey4 eg09 ey3 eg08 eg07 eg06 eg05 ey2 eg04 eg03 eg02 ey1 eg01 ese ep2 eh1 ehr
    ep1 hT1 et et10 eq16 eq15 et9 eq14 eq13 et8 eq12 eq11 eq10 et7 eq9 et6 eq8 et5
    eq7 et4 eq6 et3 eq5 eq4 et2 eq3 et1 eq2 eq1 ewo egapped elens ebig ecal ek22 ehgt ek21 elay ek18 eh9 ek9 ergs ek4 eh0 ez eone
  dsimp only at *
  have hone : (w one).getLsbD 0 = true := by rw [eone]; rfl
  have rd : ∀ {l : List Nat} {c n : Nat} {k : BitVec 64}, w c = k → (l.length = 2 * n ∧ ∀ m d, m < 2 * n → w (l.getD m d) =
      if (w one).getLsbD 0 then cellW mem (w c) m else 0#64) → ∀ m d, m < 2 * n → w (l.getD m d) = cellW mem k m :=
    fun hk h m d hm => by rw [h.2 m d hm, ite_eq_left hone, hk]
  -- The header's words.
  have xver : w (h0.getD 1 z) = (mem 0#64).2 := rd ez eh0 1 z (by decide)
  have xent : w (h0.getD 2 z) = (mem 1#64).1 := rd ez eh0 2 z (by decide)
  have xn : w (h0.getD 3 z) = (mem 1#64).2 := rd ez eh0 3 z (by decide)
  have xcb : w (h0.getD 4 z) = (mem 2#64).1 := rd ez eh0 4 z (by decide)
  have xrl : w (h0.getD 6 z) = (mem 3#64).1 := rd ez eh0 6 z (by decide)
  have xtp : w (h0.getD 7 z) = (mem 3#64).2 := rd ez eh0 7 z (by decide)
  have xnd : w (h9.getD 0 z) = (mem 9#64).1 := rd ek9 eh9 0 z (by decide)
  have xrc : w (h9.getD 1 z) = (mem 9#64).2 := rd ek9 eh9 1 z (by decide)
  have xno : w (h9.getD 2 z) = (mem 10#64).1 := rd ek9 eh9 2 z (by decide)
  have xdc : w (h9.getD 3 z) = (mem 10#64).2 := rd ek9 eh9 3 z (by decide)
  have xbd : w (h9.getD 6 z) = (mem 12#64).1 := rd ek9 eh9 6 z (by decide)
  have xtb : w (h9.getD 7 z) = (mem 12#64).2 := rd ek9 eh9 7 z (by decide)
  have xtv : w (lay.getD 0 z) = (mem 18#64).1 := rd ek18 elay 0 z (by decide)
  have xrv : w (lay.getD 1 z) = (mem 18#64).2 := rd ek18 elay 1 z (by decide)
  have xgp : w (lay.getD 2 z) = (mem 19#64).1 := rd ek18 elay 2 z (by decide)
  have xsk : w (lay.getD 3 z) = (mem 19#64).2 := rd ek18 elay 3 z (by decide)
  have xhp : w (lay.getD 4 z) = (mem 20#64).1 := rd ek18 elay 4 z (by decide)
  have xin : w (lay.getD 5 z) = (mem 20#64).2 := rd ek18 elay 5 z (by decide)
  have xhg : w (hgt.getD 0 z) = (mem 21#64).1 := rd ek21 ehgt 0 z (by decide)
  have xct : w (cal.getD 0 z) = (mem 22#64).1 := rd ek22 ecal 0 z (by decide)
  have xcn : w (cal.getD 1 z) = (mem 22#64).2 := rd ek22 ecal 1 z (by decide)
  have xpc2 : w (cal.getD 2 z) = (mem 23#64).1 := rd ek22 ecal 2 z (by decide)
  have xen : w (cal.getD 3 z) = (mem 23#64).2 := rd ek22 ecal 3 z (by decide)
  have xtd : w (cal.getD 4 z) = (mem 24#64).1 := rd ek22 ecal 4 z (by decide)
  have xhd : w (cal.getD 6 z) = (mem 25#64).1 := rd ek22 ecal 6 z (by decide)
  have xrw : w (cal.getD 7 z) = (mem 25#64).2 := rd ek22 ecal 7 z (by decide)
  have xctg : w (cal.getD 8 z) = (mem 26#64).1 := rd ek22 ecal 8 z (by decide)
  have xrtg : w (cal.getD 9 z) = (mem 26#64).2 := rd ek22 ecal 9 z (by decide)
  have xrr : w (cal.getD 10 z) = (mem 27#64).1 := rd ek22 ecal 10 z (by decide)
  have xfl : w (cal.getD 11 z) = (mem 27#64).2 := rd ek22 ecal 11 z (by decide)
  have xwl : w (cal.getD 12 z) = (mem 28#64).1 := rd ek22 ecal 12 z (by decide)
  have xst : w (cal.getD 13 z) = (mem 28#64).2 := rd ek22 ecal 13 z (by decide)
  have xsl : ∀ m d, m < 4 → w (slt.getD m d) = cellW mem 29#64 m := fun m d hm => rd ek29 eslt m d hm
  have xrg : ∀ i < 10, w (rgs.getD i z) = regsOf mem (i + 1) := fun i hi => rd ek4 ergs i z (by omega)
  clear rd eh0 eh9 elay ehgt ecal ergs eslt
  -- The ranges.
  have T1 := orAll_off et hT1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at T1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := T1
  have srl31 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 31).eval x = x >>> 31 := fun _ => rfl
  have srl32 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 32).eval x = x >>> 32 := fun _ => rfl
  have sll2 : ∀ x : BitVec 64, (WordCompile.ShiftOp.sll 2).eval x = x <<< 2 := fun _ => rfl
  have sll6 : ∀ x : BitVec 64, (WordCompile.ShiftOp.sll 6).eval x = x <<< 6 := fun _ => rfl
  have srl1 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 1).eval x = x >>> 1 := fun _ => rfl
  have sll1 : ∀ x : BitVec 64, (WordCompile.ShiftOp.sll 1).eval x = x <<< 1 := fun _ => rfl
  have hbig := eq_of_off et6 o6
  rw [eq8, srl31, ebig] at hbig
  have hbig := orWords_shift hbig
  simp only [List.map_cons, List.map_nil, xent, xn, xcb, xrl, xtp, xnd, xrc, xno, xdc, xtb, xct, xcn, xpc2, xen, xhd, xrw, xctg, xrtg, xrr,
    xfl, xwl, xst] at hbig
  have hlens := eq_of_off et7 o7
  rw [eq9, srl32, elens] at hlens
  have hlens := orWords_shift hlens
  simp only [List.map_cons, List.map_nil, xsk, xhp, xin] at hlens
  have hbud := eq_of_off et5 o5
  rw [eq7, srl31, xbd] at hbud
  -- The window and the first rows.
  have T2 := orAll_off eu1 hT2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at T2
  obtain ⟨m1', m2', m3', m4', m5', m6'⟩ := T2
  rw [hone] at ehr eh1 ese
  simp only [↓reduceIte] at ehr eh1 ese
  have hwo : w wo = (mem 27#64).2 <<< 6 := by rw [ewo, sll6, xfl]
  rw [ey6, maskBit] at m6'
  simp only [List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq] at m6'
  obtain ⟨htrap, hroot1, hstart1⟩ := m6'
  rw [xtd, eg11] at htrap
  rw [eh1.1, xhd, eone] at hroot1
  rw [ese.1, ep2, xpc2, xst, xent] at hstart1
  have hok : SparseHeader mem := by
    refine { ver := ?_, entry := ?_, gaps := ?_, table := ?_, budget := shr_small hbud, small := fun v hv => shr_small (hbig v hv)
             lens := fun v hv => shr_small (hlens v hv), gapped := fun hg => ?_, ro := ?_, roEnd := ?_, winIn := ?_, winRows := ?_
             winHead := fun hw => ?_, rows := ?_, start := ?_, trap := htrap, root := hroot1, entryAt := hstart1 }
    · have := lt_of_ne eq2 (ne_of_off et1 o1)
      rwa [xver, eq1] at this
    · have := lt_of_ne eq3 (ne_of_off et2 o2)
      rwa [xent, xn] at this
    · have := lt_of_ne eq5 (ne_of_off et3 o3)
      rwa [xgp, eq4] at this
    · have := nlt_of_off et4 o4
      rw [xrc, eq6] at this
      have h23 : (saltCell + 2#64).toNat = 31 := by decide
      omega
    · rw [et8, BitVec.getLsbD_and, egapped, maskBit, xgp, hg, Bool.true_and] at o8
      have := eq_of_off eq12 o8
      rwa [eq11, xsk, eq10] at this
    · have := lt_of_ne eq14 (ne_of_off et9 o9)
      rwa [xrv, eq13] at this
    · have := nlt_of_off et10 o10
      rw [eq16, eq15, xrv, xrl] at this
      exact Nat.le_of_not_lt this
    · have := nlt_of_off ey1 m1'
      rw [eg01, hwo, xrl, xwl] at this
      exact Nat.le_of_not_lt this
    · have := nlt_of_off ey2 m2'
      rw [eg02, eg04, eg03, sll6, sll6, xrw, xrr, xwl] at this
      exact Nat.le_of_not_lt this
    · have hw' : w (cal.getD 12 z) ≠ 0#64 := by rw [xwl]; exact hw
      rw [ey3, BitVec.getLsbD_and, eg05, maskBit, decide_eq_true hw', Bool.true_and] at m3'
      have := eq_of_off eg08 m3'
      rw [eg07, BitVec.xor_eq_zero_iff, eg06, ehr.1, ep1, xhd, xrr, xrtg, xfl] at this
      exact this
    · have := lt_of_ne eg09 (ne_of_off ey4 m4')
      rwa [eone, xrw] at this
    · have := lt_of_ne eg10 (ne_of_off ey5 m5')
      rwa [xst, xen] at this
  refine ⟨hok, ?_⟩
  -- The configuration.
  rw [eu2, maskBit] at hT4
  simp only [List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq] at hT4
  obtain ⟨hc2, hc4, hc0⟩ := hT4
  rw [ee2] at hc2
  rw [ee3] at hc4
  rw [ee1, eone, ez] at hc0
  have hc20 : (w c + 2#64) &&& 1#64 = 0#64 := by
    have h2 := congrArg BitVec.toNat hc0
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and] at h2 ⊢
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod] at h2 ⊢
    omega
  obtain ⟨m0, m1⟩ := ec hone
  obtain ⟨m2, m3⟩ := ec' hone
  have m4 := ec'' hone
  rw [even_xor hc0, xtv] at m1
  rw [hc2, even_xor hc20, BitVec.add_assoc, erob, err4, sll2, xcb, xrr, xwl] at m3
  rw [hc2, xtp, xrc] at m2
  rw [hc4, ewva, hwo, xrv, xct] at m4
  rw [xdc, xn] at m0
  have hbump : w bmp = bumpOf mem := by
    have h1 : (w v2).getLsbD 0 = decide ((mem 0#64).2 = 1#64) := by
      rw [ev2, maskBit, decide_eq_decide, ev1, xver, eone, BitVec.xor_eq_zero_iff]
    have h2 : (w v5).getLsbD 0 = decide ((mem 0#64).2 = 2#64) := by
      rw [ev5, maskBit, decide_eq_decide, ev4, xver, ev3, BitVec.xor_eq_zero_iff]
    have h3 : (w gapped).getLsbD 0 = (mem 19#64).1.getLsbD 0 := by rw [egapped, maskBit, xgp]
    have h4 : (w man).getLsbD 0 = (decide ((mem 0#64).2 = 1#64) || decide ((mem 0#64).2 = 2#64)) := by
      rw [eman, BitVec.getLsbD_or, h1, h2]
    rw [ebmp, eb3, eb2, eb1, ez]
    unfold bumpOf
    simp only [h3, h4, Bool.or_eq_true, decide_eq_true_eq]
  rw [hbump] at m1
  -- The digests.
  obtain ⟨s0, s1, s2, s3, rfl, esd⟩ := esd
  obtain ⟨esd, qsd⟩ := esd hone
  obtain ⟨t0, t1', t2', t3', rfl, etpd⟩ := etpd
  obtain ⟨etpd, qtpd⟩ := etpd hone
  obtain ⟨pd0, pd1, pd2, pd3, rfl, epd⟩ := epd
  obtain ⟨epd, qpd⟩ := epd hone
  obtain ⟨i0, i1, i2, i3, rfl, er0⟩ := er0
  obtain ⟨er0, qr0⟩ := er0 hone
  obtain ⟨j0, j1, j2, j3, rfl, er1⟩ := er1
  obtain ⟨er1, qr1⟩ := er1 hone
  obtain ⟨l0, l1, l2, l3, rfl, er2⟩ := er2
  obtain ⟨er2, qr2⟩ := er2 hone
  obtain ⟨n0, n1, n2, n3, rfl, ecd⟩ := ecd
  obtain ⟨ecd, qcd⟩ := ecd hone
  obtain ⟨pr0, pr1, pr2, pr3, rfl, eprd⟩ := eprd
  obtain ⟨eprd, qprd⟩ := eprd hone
  obtain ⟨dc0, dc1, dc2, dc3, rfl, edcd⟩ := edcd
  obtain ⟨edcd, qdcd⟩ := edcd hone
  obtain ⟨al0, al1, al2, al3, rfl, eald⟩ := eald
  obtain ⟨eald, qald⟩ := eald hone
  obtain ⟨y0, y1, y2, y3, rfl, ert⟩ := ert
  obtain ⟨ert, qrt⟩ := ert hone
  obtain ⟨sr0, sr1, sr2, sr3, rfl, esr⟩ := esr
  obtain ⟨esr, qsr⟩ := esr hone
  simp only [List.getD_cons_zero, List.getD_cons_succ] at er1 er2 qr1 qr2 epd qpd
  have four : ∀ {a b c d : Nat} {p : BitVec 64}, (w a = (mem p).1 ∧ w b = (mem p).2 ∧ w c = (mem (p ^^^ 1#64)).1 ∧
      w d = (mem (p ^^^ 1#64)).2) → dig4 w a b c d = rec4 mem p := fun ⟨h1, h2, h3, h4⟩ => by
    unfold dig4 rec4; rw [h1, h2, h3, h4]
  have dfin := four (efin hone)
  have dtd := four (etd hone)
  have hseed : (dig4 w (cal.getD 8 z) (h0.getD 1 z) (h0.getD 3 z) (h0.getD 2 z),
      dig4 w (h0.getD 6 z) (lay.getD 0 z) (lay.getD 1 z) rtg) = seedAt mem := by
    unfold dig4 seedAt; rw [xctg, xver, xn, xent, xrl, xtv, xrv, ertg, ert1, sll1, xrtg, xgp]
  rw [hseed] at qsd
  have esd : dig4 w s0 s1 s2 s3 = H (seedAt mem).1 (seedAt mem).2 := by rw [esd, ← hseed]
  have rp : ∀ m d, m < 8 → w (r0c.getD m d) = cellW mem (mem 2#64).1 m := fun m d hm => by
    rw [er0c.2 m d hm, ite_eq_left hone, xcb]
  have htopP : (dig4 w (r0c.getD 0 z) (r0c.getD 1 z) (r0c.getD 2 z) (r0c.getD 3 z),
      dig4 w (r0c.getD 4 z) (r0c.getD 5 z) (r0c.getD 6 z) (r0c.getD 7 z)) = payAt mem (mem 2#64).1 := by
    unfold dig4
    rw [rp 0 z (by decide), rp 1 z (by decide), rp 2 z (by decide), rp 3 z (by decide), rp 4 z (by decide), rp 5 z (by decide),
      rp 6 z (by decide), rp 7 z (by decide)]
    rfl
  rw [htopP] at qtpd
  have etpd : dig4 w t0 t1' t2' t3' = H (payAt mem (mem 2#64).1).1 (payAt mem (mem 2#64).1).2 := by rw [etpd, ← htopP]
  rw [esd, etpd] at epd qpd
  have hcalls : dig4 w (cal.getD 1 z) dC' z z = (callsBlock (rec4 mem (w tp)) (mem 22#64).2).2 := by
    unfold dig4 callsBlock; rw [xcn, edC', ez]; rfl
  rw [dtd, hcalls] at ecd qcd
  have g0 : dig4 w dR (rgs.getD 0 z) (rgs.getD 1 z) (rgs.getD 2 z) = (domSbpfRegs, regsOf mem 1, regsOf mem 2, regsOf mem 3) := by
    unfold dig4; rw [edR, xrg 0 (by decide), xrg 1 (by decide), xrg 2 (by decide)]
  have g1' : dig4 w (rgs.getD 3 z) (rgs.getD 4 z) (rgs.getD 5 z) (rgs.getD 6 z) =
      (regsOf mem 4, regsOf mem 5, regsOf mem 6, regsOf mem 7) := by
    unfold dig4; rw [xrg 3 (by decide), xrg 4 (by decide), xrg 5 (by decide), xrg 6 (by decide)]
  have g2' : dig4 w (rgs.getD 7 z) (rgs.getD 8 z) (rgs.getD 9 z) z = (regsOf mem 8, regsOf mem 9, regsOf mem 10, 0#64) := by
    unfold dig4; rw [xrg 7 (by decide), xrg 8 (by decide), xrg 9 (by decide), ez]
  have g3' : dig4 w (lay.getD 3 z) (lay.getD 4 z) (lay.getD 5 z) (hgt.getD 0 z) =
      ((mem 19#64).2, (mem 20#64).1, (mem 20#64).2, (mem 21#64).1) := by unfold dig4; rw [xsk, xhp, xin, xhg]
  rw [g0, g1'] at er0 qr0
  rw [er0, g2'] at er1 qr1
  rw [er1, g3'] at er2 qr2
  -- The run's end.
  have T5 := orAll_off eu5 hT5
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at T5
  obtain ⟨p3, p4⟩ := T5
  rw [eu3, maskBit] at p3
  simp only [List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq] at p3
  have p4 := nlt_of_off eu4 p4
  obtain ⟨fn0, fn1, fn2, fn3⟩ := efin hone
  have hopB : w opB = (mem 9#64).2 + (mem 9#64).1 <<< 1 := by rw [eopB, ef1, sll1, xrc, xnd]
  have hrEnd : w rEnd = (mem 9#64).2 + (mem 9#64).1 <<< 1 + (mem 10#64).1 <<< 1 := by rw [erEnd, ef2, sll1, xno, hopB]
  have hfirst : w first = (mem 10#64).2 + (mem 28#64).2 := by rw [efirst, xdc, xst]
  rw [hone] at edi enx
  simp only [↓reduceIte] at edi enx
  rw [hfirst] at edi
  -- The boundary: which arm the dictionary takes.
  have hb : w hasD = maskOf (decide ((mem 9#64).1 ≠ 0#64)) := by
    rw [ehasD]; simp only [xnd]
  have hbit : (w hasD).getLsbD 0 = decide ((mem 9#64).1 ≠ 0#64) := by rw [hb, maskBit]
  have hdict : dig4 w dd0 dd1 dd2 dd3 = if (mem 9#64).1 ≠ 0#64 then rec4 mem (w top) else zeroD := by
    unfold dig4
    rw [edd0, edd1, edd2, edd3, hbit]
    by_cases hd : (mem 9#64).1 = 0#64
    · rw [decide_eq_false (fun h => h hd)]
      simp only [Bool.false_eq_true, ↓reduceIte, ez, hd, ne_eq, not_true_eq_false]; rfl
    · obtain ⟨g0, g1, g2, g3⟩ := edw (by rw [hbit]; exact decide_eq_true hd)
      rw [decide_eq_true hd]
      simp only [↓reduceIte, g0, g1, g2, g3, ne_eq, hd, not_false_eq_true]; rfl
  simp only [List.getD_cons_zero, List.getD_cons_succ] at eprd qprd edcd qdcd eald qald ert qrt esr qsr eret
  rw [epd, er2] at eprd qprd
  rw [hdict, ecd] at edcd qdcd
  rw [eprd, edcd] at eald qald
  have hlast : dig4 w dS fin.1 fin.2.1 (h9.getD 0 z) = (domSparse, (rec4 mem (w out)).1, (rec4 mem (w out)).2.1, (mem 9#64).1) := by
    unfold dig4; rw [edS, fn0, fn1, xnd]; rfl
  rw [eald, hlast] at ert qrt
  have hsalt : dig4 w (slt.getD 0 z) (slt.getD 1 z) (slt.getD 2 z) (slt.getD 3 z) = saltAt mem := by
    unfold dig4; rw [xsl 0 z (by decide), xsl 1 z (by decide), xsl 2 z (by decide), xsl 3 z (by decide)]; rfl
  rw [ert, hsalt] at esr qsr
  obtain ⟨ot1, ot2, hot⟩ := eot hone
  obtain ⟨dt1, dt2, hdt⟩ := edt hone
  obtain ⟨nt1, nt2, hnt⟩ := ent hone
  obtain ⟨tp1, tp2, htp⟩ := etp hone
  obtain ⟨ou1, ou2, hou⟩ := eout hone
  refine ⟨w ot, w nt, w dt, ?_, ?_, ?_, qsd, qtpd, qpd, w c, w out, w tp, w top,
    ⟨⟨m0, m1, m2, m3, m4⟩, ?_, ?_, ?_, ?_⟩, ?_, fun hd => ?_, ?_, qsr, ?_, qcd, ?_⟩
  · have := RunsTo.of_call hot
    simpa only [ez, xver, List.map_cons, List.map_nil, xtb] using this
  · have := RunsTo.of_call hnt
    simpa only [eone, xrw, List.map_cons, List.map_nil, xhd, xcb, xrr] using this
  · have := RunsTo.of_call hdt
    simpa only [ez, xen, List.map_cons, List.map_nil, xpc2, xhd, xcb, xtb, xdc, xn, xrw, xctg] using this
  · have := RunsTo.of_call hou
    rw [ereg, ef4, ef3, srl1, hfirst, ez, edi.1] at this
    simp only [List.map_cons, List.map_nil, List.map_append, List.cons_append, List.nil_append, List.map_map, ez, hopB, edi.1,
      edi.2] at this
    have hrm : (List.range 10).map (w ∘ fun i => rgs.getD i z) = (List.range 10).map fun i => regsOf mem (i + 1) :=
      List.map_congr_left fun i hi => xrg i (List.mem_range.1 hi)
    rw [hrm] at this
    exact this
  · show (mem (w out ^^^ 1#64)).1 = _
    rw [← fn2, p3.1, hrEnd]
  · show (mem ((mem (w out ^^^ 1#64)).2 + 4#64)).2 + 1#64 = _
    rw [← fn3, ← eg1, ← enx.2, ← eg2, p3.2, eg3, xct, xcn]
  · show (mem (w out)).2.toNat ≤ _
    rw [← fn1, ← xbd]; exact Nat.le_of_not_lt p4
  · have := RunsTo.of_call htp
    simp only [ekC, ez, xcn, xct, edC, List.map_cons, List.map_nil] at this
    exact this
  · obtain ⟨to1, to2, hto⟩ := etop (by rw [hb, maskBit]; exact decide_eq_true hd)
    have := RunsTo.of_call hto
    show RunsTo b mem sponge K _ _ _ ([0#64] ++ List.replicate 4 0#64 ++ _) _
    simpa only [ekD, ez, xnd, xrc, hrEnd, List.map_cons, List.map_nil, List.map_append, List.map_replicate] using this
  · have : rec4 mem (w ret) = dig4 w sr0 sr1 sr2 sr3 := by
      obtain ⟨r1', r2'⟩ := eret hone
      unfold rec4 dig4; rw [r1', r2']
    rw [this, esr]
    rfl
  · simp only [sparseRootBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨qprd, qdcd, qald, qrt⟩
  · simp only [regsBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨qr0, qr1, qr2⟩

/-- `sparse_entry_spec` for an execution of the book. -/
theorem sparse_entry_of_run {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    (hb : IsRegion b sparseEntrySrc) {K : Nat} {a0 a1 ret : BitVec 64} (h : RunsTo b mem sponge (K + 1) 0#64 a0 a1 [] ret) :
    SparseHeader mem ∧ SparseRuns b mem sponge H K ret := by
  have hid : sparseEntrySrc.regionId = 0 := by
    unfold sparseEntrySrc SP.region; exact PanZk.Zkvm.TransparentRun.regionC_regionId _ _ _ _ _
  have h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 sparseEntrySrc.regionId) a0 a1 [] ret := by rw [hid]; exact h
  obtain ⟨_, fi', rs, _, e1, e3, hq⟩ := h.inv hb
  exact e1 ▸ sparse_entry_spec hH e3 fun q hq' => (hq q hq').1

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms PanZk.Zkvm.SbpfSparseSound.sparse_entry_spec

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Settle

/-!
# `PanZk.Zkvm.SbpfChipletSound.Entry`: what the entry region binds and starts

`EntrySpec`: the header a run's arena holds is within the ranges the tables need; the program's chain, the
opcode table, the decoder, the first instruction, the call records' chain and the dictionary were run from
it; and the returned record is the settled root of what those runs returned. `entry_spec`: a lane of
`sbpf_entry` that does not trap has checked all of it.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfChiplets (entrySrc rCodeHash rOpTab rDecode rDict callTapeCell domSbpfCalls)
open PanZk.Zkvm.GigacircuitSparseRam
open PanZk.Zkvm.SbpfWordSem (Dig domCalls)

set_option autoImplicit false

/-- The number of cells the code takes. -/
def codePairsOf (mem : Heap) : BitVec 64 := ((mem 1#64).2 + 1#64) >>> 1

/-- The number of cells the read-only bytes take. -/
def roPairsOf (mem : Heap) : BitVec 64 := ((mem 3#64).1 + 15#64) >>> 4

/-- `r1 .. r10` of the header. -/
def regsOf (mem : Heap) (i : Nat) : BitVec 64 := cellW mem 4#64 (i - 1)

/-- The frame pointer's advance on a call, from the version and the gaps of the header. -/
def bumpOf (mem : Heap) : BitVec 64 :=
  if (mem 0#64).2 = 1#64 ∨ (mem 0#64).2 = 2#64 then 0#64 else if (mem 19#64).1.getLsbD 0 then 8192#64 else 4096#64

def seedOf (mem : Heap) : Dig × Dig :=
  seedBlock (mem 0#64).2 (mem 1#64).2 (mem 1#64).1 (mem 3#64).1 (mem 18#64).1 (mem 18#64).2 (mem 19#64).1

/-- The ranges the entry region checks of the header. -/
structure HeaderOk (mem : Heap) : Prop where
  ver : (mem 0#64).2.toNat < 4
  entry : (mem 1#64).1.toNat < (mem 1#64).2.toNat
  gaps : (mem 19#64).1.toNat < 2
  table : 22 < (mem 9#64).2.toNat
  budget : (mem 12#64).1.toNat < 2 ^ 31
  small : ∀ v ∈ [(mem 1#64).1, (mem 1#64).2, (mem 2#64).1, (mem 2#64).2, (mem 3#64).1, (mem 3#64).2, (mem 9#64).1, (mem 9#64).2,
    (mem 10#64).1, (mem 10#64).2, (mem 12#64).2, (mem 22#64).1, (mem 22#64).2], v.toNat < 2 ^ 31
  lens : ∀ v ∈ [(mem 19#64).2, (mem 20#64).1, (mem 20#64).2], v.toNat < 2 ^ 32
  gapped : (mem 19#64).1.getLsbD 0 = true → (mem 19#64).2 &&& 0x80000FFF#64 = 0#64
  ro : (mem 18#64).2.toNat < 2 ^ 33
  roEnd : ((mem 18#64).2 + (mem 3#64).1).toNat ≤ 2 ^ 33
  roBase : (mem 2#64).2 = (mem 2#64).1 + codePairsOf mem

/-- What the entry region ran, and the record it returns. -/
def EntryRuns (b : SemBook) (mem : Heap) (sponge : SpongeRel) (H : Dig → Dig → Dig) (K : Nat) (ret : BitVec 64) : Prop :=
  let seed := H (seedOf mem).1 (seedOf mem).2
  let recEnd := (mem 9#64).2 + (mem 9#64).1 <<< 1 + (mem 10#64).1 <<< 1
  ∃ p q1 q2 c out t top : BitVec 64, ∃ bus : SbpfHash384,
    RunsTo b mem sponge K (BitVec.ofNat 64 rCodeHash) 0#64 (codePairsOf mem + roPairsOf mem)
      [(mem 2#64).1, seed.1, seed.2.1, seed.2.2.1, seed.2.2.2] p ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 [(mem 12#64).2] q1 ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) 0#64 (mem 1#64).2 [(mem 2#64).1, (mem 12#64).2, (mem 10#64).2] q2 ∧
    (mem c = ((mem 10#64).2, (mem 1#64).2) ∧ mem (c + 1#64) = ((mem 18#64).1, bumpOf mem) ∧
      mem (c + 2#64) = ((mem 3#64).2, (mem 9#64).2) ∧ mem (c + 3#64) = ((mem 2#64).2, (mem 3#64).1) ∧
      mem (c + 4#64) = ((mem 18#64).2, (mem 22#64).1)) ∧
    (let cell := (mem 10#64).2 + (mem 1#64).1;
      RunsTo b mem sponge K ((mem cell).1 >>> 1 &&& 31#64) cell 0#64
        (0#64 :: (List.range 10).map (fun i => regsOf mem (i + 1)) ++
          [0#64, (mem 9#64).2 + (mem 9#64).1 <<< 1, c, (mem cell).1, (mem cell).2]) out) ∧
    (let fin := rec4 mem out;
      fin.2.2.1 = recEnd ∧ (mem (fin.2.2.2 + 4#64)).2 + 1#64 = (mem 22#64).1 + (mem 22#64).2 ∧
        fin.2.1.toNat ≤ (mem 12#64).1.toNat) ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rCodeHash) 0#64 (mem 22#64).2 [(mem 22#64).1, domCalls, 0#64, 0#64, 0#64] t ∧
    ((mem 9#64).1 ≠ 0#64 → RunsTo b mem sponge K (BitVec.ofNat 64 rDict) 0#64 (mem 9#64).1
      ([0#64] ++ List.replicate 8 0#64 ++ [1#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 0#64, (mem 9#64).2, (mem 11#64).1,
        recEnd]) top) ∧
    (let regs := regsDigest H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1;
      let pre := if (mem 9#64).1 ≠ 0#64 then rec4 mem (mem (mem top).1).1 else zeroD;
      let post := if (mem 9#64).1 ≠ 0#64 then rec4 mem (mem (mem top).1).2 else zeroD;
      let calls := H (rec4 mem t) (callsBlock (rec4 mem t) (mem 22#64).2).2;
      rec4 mem ret = rootOf H (rec4 mem p) regs pre post (mem 0#64).2 (rec4 mem out).1 (rec4 mem out).2.1 bus calls ∧
      (∀ x ∈ rootBlocks H (rec4 mem p) regs pre post (mem 0#64).2 (rec4 mem out).1 (rec4 mem out).2.1 bus calls, Queried H sponge x) ∧
      Queried H sponge (seedOf mem) ∧ Queried H sponge (callsBlock (rec4 mem t) (mem 22#64).2) ∧
      ∀ x ∈ regsBlocks H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1, Queried H sponge x)

section Rules
variable {E : RunEnv}

theorem spec_shr (a : Nat) (s : UInt8) : Spec E (SP.shr a s) fun n => E.w n = (WordCompile.ShiftOp.srl s).eval (E.w a) :=
  spec_emit _

/-- A mask of a zero test that is off. -/
theorem ne_of_off {x v : BitVec 64} (h : x = maskOf (decide (v = 0#64))) (ho : x.getLsbD 0 = false) : v ≠ 0#64 := by
  rw [h, maskBit] at ho; exact of_decide_eq_false ho

theorem eq_of_off {x v : BitVec 64} (h : x = maskOf (decide (v ≠ 0#64))) (ho : x.getLsbD 0 = false) : v = 0#64 := by
  rw [h, maskBit] at ho; exact Classical.not_not.1 (of_decide_eq_false ho)

theorem lt_of_ne {x : BitVec 64} {a b : Nat} (h : x = maskOf (decide (a < b))) (hx : x ≠ 0#64) : a < b := by
  by_cases hab : a < b
  · exact hab
  · rw [h, decide_eq_false hab] at hx; exact absurd rfl hx

theorem nlt_of_off {x : BitVec 64} {a b : Nat} (h : x = maskOf (decide (a < b))) (ho : x.getLsbD 0 = false) : ¬ a < b := by
  rw [h, maskBit] at ho; exact of_decide_eq_false ho

theorem shr_small {v : BitVec 64} {s : Nat} (h : v >>> s = 0#64) : v.toNat < 2 ^ s := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)).1 this

end Rules

/-- **`R_0`.** -/
theorem entry_spec {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge) {K : Nat}
    {a0 a1 fi : BitVec 64} {rs : List Reply} (hst : (evalSrc entrySrc a0 a1 fi [] rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc entrySrc a0 a1 fi [] rs).log, EnvLogOk mem sponge (Enters b mem sponge K) q) :
    HeaderOk mem ∧ EntryRuns b mem sponge H K (evalSrc entrySrc a0 a1 fi [] rs).ret := by
  unfold entrySrc SP.region at hst hlog ⊢
  refine evalSrc_spec (Q := fun ret => HeaderOk mem ∧ EntryRuns b mem sponge H K ret) (by decide +kernel) rfl hst hlog
    fun w _ => ?_
  clear hst hlog
  -- The header.
  refine spec_bind (spec_const _) fun one => spec_bind (spec_const _) fun z => spec_bind (spec_readCellsSP _ _ _) fun h0 =>
    spec_bind (spec_const _) fun k4 => spec_bind (spec_readCellsSP _ _ _) fun rgs => spec_bind (spec_const _) fun k9 =>
    spec_bind (spec_readCellsSP _ _ _) fun h9 => spec_bind (spec_const _) fun k13 => spec_bind (any_readCellsSP _ _ _) fun salt =>
    spec_bind (spec_const _) fun k15 => spec_bind (any_readCellsSP _ _ _) fun cbus => spec_bind (spec_const _) fun k18 =>
    spec_bind (spec_readCellsSP _ _ _) fun lay => spec_bind (spec_const _) fun k21 => spec_bind (spec_readCellsSP _ _ _) fun hgt =>
    spec_bind (spec_const _) fun k22 => spec_bind (spec_readCellsSP _ _ _) fun cal => spec_bind (spec_orAllSP _) fun big =>
    spec_bind (spec_orAllSP _) fun lens => spec_bind (spec_bit0 _) fun gapped => ?_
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
  -- The program's chain and the tables.
  refine spec_bind (spec_addK _ _) fun c1 => spec_bind (spec_shr _ _) fun cp => spec_bind (spec_addK _ _) fun c2 =>
    spec_bind (spec_shr _ _) fun rp => spec_bind (spec_add _ _) fun c3 => spec_bind (spec_neqWordsSP _ _) fun u1 =>
    spec_bind (spec_trapIf _) fun _ => spec_bind (spec_const _) fun dP => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun sd =>
    spec_bind (spec_add _ _) fun np => spec_bind (spec_callRow0 _ _ _ _ _) fun pp => spec_bind (spec_hashRead _ _) fun pd =>
    spec_bind (spec_callRow0 _ _ _ _ _) fun ot => spec_bind (spec_callRow0 _ _ _ _ _) fun dt => ?_
  -- The entry state's digest and the configuration.
  refine spec_bind (spec_const _) fun dR => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun r0 =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun r1 => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun r2 =>
    spec_bind (spec_xor _ _) fun v1 => spec_bind (spec_isZero _) fun v2 => spec_bind (spec_const _) fun v3 =>
    spec_bind (spec_xor _ _) fun v4 => spec_bind (spec_isZero _) fun v5 => spec_bind (spec_or _ _) fun man =>
    spec_bind (spec_const _) fun b1 => spec_bind (spec_const _) fun b2 => spec_bind (spec_mux _ _ _) fun b3 =>
    spec_bind (spec_mux _ _ _) fun bmp => spec_bind (spec_hashAlloc _ _ _ _ _) fun c => spec_bind (spec_hashAlloc _ _ _ _ _) fun c' =>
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
  -- The records' digest, the dictionary and the root.
  refine spec_bind (spec_const _) fun kC => spec_bind (spec_const _) fun dC => spec_bind (spec_callC _ _ _ _ _) fun tp =>
    spec_bind (spec_hashRead _ _) fun td => spec_bind (spec_const _) fun dC' =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun cd => spec_bind (spec_neZero _) fun hasD => spec_bind (spec_const _) fun kD =>
    spec_bind (spec_callC _ _ _ _ _) fun top => spec_bind (spec_settle hH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun sr =>
    spec_bind (spec_hashRead _ _) fun s4 => spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun rt =>
    spec_mono (spec_hashAlloc _ _ _ _ _) fun ret => ?_
  intro eret ert es4 esr etop ekD ehasD ecd edC' etd etp edC ekC hT5 eu5 eu4 eu3 eg3 eg2 enx eg1 efin eout ereg ef4 ef3 edi
    efirst erEnd ef2 eopB ef1 hT4 eu2 ee3 ee2 ee1 ec'' ec' ec ebmp eb3 eb2 eb1 eman ev5 ev4 ev3 ev2 ev1 er2 er1 er0 edR edt eot
    epd epp enp esd edP hT2 eu1 ec3 erp ec2 ecp ec1 hT1 et et10 eq16 eq15 et9 eq14 eq13 et8 eq12 eq11 eq10 et7 eq9 et6 eq8 et5
    eq7 et4 eq6 et3 eq5 eq4 et2 eq3 et1 eq2 eq1 egapped elens ebig ecal ek22 ehgt ek21 elay ek18 _ _ _ _ eh9 ek9 ergs ek4 eh0 ez eone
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
  have xrb : w (h0.getD 5 z) = (mem 2#64).2 := rd ez eh0 5 z (by decide)
  have xrl : w (h0.getD 6 z) = (mem 3#64).1 := rd ez eh0 6 z (by decide)
  have xtp : w (h0.getD 7 z) = (mem 3#64).2 := rd ez eh0 7 z (by decide)
  have xnd : w (h9.getD 0 z) = (mem 9#64).1 := rd ek9 eh9 0 z (by decide)
  have xrc : w (h9.getD 1 z) = (mem 9#64).2 := rd ek9 eh9 1 z (by decide)
  have xno : w (h9.getD 2 z) = (mem 10#64).1 := rd ek9 eh9 2 z (by decide)
  have xdc : w (h9.getD 3 z) = (mem 10#64).2 := rd ek9 eh9 3 z (by decide)
  have xpc : w (h9.getD 4 z) = (mem 11#64).1 := rd ek9 eh9 4 z (by decide)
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
  have xrg : ∀ i < 10, w (rgs.getD i z) = regsOf mem (i + 1) := fun i hi => rd ek4 ergs i z (by omega)
  clear rd eh0 eh9 elay ehgt ecal ergs
  -- The ranges.
  have T1 := orAll_off et hT1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at T1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := T1
  have srl31 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 31).eval x = x >>> 31 := fun _ => rfl
  have srl32 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 32).eval x = x >>> 32 := fun _ => rfl
  have srl4 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 4).eval x = x >>> 4 := fun _ => rfl
  have srl1 : ∀ x : BitVec 64, (WordCompile.ShiftOp.srl 1).eval x = x >>> 1 := fun _ => rfl
  have sll1 : ∀ x : BitVec 64, (WordCompile.ShiftOp.sll 1).eval x = x <<< 1 := fun _ => rfl
  have hbig := eq_of_off et6 o6
  rw [eq8, srl31, ebig] at hbig
  have hbig := orWords_shift hbig
  simp only [List.map_cons, List.map_nil, xent, xn, xcb, xrb, xrl, xtp, xnd, xrc, xno, xdc, xtb, xct, xcn] at hbig
  have hlens := eq_of_off et7 o7
  rw [eq9, srl32, elens] at hlens
  have hlens := orWords_shift hlens
  simp only [List.map_cons, List.map_nil, xsk, xhp, xin] at hlens
  have hbud := eq_of_off et5 o5
  rw [eq7, srl31, xbd] at hbud
  have hrb : (mem 2#64).2 = (mem 2#64).1 + codePairsOf mem := by
    rw [eu1, maskBit] at hT2
    simp only [List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false, bne_eq_false_iff_eq] at hT2
    rw [xrb, ec3, xcb, ecp, srl1, ec1, xn] at hT2
    exact hT2
  have hok : HeaderOk mem := by
    refine { ver := ?_, entry := ?_, gaps := ?_, table := ?_, budget := shr_small hbud, small := fun v hv => shr_small (hbig v hv)
             lens := fun v hv => shr_small (hlens v hv), gapped := fun hg => ?_, ro := ?_, roEnd := ?_, roBase := hrb }
    · have := lt_of_ne eq2 (ne_of_off et1 o1)
      rwa [xver, eq1] at this
    · have := lt_of_ne eq3 (ne_of_off et2 o2)
      rwa [xent, xn] at this
    · have := lt_of_ne eq5 (ne_of_off et3 o3)
      rwa [xgp, eq4] at this
    · have := nlt_of_off et4 o4
      rw [xrc, eq6] at this
      have h23 : (callTapeCell + 1#64).toNat = 23 := by decide
      omega
    · rw [et8, BitVec.getLsbD_and, egapped, maskBit, xgp, hg, Bool.true_and] at o8
      have := eq_of_off eq12 o8
      rwa [eq11, xsk, eq10] at this
    · have := lt_of_ne eq14 (ne_of_off et9 o9)
      rwa [xrv, eq13] at this
    · have := nlt_of_off et10 o10
      rw [eq16, eq15, xrv, xrl] at this
      exact Nat.le_of_not_lt this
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
  rw [hc2, even_xor hc20, BitVec.add_assoc, xrb, xrl] at m3
  rw [hc2, xtp, xrc] at m2
  rw [hc4, xrv, xct] at m4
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
  obtain ⟨i0, i1, i2, i3, rfl, er0⟩ := er0
  obtain ⟨er0, qr0⟩ := er0 hone
  obtain ⟨j0, j1, j2, j3, rfl, er1⟩ := er1
  obtain ⟨er1, qr1⟩ := er1 hone
  obtain ⟨l0, l1, l2, l3, rfl, er2⟩ := er2
  obtain ⟨er2, qr2⟩ := er2 hone
  obtain ⟨n0, n1, n2, n3, rfl, ecd⟩ := ecd
  obtain ⟨ecd, qcd⟩ := ecd hone
  obtain ⟨y0, y1, y2, y3, rfl, ert⟩ := ert
  obtain ⟨ert, qrt⟩ := ert hone
  simp only [List.getD_cons_zero, List.getD_cons_succ] at er1 er2 qr1 qr2 ert qrt eret
  have four : ∀ {a b c d : Nat} {p : BitVec 64}, (w a = (mem p).1 ∧ w b = (mem p).2 ∧ w c = (mem (p ^^^ 1#64)).1 ∧
      w d = (mem (p ^^^ 1#64)).2) → dig4 w a b c d = rec4 mem p := fun ⟨h1, h2, h3, h4⟩ => by
    unfold dig4 rec4; rw [h1, h2, h3, h4]
  have dfin := four (efin hone)
  have dtd := four (etd hone)
  have dpd := four (epd hone)
  have ds4 := four (es4 hone)
  have hseed : (dig4 w dP (h0.getD 1 z) (h0.getD 3 z) (h0.getD 2 z),
      dig4 w (h0.getD 6 z) (lay.getD 0 z) (lay.getD 1 z) (lay.getD 2 z)) = seedOf mem := by
    unfold dig4 seedOf seedBlock; rw [edP, xver, xn, xent, xrl, xtv, xrv, xgp]
  rw [hseed] at qsd
  have esd : dig4 w s0 s1 s2 s3 = H (seedOf mem).1 (seedOf mem).2 := by rw [esd, ← hseed]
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
  have hfirst : w first = (mem 10#64).2 + (mem 1#64).1 := by rw [efirst, xdc, xent]
  rw [hone] at edi enx
  simp only [↓reduceIte] at edi enx
  rw [hfirst] at edi
  -- The boundary: which arm the dictionary takes.
  have hb : w hasD = maskOf (decide ((mem 9#64).1 ≠ 0#64)) := by
    rw [ehasD]; simp only [xnd]
  obtain ⟨bus, hroot, qroot⟩ := esr hone ez _ hb
  have hdp : digL w z [pd.1, pd.2.1, pd.2.2.1, pd.2.2.2] = rec4 mem (w pp) := dpd
  have hdr : digL w z [l0, l1, l2, l3] =
      regsDigest H (regsOf mem) (mem 19#64).2 (mem 20#64).1 (mem 20#64).2 (mem 21#64).1 := er2
  simp only [decide_eq_true_eq] at hroot qroot
  rw [hdp, hdr, xver, fn0, fn1] at hroot qroot
  rw [ds4, ecd, hroot] at ert qrt
  obtain ⟨ot1, ot2, hot⟩ := eot hone
  obtain ⟨dt1, dt2, hdt⟩ := edt hone
  obtain ⟨pp1, pp2, hpp⟩ := epp hone
  obtain ⟨tp1, tp2, htp⟩ := etp hone
  obtain ⟨ou1, ou2, hou⟩ := eout hone
  refine ⟨w pp, w ot, w dt, w c, w out, w tp, w top, bus, ?_, ?_, ?_, ⟨m0, m1, m2, m3, m4⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, fun hd => ?_, ?_, ?_,
    qsd, qcd, ?_⟩
  · have := RunsTo.of_call hpp
    rw [ez, enp, ecp, srl1, ec1, xn, erp, srl4, ec2, xrl] at this
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, xcb] at this
    rw [← esd]
    exact this
  · have := RunsTo.of_call hot
    simpa only [ez, xver, List.map_cons, List.map_nil, xtb] using this
  · have := RunsTo.of_call hdt
    simpa only [ez, xn, List.map_cons, List.map_nil, xtb, xcb, xdc] using this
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
    simpa only [ekD, ez, xnd, xrc, xpc, hrEnd, eone, List.map_cons, List.map_nil, List.map_append, List.map_replicate] using this
  · have : rec4 mem (w ret) = dig4 w y0 y1 y2 y3 := by
      obtain ⟨r1', r2'⟩ := eret hone
      unfold rec4 dig4; rw [r1', r2']
    rw [this, ert]
    rfl
  · intro x hx
    rw [rootBlocks_eq] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact qroot x hx
    · rw [List.mem_singleton.1 hx]; exact qrt
  · simp only [regsBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨qr0, qr1, qr2⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.entry_spec

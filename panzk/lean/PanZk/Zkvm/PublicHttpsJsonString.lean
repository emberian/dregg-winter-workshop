-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonStep
import PanZk.Zkvm.PublicHttpsJsonDfa

/-! # Checked strings and keys of the public HTTPS parser

The scanner forbids backslashes in keys and permits only simple escapes
in values. Each accepted byte extends the existing response lexer's
output, or closes a string with its canonical serialization.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp dwAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes escByte esc lexStep lexGo lexGo_append ser jsonLex)
open PanZk.WitnessedCall.Text (streamByte)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked}
  {mem : Heap} {sp : SpongeRel} {r : SRec}

structure StringCheck (flags : Word) (b : Nat) : Prop where
  printable : 32 ≤ b
  key : flags.getLsbD 0 = true → b ≠ 92
  escaped : flags.getLsbD 1 = true →
    b = 34 ∨ b = 92 ∨ b = 47 ∨ b = 98 ∨ b = 102 ∨ b = 110 ∨ b = 114 ∨ b = 116

/-- A prefix after the opening quote. A pending backslash has produced
no output yet. The output is always the escape of the decoded bytes. -/
def InString (raw decoded : Bytes) (pendingEscape : Bool) : Prop :=
  lexGo .str raw = some (esc decoded, if pendingEscape then .bs else .str)

theorem string_start : InString [] [] false := rfl

private theorem string_close {raw decoded : Bytes} (p : InString raw decoded false) :
    jsonLex (34 :: raw ++ [34]) = some (ser (.str decoded)) := by
  change lexGo .str raw = some (esc decoded, .str) at p
  have close : lexGo .str (raw ++ [34]) = some (esc decoded ++ [34], .out false false) := by
    rw [lexGo_append, p]; rfl
  change jsonLex (34 :: (raw ++ [34])) = _
  unfold jsonLex
  rw [lexGo, show lexStep (.out false false) 34 = some (.str, [34]) by rfl]
  simp only [close, Option.map_some, ser, List.cons_append, List.nil_append]

private theorem string_more {raw decoded : Bytes} {e : Bool} {b d : Nat}
    (p : InString raw decoded e) (t : lexStep (if e then .bs else .str) b = some (.str, escByte d)) :
    InString (raw ++ [b]) (decoded ++ [d]) false := by
  unfold InString at *
  rw [lexGo_append, p]
  simp only [Option.bind_some, lexGo, t, Option.map_some, List.append_nil, esc,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true, ite_false]

theorem StringCheck.step {flags : Word} {b : Nat} {raw decoded : Bytes}
    (check : StringCheck flags b) (p : InString raw decoded (flags.getLsbD 1)) :
    if flags.getLsbD 1 then ∃ d, InString (raw ++ [b]) (decoded ++ [d]) false
    else if b = 34 then jsonLex (34 :: raw ++ [b]) = some (ser (.str decoded))
    else if b = 92 then flags.getLsbD 0 = false ∧ InString (raw ++ [b]) decoded true
    else InString (raw ++ [b]) (decoded ++ [b]) false := by
  cases h : flags.getLsbD 1 with
  | true =>
    rw [h] at p
    rw [ite_eq_left rfl]
    rcases check.escaped h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨34, string_more p rfl⟩
    · exact ⟨92, string_more p rfl⟩
    · exact ⟨47, string_more p rfl⟩
    · exact ⟨8, string_more p rfl⟩
    · exact ⟨12, string_more p rfl⟩
    · exact ⟨10, string_more p rfl⟩
    · exact ⟨13, string_more p rfl⟩
    · exact ⟨9, string_more p rfl⟩
  | false =>
    rw [h] at p
    rw [ite_eq_right (by decide : ¬false = true)]
    split
    · rename_i q; subst b; exact string_close p
    · rename_i nq
      split
      · rename_i slash
        subst b
        refine ⟨Bool.eq_false_iff.mpr (fun k => check.key k rfl), ?_⟩
        unfold InString at *
        rw [lexGo_append, p]
        simp only [Option.bind_some, lexGo, show lexStep .str 92 = some (.bs, []) by rfl,
          Option.map_some, List.append_nil, Bool.false_eq_true, ite_false, ite_true]
      · rename_i ns
        apply string_more p
        have lo := check.printable
        simp [lexStep, escByte, nq, ns, show ¬ b < 32 by omega, show b ≠ 8 by omega,
          show b ≠ 9 by omega, show b ≠ 10 by omega, show b ≠ 12 by omega, show b ≠ 13 by omega]

private theorem strNot (w : Word) : (~~~w).getLsbD 0 = !w.getLsbD 0 := by simp

local macro "skipStringOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

local macro "strOr" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_orW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "strAnd" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_andW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "strEq" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_eqW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

private theorem strEqNat (x y : Word) :
    decide (x = y) = decide (x.toNat = y.toNat) := by simp only [BitVec.toNat_inj]

theorem string_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (st : r.carry.getD 1 0#64 = 3#64) :
    StringCheck (r.carry.getD 9 0#64)
      (streamByte mem (r.carry.getD 0 0#64) r.arg0.toNat) := by
  have neof : r.arg0 ≠ r.arg1 := by
    intro e
    have h := EndCheck.complete (eof_of_run hb hs hd hr ok e)
    dsimp only at h
    rw [st] at h
    rcases h with h | h <;> contradiction
  refine of_run hb hd hr ok _ ?_
  intro V es v0 v1 vc
  jsonInputs
  jsonLit zero vz 0
  jsonLit one v1' 1
  jsonLit two v2 2
  jsonLit three v3 3
  jsonLit four v4 4
  jsonLit five v5 5
  jsonLit six v6 6
  jsonLit seven v7 7
  mstep eq he
  mstep ne hn
  refine (checkEof_bwp hs (by omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by constructor <;> dsimp [dwAt] <;> omega)
    (by dsimp; omega) vz v1' v2 v4 v5).step ?_
  intro ⟨sk, st4, st5, found⟩ _ _ _ ⟨_, bsk, b4, b5, _, _, _, s5, _, _⟩
  dsimp only at bsk b4 b5 s5 ⊢
  have activeBit : (V ne.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    simp [hn, he, v0, v1, neof]
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  refine (readStreamByte_bwp (by dsimp; omega) (by dsimp; omega)).weaken ?_
  intro b _ _ _ ⟨_, _, byte⟩
  replace byte := byte (by rw [activeBit]; rfl)
  mstep inc incVal
  refine (byteClass_bwp (by omega) (by omega) (by omega) v1' v5).step ?_
  intro f _ _ _ ⟨_, cf⟩
  obtain ⟨_, ws⟩ := cf.isWS
  obtain ⟨_, slash⟩ := cf.isBackslash
  obtain ⟨_, quote⟩ := cf.isQuote
  obtain ⟨_, fflag⟩ := cf.isLowerF
  obtain ⟨_, nflag⟩ := cf.isLowerN
  obtain ⟨_, tflag⟩ := cf.isLowerT
  mstep m0 h0
  mstep m1 h1
  mstep m2 h2
  mstep m3 h3
  mstep m6 h6
  mstep m7 h7
  iterate 13 skipStringOp
  try dsimp only
  strOr a ha
  strOr d hd'
  strOr c hc
  strOr e hein
  strOr j hj
  strAnd skip hskip
  mstep noskip hnoskip
  strAnd active hactive
  iterate 45 skipStringOp
  try dsimp only
  strAnd a3 ha3
  mstep key vk
  mstep shifted shiftedV
  mstep escaped ve
  skipStringOp
  jsonLit space v32 32
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by jsonIdx) (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, bound⟩
  strAnd isKey isKeyV
  mstep notBs vnot
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, guardKey⟩
  strOr p1 hp1
  jsonLit lit47 v47 47
  strEq eq47 h47
  jsonLit lit98 v98 98
  strEq eq98 h98
  strOr p2 hp2
  strOr p3 hp3
  strOr p4 hp4
  jsonLit lit114 v114 114
  strEq eq114 h114
  strOr p5 hp5
  strOr p6 hp6
  strOr valid vv
  strAnd isEsc isEscV
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, guardEsc⟩
  refine after_checks ?_
  change (V b.id).toNat = streamByte mem (V (2+0)) (V 0).toNat at byte
  rw [vc 0 (by decide), v0] at byte
  rw [← byte, ← vc 9 (by decide)]
  have state : V (2+1) = 3#64 := (vc 1 (by decide)).trans st
  have onStr : (V a3.id).getLsbD 0 = true := by
    simp only [ha3, hactive, hnoskip, hskip, hj, hc, ha, hd', hein, h0, h1, h2, h3, s5,
      h6, h7, vz, v1', v2, v3, v6, v7, BitVec.getLsbD_and, BitVec.getLsbD_or,
      strNot, activeBit, maskOf_getLsbD_zero, state]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := bound (by rw [onStr]; rfl)
    rw [v32] at h
    exact h
  · intro k
    have high : (V key.id).getLsbD 0 = true := by
      rw [vk, maskOf_getLsbD_zero]
      exact k
    have okKey := guardKey (by rw [isKeyV, BitVec.getLsbD_and, high, onStr]; rfl)
    rw [vnot, strNot, slash] at okKey
    simpa using okKey
  · intro t
    have high : (V escaped.id).getLsbD 0 = true := by
      rw [ve, maskOf_getLsbD_zero, shiftedV, BitVec.getLsbD_ushiftRight]
      exact t
    have okEscape := guardEsc (by rw [isEscV, BitVec.getLsbD_and, high, onStr]; rfl)
    simp only [vv, hp1, hp2, hp3, hp4, hp5, hp6, BitVec.getLsbD_or, quote, slash,
      h47, h98, h114, v47, v98, v114, maskOf_getLsbD_zero, strEqNat, fflag, nflag, tflag,
      Bool.or_eq_true, decide_eq_true_eq, or_assoc] at okEscape
    exact okEscape

#assert_std_axioms string_start StringCheck.step string_of_run
#print axioms StringCheck.step
#print axioms string_of_run


/-- A key whose prefix has been read literally stays literal, or the
closing quote produces precisely those bytes as the decoded key.
The scanner, rather than a predicate on the input, excludes escapes. -/
theorem key_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (st : r.carry.getD 1 0#64 = 3#64) (key : r.carry.getD 9 0#64 = 1#64)
    {seen : Bytes} (prefixOK : InString seen seen false) :
    let b := streamByte mem (r.carry.getD 0 0#64) r.arg0.toNat
    b ≠ 92 ∧ (if b = 34 then jsonLex (34 :: seen ++ [b]) = some (ser (.str seen))
      else InString (seen ++ [b]) (seen ++ [b]) false) := by
  have check := string_of_run hb hs hd hr ok st
  rw [key] at check
  have noSlash := check.key rfl
  have h := check.step prefixOK
  simp only [show (1#64).getLsbD 1 = false from rfl, Bool.false_eq_true, ite_false,
    ite_eq_right noSlash] at h
  exact ⟨noSlash, h⟩

#assert_std_axioms key_of_run
#print axioms key_of_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json

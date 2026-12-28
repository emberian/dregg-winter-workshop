-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonStep
import PanZk.Zkvm.PublicHttpsJsonDfa
import PanZk.Zkvm.PublicHttpsJsonWords

/-! # Scalar checks on an invocation of the installed JSON scanner

These projections need neither a specification for a sibling region nor
an assumption about the caller's layout. In particular a state-4 lane
must accept a complete token before yielding the byte to state 5, or
validate a continuation of the token. -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp dwAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes isWs readJson)
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.WitnessedCall.Resp (streamBytes_succ)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked}
  {mem : Heap} {sp : SpongeRel} {r : SRec}

/-- Only wire growth is needed through the operations on path, stack
and string state for the projections in this file. -/
local macro "passJsonOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

private theorem notBit (w : Word) : (~~~w).getLsbD 0 = !w.getLsbD 0 := by simp

private theorem acceptNat (k : Word) : accepting k = accepts k.toNat := by
  simp only [accepting, accepts, ← BitVec.toNat_inj]
  rfl

def white (b : Nat) : Bool :=
  (decide (b = 32) || decide (b = 9)) || (decide (b = 10) || decide (b = 13))

structure ByteCheck (state kind : Word) (b : Nat) : Prop where
  first : state = 0#64 → white b = false → b = 123 ∨ b = 91 ∨ b = 34 ∨ starts b = true
  endScalar : state = 4#64 → delimiter b = true → accepts kind.toNat = true
  moreScalar : state = 4#64 → delimiter b = false → (advance kind.toNat b).1 = true

theorem byte_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (neof : r.arg0 ≠ r.arg1) :
    ByteCheck (r.carry.getD 1 0#64) (r.carry.getD 21 0#64)
      (streamByte mem (r.carry.getD 0 0#64) r.arg0.toNat) := by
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
  intro ⟨sk, st4, st5, found⟩ _ _ _ ⟨_, bsk, b4, b5, _, accept, s4, s5, _, _⟩
  dsimp only at bsk b4 b5 accept s4 s5 ⊢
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
  obtain ⟨_, lbrace⟩ := cf.isLBrace
  obtain ⟨_, lbrack⟩ := cf.isLBrack
  obtain ⟨_, quote⟩ := cf.isQuote
  obtain ⟨_, start⟩ := cf.isScalarStart
  obtain ⟨_, delim⟩ := cf.isDelim
  change (V f.isWS.id).getLsbD 0 = white (V b.id).toNat at ws
  mstep m0 h0
  mstep m1 h1
  mstep m2 h2
  mstep m3 h3
  mstep m6 h6
  mstep m7 h7
  iterate 13 passJsonOp -- segment and top frame reads
  try dsimp only
  mstep a ha
  mstep d hd'
  mstep c hc
  mstep e hein
  mstep j hj
  mstep skip hskip
  mstep noskip hnoskip
  mstep active hactive
  mstep a0 ha0
  iterate 11 passJsonOp -- capture start, four value types
  mstep containers containersV
  mstep primitives primitivesV
  mstep allowed allowedV
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, checkStart⟩
  iterate 5 passJsonOp -- pushes
  iterate 12 passJsonOp -- object key or end
  iterate 12 passJsonOp -- array element or end
  iterate 51 passJsonOp -- string checks and key comparison
  try dsimp only
  mstep a4 ha4
  mstep ending endingV
  mstep nonDelim nonDelimV
  mstep cont contV
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, checkEnd⟩
  refine (scalarDfa_bwp (by jsonIdx) (by dsimp; omega) (by jsonIdx) (by jsonIdx) (by jsonIdx)
    (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx)
    v1' v2 v3 v4 v5 v6 v7 cf (by jsonIdx)).step ?_
  intro o _ _ _ ⟨_, _, _, checkCont⟩
  refine after_checks ?_
  change (V b.id).toNat = streamByte mem (V (2+0)) (V 0).toNat at byte
  rw [vc 0 (by decide), v0] at byte
  rw [← byte, ← vc 1 (by decide), ← vc 21 (by decide)]
  have live4 (h : V (2+1) = 4#64) : (V a4.id).getLsbD 0 = true := by
    simp only [ha4, hactive, hnoskip, hskip, hj, hc, ha, hd', hein, h0, h1, h2, s4, s5,
      h6, h7, vz, v1', v2, v5, v6, v7, BitVec.getLsbD_and, BitVec.getLsbD_or,
      notBit, activeBit, maskOf_getLsbD_zero, h]
    rfl
  constructor
  · intro h nw
    have t := checkStart (by
      simp only [ha0, hactive, hnoskip, hskip, BitVec.getLsbD_and, notBit, h0, vz,
        maskOf_getLsbD_zero, activeBit, ws, h, nw, Bool.and_false] <;> rfl)
    simpa only [allowedV, containersV, primitivesV, BitVec.getLsbD_or, lbrace, lbrack,
      quote, start, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using t
  · intro h d'
    have t := checkEnd (by simp only [endingV, BitVec.getLsbD_and, live4 h, delim, d'] <;> rfl)
    rw [accept, maskOf_getLsbD_zero, acceptNat] at t
    exact t
  · intro h d'
    exact checkCont (by simp only [contV, nonDelimV, BitVec.getLsbD_and, live4 h, notBit, delim, d'] <;> rfl)

/-- In state 4 the current lexeme is either complete according to
`readJson`, or the actual next byte extends its valid prefix. -/
theorem scalar_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (st : r.carry.getD 1 0#64 = 4#64) {raw : Bytes}
    (pref : ScalarPrefix (r.carry.getD 21 0#64).toNat raw) :
    let b := streamByte mem (r.carry.getD 0 0#64) r.arg0.toNat
    if r.arg0 = r.arg1 ∨ delimiter b = true then ∃ v, readJson raw = some v
    else ScalarPrefix (advance (r.carry.getD 21 0#64).toNat b).2 (raw ++ [b]) := by
  by_cases endpos : r.arg0 = r.arg1
  · have final := eof_of_run hb hs hd hr ok endpos
    rw [ite_eq_left (.inl endpos)]
    apply pref.read
    rw [← acceptNat]
    exact EndCheck.scalar final st
  · have check := byte_of_run hb hs hd hr ok endpos
    dsimp only
    split
    · rename_i h
      exact pref.read (check.endScalar st (h.resolve_left endpos))
    · rename_i h
      exact pref.step (check.moreScalar st (by exact Bool.eq_false_iff.mpr (fun x => h (.inr x))))

/-- In particular both entry call sites with initial state zero must
supply a nonempty body starting with whitespace or a value-start byte. -/
theorem first_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (pos : r.arg0.toNat ≤ r.arg1.toNat) (st : r.carry.getD 1 0#64 = 0#64) :
    ∃ b rest, streamBytes mem (r.carry.getD 0 0#64) r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) =
        b :: rest ∧ (isWs b = true ∨ b = 123 ∨ b = 91 ∨ b = 34 ∨ ScalarPrefix (initial b) [b]) := by
  have ne : r.arg0 ≠ r.arg1 := by
    intro eq
    have endCheck := eof_of_run hb hs hd hr ok eq
    have h := EndCheck.complete endCheck
    dsimp only at h
    rw [st] at h
    rcases h with h | h <;> contradiction
  have lt := Nat.lt_of_le_of_ne pos (fun eq => ne (BitVec.eq_of_toNat_eq eq))
  have check := byte_of_run hb hs hd hr ok ne
  rw [show r.arg1.toNat - r.arg0.toNat = (r.arg1.toNat - r.arg0.toNat - 1) + 1 by omega,
    streamBytes_succ]
  refine ⟨_, _, rfl, ?_⟩
  let b := streamByte mem (r.carry.getD 0 0#64) r.arg0.toNat
  cases ws : white b with
  | true =>
    left
    simpa only [isWs, white, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using ws
  | false =>
    exact .inr ((check.first st ws).imp_right fun h =>
      h.imp_right fun h => h.imp_right start_prefix)


/-- An already completed capture uses the accumulated digest unchanged. -/
theorem closed_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (eof : r.arg0 = r.arg1) (done : r.carry.getD 10 0#64 = 2#64) :
    Book.recAt mem (BitVec.ofNat 64 cell) = Book.dgAt r.carry 17 := by
  have check := eof_of_run hb hs hd hr ok eof
  have eq := EndCheck.digest check
  rw [ite_eq_right (fun h => absurd (done.symm.trans h.2.1) (by decide))] at eq
  exact eq

/-- The scalar-at-EOF branch closes both the parser and the word invariant.
No assumption about the final length, partial word query or output digest
is required. -/
theorem finish_root_scalar (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (eof : r.arg0 = r.arg1) (busy : r.carry.getD 10 0#64 = 1#64) {raw : Bytes}
    (pref : ScalarPrefix (r.carry.getD 21 0#64).toNat raw)
    (pack : Packing H Q (r.carry.getD 16 0#64) (r.carry.getD 15 0#64)
      (r.carry.getD 12 0#64) (r.carry.getD 13 0#64) (r.carry.getD 14 0#64)
      (Book.dgAt r.carry 17) raw) :
    let len := r.carry.getD 16 0#64
    let bs := blocks (r.carry.getD 15 0#64) (len :: allWords raw)
    (∃ v, readJson raw = some v) ∧ raw.length = len.toNat ∧
    PanZk.WitnessedCall.ByteRange raw ∧ Book.recAt mem (BitVec.ofNat 64 cell) = Book.chain H bs ∧
      Book.ChainIn H Q Book.Dg.zero bs := by
  have check := eof_of_run hb hs hd hr ok eof
  have h := EndCheck.finished check
  rcases h with h | ⟨st, _, len⟩
  · exact absurd (busy.symm.trans h) (by decide)
  have seen := EndCheck.scalar check st
  rw [acceptNat] at seen
  refine ⟨pref.read seen, pack.finish len ?_⟩
  have query := EndCheck.digest check
  simpa only [st, busy, true_and, block] using query

#assert_std_axioms closed_of_run finish_root_scalar
#print axioms finish_root_scalar


/-- At the public entry points the initial capture invariant and a first
body byte follow from the caller checks and the scanner itself. -/
theorem entry_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (pos : r.arg0.toNat ≤ r.arg1.toNat)
    {base p segments count room len : Word} {acc : Book.Dg}
    (args : r.carry = initialCarry base p segments count room len acc)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Book.Dg.zero else
      acc = H Book.Dg.zero (block len) ∧ Q Book.Dg.zero (block len)) :
    Packing H Q len room (r.carry.getD 12 0#64) (r.carry.getD 13 0#64)
      (r.carry.getD 14 0#64) (Book.dgAt r.carry 17) [] ∧
    ∃ b rest, streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) =
      b :: rest ∧ (isWs b = true ∨ b = 123 ∨ b = 91 ∨ b = 34 ∨ ScalarPrefix (initial b) [b]) := by
  constructor
  · rw [args]
    exact Packing.start (acc := acc) hc ha
  · have first := first_of_run hb hs hd hr ok pos (by rw [args]; rfl)
    rw [args] at first
    exact first

#assert_std_axioms entry_of_run
#print axioms entry_of_run

#assert_std_axioms byte_of_run scalar_of_run first_of_run
#print axioms first_of_run
#print axioms scalar_of_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json

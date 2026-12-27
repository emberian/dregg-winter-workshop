-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningAbsorbed
import Dsig.Spine.OpeningDuplexParse

/-!
# Statement and stage roots in the historical duplex inputs
-/
namespace Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningFs.Query.Schedule Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem words_join (u v : Block) :
    wordsBytes (u ++ v) = wordsBytes u ++ wordsBytes v := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append, wordsBytes, ih, List.append_assoc]

private theorem same_end (a b c d : Bytes) (e : a ++ b = c ++ d) (h : d.length ≤ b.length) :
    d = b.drop (b.length - d.length) := by
  have el := congrArg List.length e
  simp only [List.length_append] at el
  have hd := congrArg (List.drop c.length) e
  rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (show a.length ≤ c.length by omega), List.nil_append,
    show c.length - a.length = b.length - d.length by omega] at hd
  exact hd.symm

private theorem statement_end (r : Row) (o : Output) (stmt : Tape)
    (h : 2 ≤ stmt.length)
    (full : ∀ j (hj : j + 1 < stmt.length), (stmt[j]'(by omega)).2.length = 16)
    (words : (stmt.map Prod.snd).flatten = initial ++ (o.pre ++ statement r o).map UInt64.ofNat)
    (size : o.root.length = r.target.digestBytes) :
    let m := stmt.length - 2
    let a := (stmt[m]'(by omega)).2
    let b := (stmt[m+1]'(by omega)).2
    let u := wordsBytes a ++ wordsBytes b
    o.root = u.drop (u.length - r.target.digestBytes) := by
  intro m a b u
  have cut : stmt = stmt.take m ++ [stmt[m],stmt[m+1]] := by
    conv => lhs; rw [← List.take_append_drop m stmt]
    rw [List.drop_eq_getElem_cons (show m < stmt.length by omega),
      List.drop_eq_getElem_cons (show m + 1 < stmt.length by omega),
      List.drop_eq_nil_of_le (by omega)]
  have eq := congrArg (fun xs => (xs.map Prod.snd).flatten) cut
  rw [List.map_append, List.flatten_append, words] at eq
  let db := r.target.digestBytes
  let ms := MerkleSuite.turboShake db
  let rest := o.pre ++ (descriptorWords ms r ++ [o.claims.length] ++ o.claims.flatMap claimWords)
  have e : (initial ++ rest.map UInt64.ofNat) ++ (digWords db o.root).map UInt64.ofNat =
      ((stmt.take m).map Prod.snd).flatten ++ (a ++ b) := by
    simpa only [statement,rest,ms,db,MerkleSuite.db,List.map_append,List.append_assoc,List.map_cons,
      List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] using eq
  have bytes := congrArg wordsBytes e
  have dvd : 8 ∣ db := by unfold db; cases r.target <;> decide
  rw [words_join,wordsBytes_digWords db dvd o.root size,words_join,words_join,words_join] at bytes
  have width : o.root.length ≤ u.length := by
    have lim : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
    unfold u a
    rw [List.length_append,wordsBytes_length,full m (by omega)]
    omega
  rw [← size]
  exact same_end _ _ _ _ bytes.symm width

section
variable (r : Row) (o : Output) (p pinv : S → S) (B : Strategy Output)
    (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (clean : hit (badTest r.target.digestBytes) p pinv B [] = false)
    (sub : ∀ e ∈ tapeEdges p (tape r o) {}, e ∈ (B.run p pinv).2)
include left right clean sub

theorem statement_absorbed (stmt rest : Tape) (layout : tape r o = stmt ++ rest)
    (h : 2 ≤ stmt.length)
    (full : ∀ j (hj : j + 1 < stmt.length), (stmt[j]'(by omega)).2.length = 16)
    (words : (stmt.map Prod.snd).flatten = initial ++ (o.pre ++ statement r o).map UInt64.ofNat)
    (size : o.root.length = r.target.digestBytes)
    (t : Nat) (ht : t < (tape r o).length) (le : stmt.length ≤ t + 1) :
    Absorbed r.target.digestBytes (B.run p pinv).2
      ((tapeStates p (tape r o) {})[t]'(by rw [tapeStates_length]; exact ht)).2.1 o.root := by
  let m := stmt.length - 2
  apply absorbed_at _ p pinv B left right clean (tape r o) (tape_short _ _) sub m t (by omega) ht
  right
  have leftEq (i : Nat) (hi : i < stmt.length) (h' : i < (tape r o).length) :
      (tape r o)[i] = stmt[i] := by
    simp only [layout,List.getElem_append_left hi]
  rw [leftEq m (by omega),leftEq (m+1) (by omega)]
  exact statement_end _ _ _ h full words size

theorem stage_absorbed (d : Bytes) (size : d.length = r.target.digestBytes)
    (k t : Nat) (hk : 0 < k) (hkt : k ≤ t) (ht : t < (tape r o).length)
    (more : Block)
    (block : ((tape r o)[k]'(by omega)).2 =
      ((digWords r.target.digestBytes d).map UInt64.ofNat ++ more).take 16) :
    Absorbed r.target.digestBytes (B.run p pinv).2
      ((tapeStates p (tape r o) {})[t]'(by rw [tapeStates_length]; exact ht)).2.1 d := by
  have h : k - 1 + 1 = k := by omega
  apply absorbed_at _ p pinv B left right clean (tape r o) (tape_short _ _) sub (k-1) t (by omega) ht
  left
  simp only [h,block]
  let db := r.target.digestBytes
  let dig := (digWords db d).map UInt64.ofNat
  have dl : dig.length ≤ 16 := by
    simp only [dig,digWords,List.length_map,List.length_range,db]
    cases r.target <;> decide
  have dvd : 8 ∣ db := by unfold db; cases r.target <;> decide
  change d = (wordsBytes ((dig ++ more).take 16)).take db
  rw [List.take_append, List.take_of_length_le dl,words_join,
    show wordsBytes dig = d from wordsBytes_digWords db dvd d size, List.take_left' size]

end

#assert_std_axioms statement_absorbed stage_absorbed
end Dsig.Spine.OpeningFs.Query.Unrecovered

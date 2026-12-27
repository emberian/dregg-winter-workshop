-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningStarts
import Dsig.Spine.OpeningChainCore

/-!
# Locate each numbered start at its first exposure

The full transcript is a chain of forward calls. Off the charged event,
first occurrences of the inputs occur in increasing order, even when
some were already exposed by the prover. A first exposure either lies
in the prover log, or is the replay's own marked call. In both cases the
selection filter leaves the label unchanged.
-/

namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.OpeningExtractHonest
open Dsig.Spine.OpeningExtract (capacity zeroCapacity)
open Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem compile_short (xs : List Cmd) (b : Block) (hb : b.length ≤ blockWords) :
    ∀ a ∈ compile xs b, a.2.length ≤ blockWords := by
  induction xs generalizing b with
  | nil => simpa only [compile, List.forall_mem_singleton] using hb
  | cons c xs ih =>
    cases c with
    | align =>
      rw [compile]
      split
      · exact ih [] (by decide)
      · exact List.forall_mem_cons.mpr ⟨hb,ih [] (by decide)⟩
    | field =>
      rw [compile]
      exact List.forall_mem_cons.mpr ⟨hb,ih [] (by decide)⟩
    | word w =>
      rw [compile]
      split
      · exact List.forall_mem_cons.mpr ⟨hb,ih _ (by simp [blockWords])⟩
      · exact ih _ (by rw [List.length_append,List.length_singleton]; omega)

theorem tape_short (r : Row) (o : Output) :
    ∀ a ∈ tape r o, a.2.length ≤ blockWords :=
  compile_short _ _ (by decide)

theorem phase_before (A : Strategy Output) (p pinv : S → S) (n : Nat)
    (hn : n < (A.run p pinv).2.length) : phase A ((A.run p pinv).2.take n) = none := by
  induction A generalizing n with
  | done => simp [Strategy.run] at hn
  | fwd x k ih | inv x k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Strategy.run, List.length_cons, Nat.succ_lt_succ_iff] at hn
      exact ih _ _ hn

theorem issued_at (p pinv : S → S) (B : Strategy Output) (l : Log) (j : Nat) (x : S)
    (route : Route) (t : FieldTrial)
    (step : (steps p pinv B)[j]? = some (false,x,p x))
    (fresh : ¬ Seen (((B.run p pinv).2.take j).reverse ++ l) false x)
    (parse : route (((B.run p pinv).2.take j).reverse ++ l) x = some t) :
    issued route p pinv t x B l := by
  induction B generalizing l j with
  | done => simp [steps] at step
  | fwd a k ih =>
    rw [issued]
    cases j with
    | zero =>
      have e : a = x := (Prod.mk.inj (Prod.mk.inj (Option.some.inj step)).2).1
      subst a
      exact .inl ⟨fresh,parse,rfl⟩
    | succ j =>
      apply Or.inr
      apply ih _ _ j step
      · simpa [Strategy.run] using fresh
      · simpa [Strategy.run] using parse
  | inv a k ih =>
    rw [issued]
    cases j with
    | zero => simp [steps] at step
    | succ j =>
      apply ih _ _ j step
      · simpa [Strategy.run] using fresh
      · simpa [Strategy.run] using parse

/-- Every input on this tape is born forward, and consecutive first
occurrences are strictly ordered. The tape can be embedded anywhere
in the full run. -/
theorem chronological (db : Nat) (p pinv : S → S) (B : Strategy Output)
    (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (good : Lazy.hit (badTest db) p pinv B [] = false)
    (bs : Tape) (short : ∀ a ∈ bs, a.2.length ≤ blockWords)
    (sub : edges p bs {} ⊆ (B.run p pinv).2) :
    let L := (B.run p pinv).2
    (edges p bs {}).Pairwise (fun a b => birth L a.1 < birth L b.1) ∧
    ∀ e ∈ edges p bs {}, (steps p pinv B)[birth L e.1]? = some (false,e.1,p e.1) := by
  intro L
  let Born := fun u => ∃ e ∈ (B.run p pinv).2, e.1 = u
  let Fwd := fun u => (steps p pinv B)[birth L u]? = some (false,u,p u)
  have introF (u : S) (h : Born u)
      (hf : ((steps p pinv B)[birth L u]'(by rw [steps_length]; exact birth_lt h)).1 = false) :
      Fwd u := by
    obtain ⟨hedge, _, _⟩ := birth_fresh _ p pinv left right B good h
    change edge ((steps p pinv B)[birth L u]'(by rw [steps_length]; exact birth_lt h)).1 _ _ = _ at hedge
    rw [hf] at hedge
    unfold Fwd
    rw [List.getElem?_eq_getElem (show birth L u < (steps p pinv B).length by
      rw [steps_length]; exact birth_lt h)]
    exact congrArg some (Prod.ext hf hedge)
  have chain (ys : Tape) (s : S) (hshort : ∀ a ∈ ys, a.2.length ≤ blockWords)
      (hs : edges p ys s ⊆ (B.run p pinv).2)
      (source : capacity s = zeroCapacity ∨ ∃ u, s = p u ∧ Born u ∧ Fwd u) :
      (edges p ys s).Pairwise (fun a b => birth L a.1 < birth L b.1) ∧
      (∀ e ∈ edges p ys s, Fwd e.1) ∧
      (∀ u, s = p u → Born u → Fwd u → ∀ e ∈ edges p ys s, birth L u < birth L e.1) := by
    induction ys generalizing s with
    | nil => simp [edges]
    | cons a ys ih =>
      obtain ⟨m,w⟩ := a
      let x := argument s w
      rw [edges] at hs ⊢
      have hx : Born x := ⟨(x,p x),hs List.mem_cons_self,rfl⟩
      have cap : capacity x = capacity s := capacity_duplex_input s w (hshort _ List.mem_cons_self)
      have link (u : S) (hu : s = p u) (bh : Born u) (fh : Fwd u) :
          birth L u < birth L x ∧ Fwd x := by
        have hi : birth L u < (steps p pinv B).length := by rw [steps_length]; exact birth_lt bh
        unfold Fwd at fh
        rw [List.getElem?_eq_getElem hi] at fh
        have hf := congrArg Prod.fst (Option.some.inj fh)
        have he := chain_step_fwd db p pinv B left right good bh hx hf (cap.trans (congrArg capacity hu))
        exact ⟨he.1,introF _ hx he.2⟩
      have fx : Fwd x := by
        rcases source with z | ⟨u, hu, bh, fh⟩
        · exact introF _ hx (zeroCap_fwd_born db p pinv B left right good hx (cap.trans z))
        · exact (link u hu bh fh).2
      obtain ⟨pair, tails, later⟩ := ih (p x) (fun _ h => hshort _ (List.mem_cons_of_mem _ h))
        (fun _ h => hs (List.mem_cons_of_mem _ h)) (.inr ⟨x,rfl,hx,fx⟩)
      refine ⟨List.pairwise_cons.mpr ⟨later x rfl hx fx,pair⟩,List.forall_mem_cons.mpr ⟨fx,tails⟩,?_⟩
      intro u hu bh fh
      have lt := (link u hu bh fh).1
      exact List.forall_mem_cons.mpr ⟨lt,fun e he => Nat.lt_trans lt (later x rfl hx fx e he)⟩
  have h := chain bs {} short sub (.inl capacity_empty)
  exact ⟨h.1,h.2.1⟩

noncomputable def prior (l : Log) (x : S) : Log := (l.take (birth l x)).reverse

theorem allow_birth (r : Row) (A : Strategy Output) (p pinv : S → S)
    (L extra : Log) (x : S)
    (log_eq : L = (A.run p pinv).2 ++ (edges p (tape r (A.run p pinv).1) {} ++ extra))
    (nd : ((edges p (tape r (A.run p pinv).1) {}).map Prod.fst).Nodup)
    (hx : x ∈ startInputs r (A.run p pinv).1 p) :
    allow r A (prior L x) = true := by
  let l := (A.run p pinv).2
  let bs := tape r (A.run p pinv).1
  let es := edges p bs {}
  let n := birth L x
  by_cases early : n < l.length
  · unfold allow prior
    rw [List.reverse_reverse]
    have e : L.take n = l.take n := by
      rw [log_eq, List.take_append_of_le_length (Nat.le_of_lt early)]
    rw [e, phase_before A p pinv n early]
  · obtain ⟨j, mark, atJ⟩ := start_position p bs {} x hx
    have hj : j < es.length := (List.getElem?_eq_some_iff.mp atJ).choose
    have found : L[l.length + j]? = some (x,p x) := by
      rw [log_eq, List.getElem?_append_right (Nat.le_add_right _ _),
        show l.length + j - (A.run p pinv).2.length = j from Nat.add_sub_cancel_left _ _,
        List.getElem?_append_left hj]
      exact atJ
    have hit : ∃ e ∈ L, e.1 = x := ⟨(x,p x),List.mem_of_getElem? found,rfl⟩
    have pos := (List.getElem?_eq_some_iff.mp found).choose
    have le : n ≤ l.length + j :=
      birth_le_of_getElem pos (congrArg Prod.fst (List.getElem?_eq_some_iff.mp found).choose_spec)
    have lt : n - l.length < es.length := by omega
    have he : es[n-l.length]?.map Prod.fst = some x := by
      have hn : L[n]?.map Prod.fst = some x := by
        rw [List.getElem?_eq_getElem (birth_lt hit), Option.map_some, birth_fst hit]
      rw [log_eq, List.getElem?_append_right (Nat.le_of_not_lt early),
        List.getElem?_append_left lt] at hn
      exact hn
    have same : j = n - l.length := by
      apply nd.eq_of_getElem?_eq (by rw [List.length_map]; exact hj)
      rw [List.getElem?_map, List.getElem?_map, atJ, he]
      rfl
    have trace : L.take n = l ++ es.take j := by
      rw [log_eq, List.take_append, List.take_of_length_le (Nat.le_of_not_lt early),
        List.take_append_of_le_length (Nat.le_of_lt lt)]
      rw [same]
    unfold allow prior
    rw [List.reverse_reverse,trace,phase_after]
    simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] using mark

/-- A marked input whose first exposure is in the prover trace is
selected by that trace's parser. Otherwise its own place in the tape
is selected. There is no additional freshness premise. -/
theorem issued_start (r : Row) (pre : Nat) (A : Strategy Output) (m : Merkle)
    (p pinv : S → S) (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (parse : Route) (t : FieldTrial) (x : S)
    (he : eligible r pre (A.run p pinv).1)
    (hx : x ∈ startInputs r (A.run p pinv).1 p)
    (good : badAfter r.target.digestBytes p pinv (complete r pre m) A = false)
    (tag : parse (prior ((finish (complete r pre m) A).run p pinv).2 x) x = some t) :
    issued (select r A parse) p pinv t x (finish (complete r pre m) A) [] := by
  let B := finish (complete r pre m) A
  let L := (B.run p pinv).2
  let o := (A.run p pinv).1
  let bs := tape r o
  have clean := (hit_badTest_of_badAfter _ _ _ _ _ good).1
  have split : ∃ extra, L = (A.run p pinv).2 ++ (edges p bs {} ++ extra) := by
    unfold L B
    rw [finish_run]
    simp only [complete,he,↓reduceIte,continuation,walk_run]
    exact ⟨_,rfl⟩
  obtain ⟨extra,hL⟩ := split
  have sub : edges p bs {} ⊆ L := by
    intro e h
    rw [hL]
    exact List.mem_append_right _ (List.mem_append_left _ h)
  obtain ⟨ord, fw⟩ := chronological r.target.digestBytes p pinv B left right clean bs
    (tape_short _ _) sub
  have nd : ((edges p bs {}).map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    exact ord.imp fun {_ _} h hsame => Nat.ne_of_lt h (congrArg (birth L) hsame)
  obtain ⟨j,_,hj⟩ := start_position p bs {} x hx
  have hmem := List.mem_of_getElem? hj
  have born : ∃ e ∈ L, e.1 = x := ⟨_,sub hmem,rfl⟩
  have dir : (steps p pinv B)[birth L x]? = some (false,x,p x) := fw _ hmem
  have hf : ¬ Seen (prior L x) false x := by
    intro h
    obtain ⟨e,he,hfst⟩ := List.mem_map.mp h
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp he)
    rw [List.getElem_take] at hei
    rw [List.length_take] at hi
    exact birth_min (Nat.lt_min.mp hi).1 (Nat.lt_min.mp hi).2
      ((congrArg Prod.fst hei).trans hfst)
  apply issued_at p pinv B [] (birth L x) x _ t dir
  · rw [List.append_nil]; exact hf
  · rw [List.append_nil]
    change select r A parse (prior L x) x = _
    unfold select
    rw [ite_eq_left (allow_birth r A p pinv L extra x hL nd hx)]
    exact tag

#assert_std_axioms tape_short phase_before issued_at chronological allow_birth issued_start
end Dsig.Spine.OpeningFs.Query.Schedule

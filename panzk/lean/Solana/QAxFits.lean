-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxLinear

/-!
# The certificate layout passes the wiring range checks

A chain step reads the preceding step. Its end is free if the chain is empty
and otherwise precedes the leaf. Each path step reads the preceding node.
These facts are preserved when the layouts of the selected voters are appended.
-/

namespace Solana.QAx.Wiring

set_option autoImplicit false

def earlier (base : Nat) : Seg → Prop
  | .digest j _ => j < base
  | _ => True

def ordered : List Call → Nat → Prop
  | [], _ => True
  | c :: cs, base => (∀ x ∈ c.data, earlier base x) ∧ ordered cs (base+1)

theorem ordered_append (cs ds : List Call) (base : Nat) :
    ordered (cs ++ ds) base ↔ ordered cs base ∧ ordered ds (base + cs.length) := by
  induction cs generalizing base with
  | nil => simp [ordered]
  | cons c cs ih =>
    simp only [List.cons_append, ordered, ih, List.length_cons, and_assoc,
      show base+1+cs.length = base+(cs.length+1) by omega]

theorem ordered_at : ∀ (cs : List Call) (base i : Nat), ordered cs base → i < cs.length →
    ∀ x ∈ (cs.getD i noCall).data, earlier (base+i) x
  | [], _, _, _, hi => by simp at hi
  | c :: _, _, 0, h, _ => h.1
  | _ :: cs, base, i+1, h, hi => by
    rw [show base+(i+1) = base+1+i by omega]
    exact ordered_at cs (base+1) i h.2 (by simpa using hi)

theorem chain_ordered (p : Params) (seed : Bytes) (leaf j : Nat) :
    ∀ k idx pos x, earlier idx x → ordered (chainCalls p seed leaf j idx pos k x) idx
  | 0, _, _, _, _ => trivial
  | k+1, idx, pos, x, hx => by
    rw [chainCalls, ordered]
    refine ⟨?_, chain_ordered p seed leaf j k (idx+1) (pos+1) _ (Nat.lt_succ_self idx)⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · trivial
    · exact hx

theorem chains_ordered (p : Params) (seed : Bytes) (leaf : Nat) :
    ∀ (ds : List Nat) (j start : Nat),
    let ch := chainsFrom p seed leaf j start ds
    ordered ch.1 start ∧ ∀ x ∈ ch.2, earlier (start + ch.1.length) x
  | [], _, _ => by simp [chainsFrom, ordered]
  | x :: xs, j, start => by
    have ih := chains_ordered p seed leaf xs (j+1) (start + (p.w - 1 - x))
    simp only [chainsFrom, ordered_append, chainCalls_length, List.length_append,
      List.mem_cons, ← Nat.add_assoc]
    refine ⟨⟨chain_ordered p seed leaf j _ _ _ _ trivial, ih.1⟩, ?_⟩
    intro s hs
    rcases hs with rfl | hs
    · unfold chainEnd
      split
      · trivial
      · simp only [earlier]; omega
    · exact ih.2 _ hs

theorem path_ordered (p : Params) (seed root : Bytes) :
    ∀ k lvl idx cur, ordered (pathCalls p seed root lvl idx cur k) (cur+1)
  | 0, _, _, _ => trivial
  | k+1, lvl, idx, cur => by
    rw [pathCalls, ordered]
    refine ⟨?_, path_ordered p seed root k _ _ _⟩
    split <;> simp [earlier]

theorem full_ordered (p : Params) (msg key d : Bytes) (base : Nat) :
    ordered (fullCalls p msg key d base) base := by
  have hh := chains_ordered p (key.take p.n) (voteLeaf p msg) (digits p d) 0 (base+1)
  simp only [fullCalls, ordered_append, ordered, List.length_cons, List.length_append,
    List.length_nil, fullChains]
  refine ⟨⟨⟨by simp [earlier], hh.1⟩, ⟨?_, trivial⟩⟩, ?_⟩
  · intro s hs
    rw [show ∀ n, base+(n+1) = base+1+n from fun n => by omega]
    rcases List.mem_cons.mp hs with rfl | hs
    · trivial
    · exact hh.2 s hs
  · rw [show ∀ n, base+(n+1+(0+1)) = base+1+n+1 from fun n => by omega]
    exact path_ordered p _ _ _ _ _ _

theorem qax_ordered (p : Params) (ks : Kinds) (msg key : Bytes) (hint : Option Bytes)
    (base : Nat) (cs : List Call) (h : qaxCalls p ks msg key hint base = some cs) :
    ordered cs base := by
  unfold qaxCalls at h
  split at h
  · split at h
    · split at h
      · cases h
        rw [zeroCalls, ordered]
        exact ⟨by simp [earlier], path_ordered p _ _ _ _ _ _⟩
      · cases h
    · split at h
      · cases h; exact full_ordered p _ _ _ _
      · cases h
    · cases h
  · cases h

theorem cert_ordered (p : Params) (ks : Kinds) (msg : Bytes) :
    ∀ keys hints base cs, certCalls p ks msg keys hints base = some cs → ordered cs base
  | [], [], _, _, h => by simp only [certCalls, Option.some.injEq] at h; cases h; trivial
  | key :: keys, hint :: hints, base, cs, h => by
    simp only [certCalls] at h
    split at h
    · cases h
    · rename_i first hfirst
      split at h
      · cases h
      · rename_i rest hrest
        cases h
        exact (ordered_append _ _ _).mpr
          ⟨qax_ordered p ks msg key hint _ _ hfirst, cert_ordered p ks msg keys hints _ _ hrest⟩
  | [], _ :: _, _, _, h => by simp [certCalls] at h
  | _ :: _, [], _, _, h => by simp [certCalls] at h

theorem earlier_copy (i : Nat) : ∀ (ss : List Seg) (m j t : Nat),
    (∀ x ∈ ss, earlier i x) → segsSrc ss m = .copy j t → j < i
  | [], _, _, _, _, h => by simp [segsSrc] at h
  | s :: ss, m, j, t, he, h => by
    unfold segsSrc at h
    split at h
    · have hs := he s List.mem_cons_self
      cases s with
      | const _ | free _ => cases h
      | digest _ _ => cases h; exact hs
    · exact earlier_copy i ss _ _ _ (fun x hx => he x (List.mem_cons_of_mem _ hx)) h

/-- Every lane source in a real block is the output of a permutation within
the table, in one of the first four lanes. -/
theorem ordered_fits (dom : UInt8) (cs : List Call) (N : Nat)
    (ho : ordered cs 0) (hw : ∀ c ∈ cs, CallWired c) (hn : callsPerms cs ≤ N) :
    fits dom cs N = true := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hn, ?_⟩
  intro i hi b _
  have hc : CallWired (cs.getD i noCall) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hw _ (List.getElem_mem hi)
  constructor
  · simp only [blockInfo]
    cases he : (cs.getD i noCall).expect with
    | none => decide
    | some e =>
      have := (hc.2 e he).2
      simp only [Option.map_some, Option.getD_some]
      omega
  · intro e he
    obtain ⟨l, hl, h⟩ := List.mem_filterMap.mp he
    unfold laneCopyOf at h
    split at h
    · rename_i j t hs
      cases h
      have hl' := List.mem_range.mp hl
      rw [stateSrc, ite_eq_left (by omega)] at hs
      have ht := (callSrc_copy_lane dom _ hc _ _ _ hs).1
      unfold callSrc at hs
      split at hs
      · have hj := earlier_copy (0+i) _ _ _ _ (ordered_at cs 0 i ho hi) hs
        have := callFirst_add_le cs j (by omega)
        have := blocks_pos (cs.getD j noCall).len
        dsimp only [callLast]
        omega
      · cases hs
    · cases h

theorem certCalls_fits (p : Params) (hp : p.Wired) (ks : Kinds) (msg : Bytes)
    (keys : List Bytes) (hints : List (Option Bytes)) (cs : List Call)
    (hc : certCalls p ks msg keys hints 0 = some cs) (N : Nat) (hn : callsPerms cs ≤ N) :
    fits p.hash.dom cs N = true :=
  ordered_fits _ _ _ (cert_ordered p ks msg keys hints 0 cs hc)
    (certCalls_wired p hp ks msg keys hints 0 cs hc) hn

end Solana.QAx.Wiring

#assert_std_axioms Solana.QAx.Wiring.cert_ordered Solana.QAx.Wiring.certCalls_fits

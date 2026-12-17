import Dsig.Sheetpan.Work
import Dsig.Sheetpan.RegionSem
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Sheetpan.WorkSound`: what a table satisfying the work template holds

`apply_holds`: on every table whose word rows, links, Keccak instances and
statement words satisfy `Work.template` at `Reg.params r`, the work lanes,
the tree segment and the statement relate as `Meaning` says: every lane
satisfies every program row and fixed word, consecutive lanes carry the
state, lane 0 starts at the children's pinned state, the digest is the
block chain of each lane's message from the child's digest, each hash port
of each lane outputs the first words of the sponge of its input words, and the statement
holds the last lane's state and words, zero padding and the last digest.
The permutation `perm` and the reading of shift codes `ops` are arbitrary;
`PanZk.Zkvm.CycleWork` instantiates them with Keccak-p[1600,12] and
`ShiftOp.eval` and derives `CycleLanes.Lanes.Step`.

`base_holds`: the same for `Work.Base.template`.

`ChainAt.chain_holds`: for every `Work.Chain` placed in any template (its
items and padding rows), the digest entering chain `c + 1` is the block
chain of chain `c`'s message from the digest entering `c`. The work
segment's digest (`digest_hold`) is the instance `chainK`.
-/

namespace Dsig.Sheetpan.WorkSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Work
open Dsig.Sheetpan.Gates (eqE)

set_option autoImplicit false

/-! ## Reading the parameter words -/

theorem getD_left {α : Type} {l m : List α} {i : Nat} (d : α) (h : i < l.length) :
    (l ++ m).getD i d = l.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_right {α : Type} {l m : List α} {i : Nat} (d : α) (h : l.length ≤ i) :
    (l ++ m).getD i d = m.getD (i - l.length) d := by
  simp [List.getD, List.getElem?_append_right h]

theorem length_starts : ∀ (b : Nat) (ls : List (List Nat)), (starts b ls).length = 2 * ls.length
  | _, [] => rfl
  | b, l :: ls => by simp [starts, length_starts (b + l.length) ls]; omega

/-- Where list `i` starts among the lists. -/
def offset (ls : List (List Nat)) (i : Nat) : Nat := ((ls.take i).map List.length).sum

theorem starts_get : ∀ (b : Nat) (ls : List (List Nat)) (i : Nat), i < ls.length →
    (starts b ls).getD (2 * i) 0 = b + offset ls i ∧
    (starts b ls).getD (2 * i + 1) 0 = (ls.getD i []).length
  | _, [], _, h => by simp at h
  | b, l :: ls, 0, _ => by simp [starts, offset]
  | b, l :: ls, i + 1, h => by
    have ih := starts_get (b + l.length) ls i (by simpa using h)
    have e1 : 2 * (i + 1) = 2 * i + 2 := by omega
    have e2 : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by omega
    simp only [starts, e1, e2, List.getD_cons_succ, ih, offset, List.take_succ_cons, List.map_cons,
      List.sum_cons, List.getD_cons_succ]
    simp [offset]; omega

theorem flatten_get : ∀ (ls : List (List Nat)) (i j : Nat), i < ls.length →
    j < (ls.getD i []).length → ls.flatten.getD (offset ls i + j) 0 = (ls.getD i []).getD j 0
  | [], _, _, h, _ => by simp at h
  | l :: ls, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj
    simp only [offset, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getD_cons_zero]
    exact getD_left 0 hj
  | l :: ls, i + 1, j, h, hj => by
    have ih := flatten_get ls i j (by simpa using h) (by simpa using hj)
    simp only [offset, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getD_cons_succ] at ih ⊢
    rw [getD_right 0 (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
    exact ih

theorem encode_hd (hdr : List Nat) (ls : List (List Nat)) (i : Nat) (h : i < hdr.length) :
    (encode hdr ls).getD i 0 = hdr.getD i 0 := by
  simp only [encode, List.append_assoc]
  exact getD_left 0 h

theorem encode_dir (hdr : List Nat) (ls : List (List Nat)) (i : Nat) (h : i < ls.length) :
    (encode hdr ls).getD (hdr.length + 2 * i) 0 = hdr.length + 2 * ls.length + offset ls i ∧
    (encode hdr ls).getD (hdr.length + 2 * i + 1) 0 = (ls.getD i []).length := by
  have s := starts_get (hdr.length + 2 * ls.length) ls i h
  have len := length_starts (hdr.length + 2 * ls.length) ls
  simp only [encode, List.append_assoc]
  constructor
  · rw [getD_right 0 (by omega), Nat.add_sub_cancel_left, getD_left 0 (by omega), s.1]
  · rw [Nat.add_assoc, getD_right 0 (by omega), Nat.add_sub_cancel_left, getD_left 0 (by omega), s.2]

theorem encode_el (hdr : List Nat) (ls : List (List Nat)) (i j : Nat) (h : i < ls.length)
    (hj : j < (ls.getD i []).length) :
    (encode hdr ls).getD ((encode hdr ls).getD (hdr.length + 2 * i) 0 + j) 0 = (ls.getD i []).getD j 0 := by
  rw [(encode_dir hdr ls i h).1]
  have len := length_starts (hdr.length + 2 * ls.length) ls
  simp only [encode, List.append_assoc]
  rw [getD_right 0 (by omega), getD_right 0 (by omega)]
  have : hdr.length + 2 * ls.length + offset ls i + j - hdr.length - (starts (hdr.length + 2 * ls.length) ls).length
      = offset ls i + j := by omega
  rw [Nat.sub_sub, ← Nat.sub_sub, this]
  exact flatten_get ls i j h hj

theorem getD_flatMap {α β : Type} (f : α → List β) (m : Nat) (hf : ∀ a, (f a).length = m)
    (d : β) (da : α) : ∀ (xs : List α) (i t : Nat), i < xs.length → t < m →
    (xs.flatMap f).getD (m * i + t) d = (f (xs.getD i da)).getD t d
  | [], _, _, h, _ => by simp at h
  | x :: xs, 0, t, _, ht => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    exact getD_left d (by rw [hf]; exact ht)
  | x :: xs, i + 1, t, h, ht => by
    simp only [List.flatMap_cons, List.getD_cons_succ]
    rw [getD_right d (by rw [hf]; grind), hf]
    have : m * (i + 1) + t - m = m * i + t := by rw [Nat.mul_succ]; omega
    rw [this]
    exact getD_flatMap f m hf d da xs i t (by simpa using h) ht

theorem sum_const {α : Type} (c : Nat) : ∀ l : List α, (l.map fun _ => c).sum = c * l.length
  | [] => rfl
  | _ :: l => by simp [sum_const c l, Nat.mul_succ]; omega

theorem lists_length (r : Reg) :
    r.lists.length = 6 + 3 * r.hashes.length + 6 * r.rows.length := by
  simp [Reg.lists, Form.lists, List.length_flatMap, sum_const]
  omega

theorem map_range_getD {α β : Type} (f : α → β) (d : α) (l : List α) :
    (List.range l.length).map (fun t => f (l.getD t d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem (by simpa using h₁),
      Option.getD_some]

/-! ## Parameter expressions at `Reg.params` -/

section reads
variable (r : Reg) (env : List Nat)

theorem hd_eval (i : Nat) (h : i < 14) : (hd i).eval r.params env = r.header.getD i 0 := by
  simp only [hd, Ex.eval]
  exact encode_hd r.header r.lists i (by simp [Reg.header]; omega)

@[simp] theorem copies_eval : copies.eval r.params env = r.copies := hd_eval r env 0 (by decide)
@[simp] theorem wordVars_eval : wordVars.eval r.params env = r.wordVars := hd_eval r env 1 (by decide)
@[simp] theorem laneVars_eval : laneVars.eval r.params env = r.laneVars := hd_eval r env 2 (by decide)
@[simp] theorem join_eval : join.eval r.params env = if r.join then 1 else 0 :=
  hd_eval r env 3 (by decide)
@[simp] theorem pos_eval : pos.eval r.params env = r.pos := hd_eval r env 4 (by decide)
@[simp] theorem base_eval : base.eval r.params env = r.base := hd_eval r env 5 (by decide)
@[simp] theorem instances_eval : instances.eval r.params env = r.instances := hd_eval r env 6 (by decide)
@[simp] theorem treeLaneVars_eval : treeLaneVars.eval r.params env = r.treeLaneVars :=
  hd_eval r env 7 (by decide)
@[simp] theorem pinWord_eval : pinWord.eval r.params env = r.pinWord := hd_eval r env 8 (by decide)
@[simp] theorem words_eval : words.eval r.params env = r.words := hd_eval r env 9 (by decide)
@[simp] theorem pad_eval : pad.eval r.params env = r.pad := hd_eval r env 10 (by decide)
@[simp] theorem hashes_eval : hashes.eval r.params env = r.hashes.length := hd_eval r env 11 (by decide)
@[simp] theorem rows_eval : rows.eval r.params env = r.rows.length := hd_eval r env 12 (by decide)
@[simp] theorem portTotal_eval : portTotal.eval r.params env = r.portTotal := hd_eval r env 13 (by decide)

theorem len_eval (i : Ex) (hi : i.eval r.params env < r.lists.length) :
    (len H i).eval r.params env = (r.lists.getD (i.eval r.params env) []).length := by
  have := (encode_dir r.header r.lists _ hi).2
  simp only [Reg.header, List.length_cons, List.length_nil] at this
  simp only [len, H, Ex.eval, eval_add, eval_mul, eval_ofNat, Reg.params]
  exact this

theorem el_eval (i j : Ex) (hi : i.eval r.params env < r.lists.length)
    (hj : j.eval r.params env < (r.lists.getD (i.eval r.params env) []).length) :
    (el H i j).eval r.params env = (r.lists.getD (i.eval r.params env) []).getD (j.eval r.params env) 0 := by
  have := encode_el r.header r.lists _ _ hi hj
  simp only [Reg.header, List.length_cons, List.length_nil] at this
  simp only [el, H, Ex.eval, eval_add, eval_mul, eval_ofNat, Reg.params]
  exact this

end reads

/-! ## The lists of `Reg.lists` -/

def noForm : Work.Form := ⟨0, []⟩
def noRow : Work.Row := ⟨noForm, noForm, noForm⟩

/-- Form `side` of a row. -/
def _root_.Dsig.Sheetpan.Work.Row.side (x : Work.Row) : Nat → Work.Form
  | 0 => x.a
  | 1 => x.b
  | _ => x.c

def _root_.Dsig.Sheetpan.Work.Row.lists (x : Work.Row) : List (List Nat) :=
  x.a.lists ++ x.b.lists ++ x.c.lists

section lists
variable (r : Reg)

@[simp] theorem lists_0 : r.lists.getD 0 [] = r.stateIn := by simp [Reg.lists]
@[simp] theorem lists_1 : r.lists.getD 1 [] = r.stateOut := by simp [Reg.lists]
@[simp] theorem lists_2 : r.lists.getD 2 [] = r.pub := by simp [Reg.lists]
@[simp] theorem lists_3 : r.lists.getD 3 [] = r.fixed.map (·.1) := by simp [Reg.lists]
@[simp] theorem lists_4 : r.lists.getD 4 [] = r.fixed.map (·.2) := by simp [Reg.lists]
@[simp] theorem lists_5 : r.lists.getD 5 [] = r.rows.flatMap fun x => [x.a.const, x.b.const, x.c.const] := by
  simp [Reg.lists]

theorem lists_hash (q t : Nat) (hq : q < r.hashes.length) (ht : t < 3) :
    r.lists.getD (6 + (3 * q + t)) [] =
      [(r.hashes.getD q ([], [])).1, (r.hashes.getD q ([], [])).2, [r.portOffset q]].getD t [] := by
  simp only [Reg.lists, List.append_assoc]
  rw [getD_right [] (by simp), getD_left [] (by simp [List.length_flatMap, sum_const]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 6 + (3 * q + t) - 6 = 3 * q + t by omega]
  rw [getD_flatMap (fun q => [(r.hashes.getD q ([], [])).1, (r.hashes.getD q ([], [])).2, [r.portOffset q]]) 3
    (fun _ => rfl) [] 0 _ q t (by simpa using hq) ht]
  simp [List.getD, hq]

theorem lists_row (i t : Nat) (hi : i < r.rows.length) (ht : t < 6) :
    r.lists.getD (6 + 3 * r.hashes.length + (6 * i + t)) [] = (r.rows.getD i noRow).lists.getD t [] := by
  simp only [Reg.lists, List.append_assoc]
  rw [getD_right [] (by simp; omega), getD_right [] (by simp [List.length_flatMap, sum_const]; omega)]
  simp only [List.length_cons, List.length_nil, List.length_flatMap, sum_const, List.length_range]
  rw [show 6 + 3 * r.hashes.length + (6 * i + t) - 6 - 3 * r.hashes.length = 6 * i + t by omega]
  exact getD_flatMap (fun x : Work.Row => x.a.lists ++ x.b.lists ++ x.c.lists) 6
    (fun _ => by simp [Form.lists]) [] noRow _ i t hi ht

theorem const_get (i side : Nat) (hi : i < r.rows.length) (hs : side < 3) :
    (r.rows.flatMap fun x => [x.a.const, x.b.const, x.c.const]).getD (3 * i + side) 0 =
      ((r.rows.getD i noRow).side side).const := by
  rw [getD_flatMap (fun x : Work.Row => [x.a.const, x.b.const, x.c.const]) 3 (fun _ => rfl) 0 noRow _ i side hi hs]
  match side, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem row_lists (x : Work.Row) (side : Nat) (hs : side < 3) :
    x.lists.getD (2 * side) [] = (x.side side).terms.map (·.1) ∧
    x.lists.getD (2 * side + 1) [] = (x.side side).terms.map (·.2) := by
  match side, hs with
  | 0, _ => simp [Work.Row.lists, Work.Row.side, Form.lists]
  | 1, _ => simp [Work.Row.lists, Work.Row.side, Form.lists]
  | 2, _ => simp [Work.Row.lists, Work.Row.side, Form.lists]

end lists

/-! ## Named parameter expressions -/

section named
variable (r : Reg) (env : List Nat)

private theorem lt_lists (i : Nat) (h : i < 6) : i < r.lists.length := by rw [lists_length]; omega

@[simp] theorem state_eval : state.eval r.params env = r.s := by
  simp only [state]; rw [len_eval r env _ (by simpa using lt_lists r 1 (by decide)), eval_ofNat, lists_1]; rfl
@[simp] theorem pubWords_eval : pubWords.eval r.params env = r.own := by
  simp only [pubWords]; rw [len_eval r env _ (by simpa using lt_lists r 2 (by decide)), eval_ofNat, lists_2]; rfl
@[simp] theorem fixedCount_eval : fixedCount.eval r.params env = r.fixed.length := by
  simp only [fixedCount]
  rw [len_eval r env _ (by simpa using lt_lists r 3 (by decide)), eval_ofNat, lists_3, List.length_map]

theorem stateIn_eval (j : Ex) (hj : j.eval r.params env < r.stateIn.length) :
    (stateIn j).eval r.params env = r.stateIn.getD (j.eval r.params env) 0 := by
  simp only [stateIn]
  rw [el_eval r env _ _ (by simpa using lt_lists r 0 (by decide)) (by rw [eval_ofNat, lists_0]; exact hj),
    eval_ofNat, lists_0]
theorem stateOut_eval (j : Ex) (hj : j.eval r.params env < r.stateOut.length) :
    (stateOut j).eval r.params env = r.stateOut.getD (j.eval r.params env) 0 := by
  simp only [stateOut]
  rw [el_eval r env _ _ (by simpa using lt_lists r 1 (by decide)) (by rw [eval_ofNat, lists_1]; exact hj),
    eval_ofNat, lists_1]
theorem pub_eval (j : Ex) (hj : j.eval r.params env < r.pub.length) :
    (pub j).eval r.params env = r.pub.getD (j.eval r.params env) 0 := by
  simp only [pub]
  rw [el_eval r env _ _ (by simpa using lt_lists r 2 (by decide)) (by rw [eval_ofNat, lists_2]; exact hj),
    eval_ofNat, lists_2]
theorem fixedWord_eval (j : Ex) (hj : j.eval r.params env < r.fixed.length) :
    (fixedWord j).eval r.params env = (r.fixed.getD (j.eval r.params env) (0, 0)).1 := by
  simp only [fixedWord]
  rw [el_eval r env _ _ (by simpa using lt_lists r 3 (by decide))
    (by rw [eval_ofNat, lists_3, List.length_map]; exact hj), eval_ofNat, lists_3]
  simp [List.getD, List.getElem?_eq_getElem hj]
theorem fixedValue_eval (j : Ex) (hj : j.eval r.params env < r.fixed.length) :
    (fixedValue j).eval r.params env = (r.fixed.getD (j.eval r.params env) (0, 0)).2 := by
  simp only [fixedValue]
  rw [el_eval r env _ _ (by simpa using lt_lists r 4 (by decide))
    (by rw [eval_ofNat, lists_4, List.length_map]; exact hj), eval_ofNat, lists_4]
  simp [List.getD, List.getElem?_eq_getElem hj]

@[simp] theorem lead_eval : lead.eval r.params env = r.lead := by
  simp only [lead, eval_mul, eval_ofNat, join_eval, Reg.lead]; split <;> rfl
@[simp] theorem message_eval : message.eval r.params env = r.mlen := by
  simp [message, Reg.mlen]
@[simp] theorem blocks_eval : blocks.eval r.params env = r.blocks := by simp [blocks, Reg.blocks]
@[simp] theorem first_eval : first.eval r.params env = r.first := by simp [first, Reg.first]
@[simp] theorem hash0_eval : hash0.eval r.params env = r.hash0 := by simp [hash0, Reg.hash0]
@[simp] theorem domain_eval : domain.eval r.params env = r.dom := by simp [domain, Reg.dom]
@[simp] theorem pinned_eval : pinned.eval r.params env = r.pinned := by simp [pinned, Reg.pinned]
@[simp] theorem input_eval (ps : List Nat) (i : Ex) : (input i).eval ps env = i.eval ps env * 32 := by
  simp [input]
@[simp] theorem output_eval (i : Ex) :
    (output i).eval r.params env = (r.instances + i.eval r.params env) * 32 := by simp [output]
@[simp] theorem compact_eval (pw i : Ex) :
    (compact pw i).eval r.params env = pw.eval r.params env + i.eval r.params env / 5 * 8 + i.eval r.params env % 5 := by
  simp [compact]
@[simp] theorem strideIf_eval (ps : List Nat) (n st : Ex) :
    (strideIf n st).eval ps env = if 1 < n.eval ps env then st.eval ps env else 0 := by
  simp only [strideIf, Ex.eval]
  by_cases h : 1 < n.eval ps env <;> simp [h]

end named

theorem mul_stride {c n : Nat} (hc : c < n) (st : Nat) : c * 2 ^ (if 1 < n then st else 0) = c * 2 ^ st := by
  split
  · rfl
  · have : c = 0 := by omega
    subst this; simp

/-- The pin word of statement word `i` of a child (`compact_pin_word`). -/
def pinAt (pw i : Nat) : Nat := pw + i / 5 * 8 + i % 5

/-! ## Instantiated forms -/

/-- `const ⊕ Σ ops op (w word)`. -/
def formEval (ops : Nat → UInt64 → UInt64) (w : Nat → UInt64) (f : Work.Form) : UInt64 :=
  f.terms.foldl (fun acc t => acc ^^^ ops t.2 (w t.1)) (UInt64.ofNat f.const)

/-- A program row holds on trace `w`. -/
def RowSat (ops : Nat → UInt64 → UInt64) (w : Nat → UInt64) (x : Work.Row) : Prop :=
  (formEval ops w x.a &&& formEval ops w x.b) ^^^ formEval ops w x.c = 0

/-- The words of lane `l` of a segment with `2 ^ wv` words to a lane. -/
def lane (wv : Nat) (w : Seg) (l : Nat) : Nat → UInt64 := fun i => w (l * 2 ^ wv + i)

theorem form_terms (r : Reg) (i side : Nat) (hi : i < r.rows.length) (hs : side < 3) :
    ((form side).inst r.params [i]).terms =
      ((r.rows.getD i noRow).side side).terms.map fun t => ({ word := t.1, op := t.2 } : WTerm) := by
  have hl : 6 + 3 * r.hashes.length + 6 * i + 2 * side < r.lists.length := by
    rw [lists_length]; omega
  have hl1 : 6 + 3 * r.hashes.length + 6 * i + 2 * side + 1 < r.lists.length := by
    rw [lists_length]; omega
  have rw0 : r.lists.getD (6 + 3 * r.hashes.length + 6 * i + 2 * side) [] =
      ((r.rows.getD i noRow).side side).terms.map (·.1) := by
    rw [Nat.add_assoc, lists_row r i (2 * side) hi (by omega)]; exact (row_lists _ side hs).1
  have rw1 : r.lists.getD (6 + 3 * r.hashes.length + 6 * i + 2 * side + 1) [] =
      ((r.rows.getD i noRow).side side).terms.map (·.2) := by
    rw [Nat.add_assoc, Nat.add_assoc, lists_row r i (2 * side + 1) hi (by omega)]
    exact (row_lists _ side hs).2
  have e0 : (termList (.var 0) side).eval r.params [i] = 6 + 3 * r.hashes.length + 6 * i + 2 * side := by
    simp [termList, Ex.eval]
  simp only [form, TWLin.inst]
  rw [eval_range_one, len_eval r [i] _ (by rw [e0]; exact hl), e0, rw0, List.length_map]
  generalize hF : (r.rows.getD i noRow).side side = F at rw0 rw1 ⊢
  rw [← map_range_getD (fun t : Nat × Nat => ({ word := t.1, op := t.2 } : WTerm)) (0, 0)]
  apply List.map_congr_left
  intro t ht
  have ht' : t < F.terms.length := by simpa using ht
  have e1 : (termList (.var 1) side).eval r.params [t, i] = 6 + 3 * r.hashes.length + 6 * i + 2 * side := by
    simp [termList, Ex.eval]
  have ev : (Ex.var 0).eval r.params [t, i] = t := rfl
  simp only [TWTerm.inst, TLane.inst]
  rw [el_eval r _ _ _ (by rw [e1]; exact hl) (by rw [e1, rw0, ev]; simpa using ht'),
    el_eval r _ _ _ (by simp only [eval_add, e1, eval_ofNat]; exact hl1)
      (by simp only [eval_add, e1, eval_ofNat, rw1, ev]; simpa using ht')]
  simp only [eval_add, e1, eval_ofNat, rw0, rw1, ev]
  simp [List.getD, List.getElem?_eq_getElem ht']

theorem form_eval (ops : Nat → UInt64 → UInt64) (r : Reg) (w : Seg) (l i side : Nat)
    (hi : i < r.rows.length) (hs : side < 3) :
    ((form side).inst r.params [i]).eval ops r.wordVars w l =
      formEval ops (lane r.wordVars w l) ((r.rows.getD i noRow).side side) := by
  have e : (3 * Ex.var 0 + Ex.lit side).eval r.params [i] = 3 * i + side := by simp [Ex.eval]
  have hc : ((form side).inst r.params [i]).const = ((r.rows.getD i noRow).side side).const := by
    simp only [form, TWLin.inst, rowConst]
    rw [el_eval r _ _ _ (by simp [Ex.eval]; rw [lists_length]; omega)
      (by rw [e, eval_ofNat, lists_5]; simp [List.length_flatMap, sum_const]; omega)]
    simp only [e, Ex.eval, lists_5]
    exact const_get r i side hi hs
  simp only [WLin.eval, formEval, form_terms r i side hi hs, hc, List.foldl_map, lane, LaneRef.resolve]

/-! ## Items of the piece -/

theorem items_eq (ps : List Nat) : (template.piece ps).items =
    [workRegion.inst ps []] ++ stateLinks.eval TItem.inst ps [] ++ [constants.inst ps []] ++
    chainK.messageLinks.eval TItem.inst ps [] ++ digestLinks.eval TItem.inst ps [] ++
    chainK.carryLinks.eval TItem.inst ps [] ++ chainK.perms.eval TItem.inst ps [] ++
    hashItems.eval TItem.inst ps [] ++ publish.eval TItem.inst ps [] := rfl

theorem word_mem {p : Piece} {r : WRegion} (h : Item.word r ∈ p.items) : r ∈ p.words :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩
theorem link_mem {p : Piece} {l : Link} (h : Item.link l ∈ p.items) : l ∈ p.links :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩
theorem perm_mem {p : Piece} {q : Perm} (h : Item.perm q ∈ p.items) : q ∈ p.perms :=
  List.mem_filterMap.2 ⟨_, h, q.asPerm_call⟩
theorem tperm_mem {p : Piece} {ps env : List Nat} {q : TPerm}
    (h : TItem.inst ps env (.perm q) ∈ p.items) : q.inst ps env ∈ p.perms := perm_mem h
theorem publish_mem {p : Piece} {q : Publish} (h : Item.publish q ∈ p.items) : q ∈ p.publishes :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem mem_range_one {α β : Type} (inst : List Nat → List Nat → α → β) (ps env : List Nat)
    (n : Ex) (x : α) (j : Nat) (hj : j < n.eval ps env) :
    inst ps (j :: env) x ∈ (Many.range n (.one x)).eval inst ps env := by
  rw [eval_range_one]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

/-! ## The work segment -/

section work
variable (ops : Nat → UInt64 → UInt64) (r : Reg) (seg : Nat → Seg)

/-- The work rows of a table satisfying the template's word rows. -/
theorem work_rows (h : (template.piece r.params).WordsHold ops seg) :
    ∀ row ∈ workRows.eval TWRow.inst r.params [], row.Holds ops r.wordVars seg 0 := by
  have := h (TWRegion.inst r.params [] { seg := 0, laneVars, wordVars, rows := workRows })
    (word_mem (by rw [items_eq]; simp [workRegion, TItem.inst]))
  simpa [WRegion.Holds, TWRegion.inst, Ex.eval] using this

theorem lin_zero (wv : Nat) (w : Seg) (l : Nat) (ps env : List Nat) :
    (TWLin.inst ps env {}).eval ops wv w l = 0 := by
  simp [TWLin.inst, WLin.eval, Many.eval]

/-- **Program rows.** Every lane below `copies` satisfies every row. -/
theorem rows_hold (h : (template.piece r.params).WordsHold ops seg) :
    ∀ l < r.copies, ∀ i < r.rows.length, RowSat ops (lane r.wordVars (seg 0) l) (r.rows.getD i noRow) := by
  intro l hl i hi
  have hr := work_rows ops r seg h (progRow.inst r.params [i])
    (by simp only [workRows, Many.eval, List.mem_append]
        exact .inl (.inl (.inl (mem_range_one _ _ _ _ _ i (by simpa using hi)))))
  have := hr l (by simp [progRow, TWRow.inst]) (by simpa [progRow, TWRow.inst] using hl)
  simp only [progRow, TWRow.inst, WRow.crossVal, Option.map, UInt64.xor_zero] at this
  rw [form_eval ops r _ l i 0 hi (by decide), form_eval ops r _ l i 1 hi (by decide),
    form_eval ops r _ l i 2 hi (by decide)] at this
  exact this

theorem ofNat_zero : UInt64.ofNat 0 = 0 := rfl

theorem one_term (hid : ∀ x, ops 0 x = x) (wv : Nat) (w : Seg) (l : Nat) (ps env : List Nat)
    (e k : Ex) :
    (TWLin.inst ps env { terms := .one { word := e }, const := k }).eval ops wv w l =
      UInt64.ofNat (k.eval ps env) ^^^ w (l * 2 ^ wv + e.eval ps env) := by
  simp [TWLin.inst, WLin.eval, Many.eval, TWTerm.inst, TLane.inst, LaneRef.resolve, hid]

/-- **Fixed words.** Every lane below `copies` holds every fixed word. -/
theorem fixed_hold (hid : ∀ x, ops 0 x = x) (h : (template.piece r.params).WordsHold ops seg) :
    ∀ l < r.copies, ∀ j < r.fixed.length,
      lane r.wordVars (seg 0) l (r.fixed.getD j (0, 0)).1 = UInt64.ofNat (r.fixed.getD j (0, 0)).2 := by
  intro l hl j hj
  have hr := work_rows ops r seg h (fixedRow.inst r.params [j])
    (by simp only [workRows, Many.eval, List.mem_append]
        exact .inl (.inl (.inr (mem_range_one _ _ _ _ _ j (by simpa using hj)))))
  have := hr l (by simp [fixedRow, TWRow.inst]) (by simpa [fixedRow, TWRow.inst] using hl)
  simp only [fixedRow, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, UInt64.xor_zero, UInt64.zero_and, UInt64.and_zero, UInt64.zero_xor,
    UInt64.xor_eq_zero_iff] at this
  have ev : (Ex.var 0).eval r.params [j] = j := rfl
  rw [fixedWord_eval r _ _ (by rw [ev]; exact hj), fixedValue_eval r _ _ (by rw [ev]; exact hj), ev] at this
  exact this.symm

/-- **Zero words.** Lane 0 holds zero from word `words` for four digest
    words and the statement's padding. -/
theorem zero_hold (hid : ∀ x, ops 0 x = x) (h : (template.piece r.params).WordsHold ops seg) :
    ∀ j < 4 + r.pad, lane r.wordVars (seg 0) 0 (r.words + j) = 0 := by
  intro j hj
  have hr := work_rows ops r seg h (zeroRow.inst r.params [j])
    (by simp only [workRows, Many.eval, List.mem_append]
        exact .inl (.inr (mem_range_one _ _ _ _ _ j (by simpa [Ex.eval] using hj))))
  have := hr 0 (by simp [zeroRow, TWRow.inst]) (by simp [zeroRow, TWRow.inst, Ex.eval])
  have ev : (Ex.var 0).eval r.params [j] = j := rfl
  simp only [zeroRow, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, UInt64.xor_zero, UInt64.zero_and, UInt64.and_zero, UInt64.zero_xor,
    UInt64.xor_eq_zero_iff, eval_add, words_eval, eval_ofNat, ev, ofNat_zero] at this
  simp only [lane]
  rw [← this]

/-- **Carried state.** Each state-in word of lane `l + 1` is the matching
    state-out word of lane `l`. -/
theorem carry_hold (hid : ∀ x, ops 0 x = x) (hin : r.s ≤ r.stateIn.length)
    (h : (template.piece r.params).WordsHold ops seg) :
    ∀ l, l + 1 < r.copies → ∀ j < r.s,
      lane r.wordVars (seg 0) (l + 1) (r.stateIn.getD j 0) = lane r.wordVars (seg 0) l (r.stateOut.getD j 0) := by
  intro l hl j hj
  have hr := work_rows ops r seg h (carryRow.inst r.params [j])
    (by simp only [workRows, Many.eval, List.mem_append]
        refine .inr ?_
        have : (Ex.lt 1 copies).eval r.params [] ≠ 0 := by simp [Ex.eval]; omega
        simp only [Many.eval, this, ite_false]
        exact mem_range_one _ _ _ _ _ j (by simpa using hj))
  have := hr (l + 1) (by simp [carryRow, TWRow.inst]) (by simp [carryRow, TWRow.inst, Ex.eval]; omega)
  have ev : (Ex.var 0).eval r.params [j] = j := rfl
  simp only [carryRow, TWRow.inst, lin_zero, WRow.crossVal, Option.map, UInt64.xor_zero, UInt64.zero_and, UInt64.and_zero, UInt64.zero_xor, TWLin.inst, WLin.eval,
    Many.eval, TWTerm.inst, TLane.inst, List.singleton_append, List.foldl_cons, List.foldl_nil, hid,
    eval_ofNat, ofNat_zero, LaneRef.resolve, UInt64.and_zero] at this
  rw [stateIn_eval r _ _ (by rw [ev]; simp only [Reg.s] at hj hin; omega),
    stateOut_eval r _ _ (by rw [ev]; exact hj), ev] at this
  have e : (((l + 1 : Nat) : Int) + off r.params [j] 0 1).toNat = l := by
    simp [off, Ex.eval]; omega
  simp only [e, UInt64.zero_xor, UInt64.xor_eq_zero_iff] at this
  exact this

end work

section groups
variable {ps : List Nat} {x : Item}
theorem in_stateLinks (h : x ∈ stateLinks.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
theorem in_constants : constants.inst ps [] ∈ (template.piece ps).items := by
  rw [items_eq]; simp
theorem in_messageLinks (h : x ∈ chainK.messageLinks.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
theorem in_digestLinks (h : x ∈ digestLinks.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
theorem in_carryLinks (h : x ∈ chainK.carryLinks.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
theorem in_chain (h : x ∈ chainK.perms.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
theorem in_hashItems (h : x ∈ hashItems.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
theorem in_publish (h : x ∈ publish.eval TItem.inst ps []) : x ∈ (template.piece ps).items := by
  rw [items_eq]; simp [h]
end groups

theorem mem_range {α β : Type} (inst : List Nat → List Nat → α → β) (ps env : List Nat)
    (n : Ex) (body : Many α) (j : Nat) (hj : j < n.eval ps env) {y : β}
    (h : y ∈ body.eval inst ps (j :: env)) : y ∈ (Many.range n body).eval inst ps env := by
  simp only [Many.eval]; exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, h⟩

theorem mem_one {α β : Type} (inst : List Nat → List Nat → α → β) (ps env : List Nat) (x : α) :
    inst ps env x ∈ (Many.one x).eval inst ps env := List.mem_singleton.2 rfl

/-! ## Links -/

section links
variable (r : Reg) (seg : Nat → Seg)

/-- **Children's state.** Lane 0's state-in words are the children's
    state words, read from their pins: child `ch` fills state-in words
    `ch * s` to `ch * s + s`. -/
theorem state_link (hin : r.stateIn.length = (1 + if r.join then 1 else 0) * r.s)
    (h : (template.piece r.params).Linked seg) :
    ∀ ch < 1 + (if r.join then 1 else 0), ∀ j < r.s,
      lane r.wordVars (seg 0) 0 (r.stateIn.getD (ch * r.s + j) 0) = seg (2 + ch) (pinAt r.pinWord (r.pos + j)) := by
  intro ch hch j hj
  have hg : j / 240 < (r.s + 239) / 240 := by omega
  have ht : j % 240 < min 240 (r.s - 240 * (j / 240)) := by omega
  have hidx : ch * r.s + j < r.stateIn.length := by
    rw [hin]
    have : ch * r.s + j < (ch + 1) * r.s := by rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  have hm := h _ (link_mem (in_stateLinks (mem_range _ _ _ _ _ ch (by simpa [Ex.eval] using hch)
    (mem_range _ _ _ _ _ (j / 240) (by simpa [Ex.eval] using hg) (mem_one _ _ _ _)))))
  have hp := hm 0 (by simp [TLink.inst, Ex.eval])
    (pairInst r.params [j % 240, j / 240, ch] _)
    (by simp only [TLink.inst]
        exact mem_range _ _ _ _ _ (j % 240) (by simpa [Ex.eval] using ht) (mem_one _ _ _ _))
  have e : 240 * (j / 240) + j % 240 = j := by omega
  simp only [TLink.inst, pairInst, compact_eval, pinWord_eval, eval_add, pos_eval, eval_mul, eval_ofNat,
    Ex.eval, List.getD_cons_zero, List.getD_cons_succ, e, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hp
  rw [stateIn_eval r _ _ (by simpa [Ex.eval, e] using hidx)] at hp
  simp only [eval_add, eval_mul, state_eval, Ex.eval, List.getD_cons_zero, List.getD_cons_succ, e] at hp
  simp only [lane, Nat.zero_mul, Nat.zero_add, pinAt]
  exact hp.symm

/-- Message word `t ≥ lead` of a lane: a published word, then the new state. -/
def msgAt (r : Reg) (t : Nat) : Nat :=
  if t - r.lead < r.own then r.pub.getD (t - r.lead) 0 else r.stateOut.getD (t - r.lead - r.own) 0

/-- **Children's digests.** The first digest block carries the (left)
    child's digest, and a Join's first message words are the right child's. -/
theorem digest_link (h : (template.piece r.params).Linked seg) :
    ∀ ch < 1 + (if r.join then 1 else 0), ∀ i < 4,
      seg (2 + ch) (pinAt r.pinWord (r.pinned + i)) = seg 1 (r.first * 32 + (4 * ch + i)) := by
  intro ch hch i hi
  have hlink := h _ (link_mem (in_digestLinks (mem_range _ _ _ _ _ ch (by simpa [Ex.eval] using hch)
    (mem_one _ _ _ _))))
  have hp := hlink 0 (by simp [TLink.inst, Ex.eval]) (pairInst r.params [i, ch] _)
    (by simp only [TLink.inst]; exact mem_range _ _ _ _ _ i (by simpa using hi) (mem_one _ _ _ _))
  simp only [TLink.inst, pairInst, compact_eval, pinWord_eval, pinned_eval, input_eval, first_eval,
    eval_add, eval_mul, eval_ofNat, Ex.eval, List.getD_cons_zero, List.getD_cons_succ,
    Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hp
  simpa [pinAt] using hp

end links

/-! ## Keccak instances, constants and the statement -/

theorem eqE_eval (ps env : List Nat) (a b : Ex) :
    (eqE a b).eval ps env = if a.eval ps env = b.eval ps env then 1 else 0 := by
  simp only [eqE, Ex.eval]
  by_cases h1 : a.eval ps env < b.eval ps env
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : b.eval ps env < a.eval ps env
    · simp [h1, h2, Nat.ne_of_gt h2]
    · simp [h1, h2]; omega

/-- Input word `t ≥ 4 + n` of a digest block with `n` message words. -/
def padVal (dom n t : Nat) : Nat := (if t = 4 + n then dom else 0) + (if t = 20 then 2 ^ 63 else 0)

section tree
variable (ops : Nat → UInt64 → UInt64) (perm : List UInt64 → List UInt64) (r : Reg) (seg : Nat → Seg)

theorem constants_rows (h : (template.piece r.params).WordsHold ops seg) :
    ∀ row ∈ (Many.app chainK.padRows portRows).eval TWRow.inst r.params [], row.Holds ops 5 seg 1 := by
  have := h _ (word_mem (in_constants (ps := r.params)))
  simpa [constants, TItem.inst, TWRegion.inst, WRegion.Holds, Ex.eval] using this

end tree

section statement
variable (r : Reg) (seg : Nat → Seg) (x : Nat → UInt64)

/-- **The statement.** The last lane's state and published words, zero
    padding (lane 0's words after the digest words), and the output of
    the last digest instance. -/
theorem published (h : (template.piece r.params).Published seg x) :
    (∀ j < r.s, x (r.pos + j) = lane r.wordVars (seg 0) (r.copies - 1) (r.stateOut.getD j 0)) ∧
    (∀ j < r.own, x (r.pos + r.s + j) = lane r.wordVars (seg 0) (r.copies - 1) (r.pub.getD j 0)) ∧
    (∀ j < r.pad, x (r.pos + r.s + r.own + j) = lane r.wordVars (seg 0) 0 (r.words + 4 + j)) ∧
    (∀ i < 4, x (r.pinned + i) = seg 1 ((r.instances + (r.hash0 - 1)) * 32 + i)) := by
  have h0 := h _ (publish_mem (in_publish (ps := r.params) (by
    simp only [publish, Many.eval]; exact List.mem_append_left _ (mem_one _ _ _ _))))
  have h1 := h _ (publish_mem (in_publish (ps := r.params) (by
    simp only [publish, Many.eval]; exact List.mem_append_right _ (mem_one _ _ _ _))))
  simp only [TPublish.inst, eval_ofNat] at h0 h1
  have hlast : last.eval r.params [] = (r.copies - 1) * 2 ^ r.wordVars := by simp [last, Ex.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have := h0 (pairInst r.params [j] _) (by
      simp only [Many.eval, List.mem_append]
      exact .inl (.inl (mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _))))
    simp only [pairInst, eval_add, pos_eval, Ex.eval, List.getD_cons_zero] at this
    rw [stateOut_eval r _ _ (by simpa [Ex.eval, Reg.s] using hj)] at this
    simp only [Ex.eval, List.getD_cons_zero] at this
    rw [this]; simp [lane, last, Ex.eval]
  · intro j hj
    have := h0 (pairInst r.params [j] _) (by
      simp only [Many.eval, List.mem_append]
      exact .inl (.inr (mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _))))
    simp only [pairInst, eval_add, pos_eval, state_eval, Ex.eval, List.getD_cons_zero] at this
    rw [pub_eval r _ _ (by simpa [Ex.eval, Reg.own] using hj)] at this
    simp only [Ex.eval, List.getD_cons_zero] at this
    rw [this]; simp [lane, last, Ex.eval]
  · intro j hj
    have := h0 (pairInst r.params [j] _) (by
      simp only [Many.eval, List.mem_append]
      exact .inr (mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _)))
    simp only [pairInst, eval_add, pos_eval, state_eval, pubWords_eval, words_eval, eval_ofNat, Ex.eval,
      List.getD_cons_zero] at this
    rw [this]; simp [lane]
  · intro i hi
    have := h1 (pairInst r.params [i] _) (mem_range _ _ _ _ _ i (by simpa using hi) (mem_one _ _ _ _))
    simp only [pairInst, eval_add, pinned_eval, output_eval, hash0_eval, eval_sub, eval_ofNat, Ex.eval,
      List.getD_cons_zero] at this
    exact this

end statement

/-! ## The rolling digest -/

/-- Input words of a digest block (`work.rs` `block`): the carried digest
    `prev` (four words), the message `chunk` (at most sixteen), domain byte
    `dom` after the chunk and the final rate bit at word 20, as the padding
    constants `padVal` write them. For a four-word `prev` this is the state
    `block` builds, since the chunk ends at or before word 20. -/
def blockInput (dom : Nat) (prev chunk : List UInt64) : List UInt64 :=
  (List.range 25).map fun t =>
    if t < 4 + chunk.length then (prev ++ chunk).getD t 0 else UInt64.ofNat (padVal dom chunk.length t)

/-- Message words `16 j` to `16 j + 15`. -/
def chunkAt (msg : List UInt64) (j : Nat) : List UInt64 := (msg.drop (16 * j)).take 16

/-- The digest after `j` blocks of `msg` from `d`. -/
def chainFrom (perm : List UInt64 → List UInt64) (dom : Nat) (msg d : List UInt64) : Nat → List UInt64
  | 0 => d
  | j + 1 => (perm (blockInput dom (chainFrom perm dom msg d j) (chunkAt msg j))).take 4

/-- `work.rs` `chain`: every block of `msg`, sixteen words at a time. -/
def digestChain (perm : List UInt64 → List UInt64) (dom : Nat) (d msg : List UInt64) : List UInt64 :=
  chainFrom perm dom msg d ((msg.length + 15) / 16)

theorem chunkAt_get (msg : List UInt64) (j i : Nat) (hi : i < 16) :
    (chunkAt msg j).getD i 0 = msg.getD (16 * j + i) 0 := by
  simp [chunkAt, List.getD, List.getElem?_take, hi]

theorem chunkAt_length (msg : List UInt64) (j : Nat) :
    (chunkAt msg j).length = min 16 (msg.length - 16 * j) := by
  simp [chunkAt] <;> omega

theorem blockInput_get (dom : Nat) (prev chunk : List UInt64) (t : Nat) (ht : t < 25) :
    (blockInput dom prev chunk).getD t 0 =
      if t < 4 + chunk.length then (prev ++ chunk).getD t 0 else UInt64.ofNat (padVal dom chunk.length t) := by
  simp [blockInput, List.getD, ht]

theorem blockInput_length (dom : Nat) (prev chunk : List UInt64) : (blockInput dom prev chunk).length = 25 := by
  simp [blockInput]

theorem eq_of_getD {l m : List UInt64} {n : Nat} (hl : l.length = n) (hm : m.length = n)
    (h : ∀ t < n, l.getD t 0 = m.getD t 0) : l = m := by
  apply List.ext_getElem (by omega)
  intro t h1 h2
  have := h t (by omega)
  simpa [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem state25_get (w : Seg) (pos t : Nat) (ht : t < 25) : (state25 w pos).getD t 0 = w (pos + t) := by
  simp [state25, List.getD, ht]

/-! ## A rolling digest (`Work.Chain`) -/

/-- The values of chain `K`'s fields at parameters `ps`, the same in every
    environment; `msgWord` reads only its argument's value. Whoever places
    `K` builds one: `workChain` for the work segment's `chainK`. -/
structure ChainAt (K : Chain) (ps : List Nat) where
  seg : Nat
  instances : Nat
  first : Nat
  copies : Nat
  len : Nat
  domain : Nat
  lead : Nat
  msgSeg : Nat
  msgStride : Nat
  msgWord : Nat → Nat
  seg_eval : ∀ env, K.seg.eval ps env = seg
  instances_eval : ∀ env, K.instances.eval ps env = instances
  first_eval : ∀ env, K.first.eval ps env = first
  copies_eval : ∀ env, K.copies.eval ps env = copies
  len_eval : ∀ env, K.len.eval ps env = len
  domain_eval : ∀ env, K.domain.eval ps env = domain
  lead_eval : ∀ env, K.lead.eval ps env = lead
  msgSeg_eval : ∀ env, K.msgSeg.eval ps env = msgSeg
  msgStride_eval : ∀ env, K.msgStride.eval ps env = msgStride
  msgWord_eval : ∀ env (e : Ex), (K.msgWord e).eval ps env = msgWord (e.eval ps env)

theorem carried_mem (ps env : List Nat) (i : Nat) (hi : i < 4) : (i, i) ∈ Chain.carried.eval pairInst ps env :=
  mem_range _ _ _ _ _ i (by simpa using hi) (mem_one _ _ _ _)

namespace ChainAt
variable {K : Chain} {ps : List Nat} (V : ChainAt K ps) (seg : Nat → Seg)

def blocks : Nat := (V.len + 15) / 16

/-- Message word `u` of chain `c`: below `lead`, input word `4 + u` of the
    first block of chain 0; then word `msgWord u` of chain `c`'s lane. -/
def word (c u : Nat) : UInt64 :=
  if u < V.lead then seg V.seg (V.first * 32 + 4 + u)
  else seg V.msgSeg (c * 2 ^ V.msgStride + V.msgWord u)

/-- The message chain `c` absorbs. -/
def message (c : Nat) : List UInt64 := (List.range V.len).map (V.word seg c)

/-- The first four output words of instance `i`. -/
def out (i : Nat) : List UInt64 := (state25 (seg V.seg) ((V.instances + i) * 32)).take 4

/-- The digest entering chain `c`: input words 0 to 3 of the first block
    of chain 0, then the last block's output of chain `c - 1`. -/
def entering : Nat → List UInt64
  | 0 => (List.range 4).map fun i => seg V.seg (V.first * 32 + i)
  | c + 1 => V.out seg (V.first + (V.blocks - 1) * V.copies + c)

/-- The four words block `j` of chain `c` carries. -/
def carriedIn (c j : Nat) : List UInt64 :=
  if j = 0 then V.entering seg c else V.out seg (V.first + (j - 1) * V.copies + c)

theorem blocks_eval (env : List Nat) : K.blocks.eval ps env = V.blocks := by
  simp [Chain.blocks, V.len_eval, blocks]

theorem message_length (c : Nat) : (V.message seg c).length = V.len := by simp [message]

theorem message_get (c u : Nat) (hu : u < V.len) : (V.message seg c).getD u 0 = V.word seg c u := by
  simp [message, List.getD, hu]

theorem out_get (i t : Nat) (ht : t < 4) : (V.out seg i).getD t 0 = seg V.seg ((V.instances + i) * 32 + t) := by
  simp [out, state25, List.getD, List.getElem?_take, ht, show t < 25 by omega]

theorem entering_length (c : Nat) : (V.entering seg c).length = 4 := by
  cases c <;> simp [entering, out, state25]

theorem carriedIn_length (c j : Nat) : (V.carriedIn seg c j).length = 4 := by
  unfold carriedIn; split
  · exact V.entering_length seg c
  · simp [out, state25]

section holds
variable (ops : Nat → UInt64 → UInt64) (perm : List UInt64 → List UInt64) (p : Piece) (env : List Nat)

/-- **Message words.** Word `16 j + i ≥ lead` of chain `c` is input word
    `4 + i` of its block `j`. -/
theorem message_link (hI : ∀ x ∈ K.items.eval TItem.inst ps env, x ∈ p.items) (hL : p.Linked seg) :
    ∀ j < V.blocks, ∀ c < V.copies, ∀ i < 16, V.lead ≤ 16 * j + i → 16 * j + i < V.len →
      seg V.msgSeg (c * 2 ^ V.msgStride + V.msgWord (16 * j + i)) =
        seg V.seg ((V.first + j * V.copies + c) * 32 + 4 + i) := by
  intro j hj c hc i hi hl hm
  have hw : ¬ (K.inMessage (16 * .var 1 + .var 0)).eval ps (i :: j :: env) = 0 := by
    simp only [Chain.inMessage, Ex.eval, V.lead_eval, V.len_eval, eval_add, eval_mul, eval_ofNat,
      List.getD_cons_zero, List.getD_cons_succ]
    have : ¬ (16 * j + i < V.lead) := by omega
    simp [this, hm]
  have hlink := hL _ (link_mem (hI _ (List.mem_append_left _ (List.mem_append_left _
    (mem_range _ _ _ _ _ j (by rw [V.blocks_eval]; exact hj) (mem_one _ _ _ _))))))
  have hp := hlink c (by simpa [TLink.inst, V.copies_eval] using hc) (pairInst ps (i :: j :: env) _)
    (by simp only [TLink.inst]
        exact mem_range _ _ _ _ _ i (by simpa using hi)
          (by simp only [Many.eval, ite_eq_right hw]; exact mem_one _ _ _ _))
  simp only [TLink.inst, pairInst, strideIf_eval, V.copies_eval, V.msgStride_eval, V.msgSeg_eval,
    V.seg_eval, V.first_eval, V.msgWord_eval, input_eval, eval_add, eval_mul, eval_ofNat, Ex.eval,
    List.getD_cons_zero, List.getD_cons_succ, mul_stride hc, Nat.zero_add] at hp
  rw [hp]; congr 1; simp only [Nat.add_mul]; omega

/-- **Carried digest across chains.** The first block of chain `c + 1`
    carries the last block of chain `c`. -/
theorem cross_link (hI : ∀ x ∈ K.items.eval TItem.inst ps env, x ∈ p.items) (hL : p.Linked seg) :
    ∀ c, c + 1 < V.copies → ∀ i < 4,
      seg V.seg ((V.instances + (V.first + (V.blocks - 1) * V.copies + c)) * 32 + i) =
        seg V.seg ((V.first + 1 + c) * 32 + i) := by
  intro c hc i hi
  have hw : ¬ (Ex.lt 1 K.copies).eval ps env = 0 := by simp [Ex.eval, V.copies_eval]; omega
  have hlink := hL _ (link_mem (hI _ (List.mem_append_left _ (List.mem_append_right _ (by
    simp only [Chain.carryLinks, Many.eval, List.mem_append, ite_eq_right hw]
    exact .inl (mem_one _ _ _ _))))))
  have hp := hlink c (by simp [TLink.inst, Ex.eval, V.copies_eval]; omega) (i, i)
    (by simp only [TLink.inst]; exact carried_mem _ _ i hi)
  have hc' : c < V.copies - 1 := by omega
  simp only [TLink.inst, pairInst, strideIf_eval, V.copies_eval, V.seg_eval, input_eval, Chain.output,
    V.first_eval, V.blocks_eval, V.instances_eval, eval_add, eval_sub, eval_mul, eval_ofNat, Ex.eval,
    List.getD_cons_zero, mul_stride hc'] at hp
  rw [show (V.instances + (V.first + (V.blocks - 1) * V.copies + c)) * 32 + i =
      (V.instances + (V.first + (V.blocks - 1) * V.copies)) * 32 + c * 2 ^ 5 + i by
        simp only [Nat.add_mul]; omega, hp]
  congr 1; simp only [Nat.add_mul]

/-- **Carried digest between blocks.** Block `j + 1` of each chain carries
    block `j`. -/
theorem carry_link (hI : ∀ x ∈ K.items.eval TItem.inst ps env, x ∈ p.items) (hL : p.Linked seg) :
    ∀ j, j + 1 < V.blocks → ∀ c < V.copies, ∀ i < 4,
      seg V.seg ((V.instances + (V.first + j * V.copies + c)) * 32 + i) =
        seg V.seg ((V.first + (j + 1) * V.copies + c) * 32 + i) := by
  intro j hj c hc i hi
  have hlink := hL _ (link_mem (hI _ (List.mem_append_left _ (List.mem_append_right _ (by
    simp only [Chain.carryLinks, Many.eval, List.mem_append]
    exact .inr (mem_range _ _ _ _ _ j (by simp only [eval_sub, V.blocks_eval, eval_ofNat]; omega)
      (mem_one _ _ _ _)))))))
  have hp := hlink c (by simpa [TLink.inst, V.copies_eval] using hc) (i, i)
    (by simp only [TLink.inst]; exact carried_mem _ _ i hi)
  simp only [TLink.inst, pairInst, strideIf_eval, V.copies_eval, V.seg_eval, input_eval, Chain.output,
    V.first_eval, V.instances_eval, eval_add, eval_mul, eval_ofNat, Ex.eval, List.getD_cons_zero,
    List.getD_cons_succ, mul_stride hc] at hp
  rw [show (V.instances + (V.first + j * V.copies + c)) * 32 + i =
      (V.instances + (V.first + j * V.copies)) * 32 + c * 2 ^ 5 + i by simp only [Nat.add_mul]; omega, hp]
  congr 1; simp only [Nat.add_mul]

/-- **Digest permutations.** Every block of every chain is one permutation. -/
theorem chain_perm (hI : ∀ x ∈ K.items.eval TItem.inst ps env, x ∈ p.items)
    (hP : p.Permuted perm seg) :
    ∀ c < V.copies, ∀ j < V.blocks,
      state25 (seg V.seg) ((V.instances + (V.first + j * V.copies + c)) * 32) =
        perm (state25 (seg V.seg) ((V.first + j * V.copies + c) * 32)) := by
  intro c hc j hj
  have hq := hP _ (tperm_mem (hI _ (List.mem_append_right _ (mem_range _ _ _ _ _ c
    (by rw [V.copies_eval]; exact hc)
    (mem_range _ _ _ _ _ j (by rw [V.blocks_eval]; exact hj)
      (by simp only [Many.eval]; exact List.mem_append_right _ (mem_one _ _ _ _)))))))
  have := hq 0 (by simp [TPerm.inst])
  simpa [TPerm.inst, Chain.inst, Chain.output, Ex.eval, V.seg_eval, V.first_eval, V.copies_eval,
    V.instances_eval] using this

/-- **Padding.** Words 20 to 31 of every full block, and words `4 + rem`
    to 31 of a last partial block, are the padding constants. -/
theorem pad_hold (hid : ∀ x, ops 0 x = x)
    (hR : ∀ row ∈ K.padRows.eval TWRow.inst ps env, row.Holds ops 5 seg V.seg) :
    (∀ j < V.len / 16, ∀ c < V.copies, ∀ t, 20 ≤ t → t < 32 →
      seg V.seg ((V.first + j * V.copies + c) * 32 + t) = UInt64.ofNat (padVal V.domain 16 t)) ∧
    (V.len / 16 < V.blocks → ∀ c < V.copies, ∀ t, 4 + V.len % 16 ≤ t → t < 32 →
      seg V.seg ((V.first + V.len / 16 * V.copies + c) * 32 + t) =
        UInt64.ofNat (padVal V.domain (V.len % 16) t)) := by
  have hfull : ∀ env, K.full.eval ps env = V.len / 16 := fun env => by simp [Chain.full, V.len_eval]
  have hrem : ∀ env, K.rem.eval ps env = V.len % 16 := fun env => by simp [Chain.rem, V.len_eval]
  constructor
  · intro j hj c hc t ht1 ht2
    have hw : ¬ K.full.eval ps env = 0 := by rw [hfull]; omega
    have hr := hR _ (by
      simp only [Many.eval, Chain.padRows, List.mem_append, ite_eq_right hw]
      exact .inl (mem_range _ _ _ _ _ (t - 20) (by simp; omega) (mem_one _ _ _ _)))
    have hlt : j * V.copies + c < V.len / 16 * V.copies := by
      have := Nat.mul_le_mul_right V.copies (show j + 1 ≤ V.len / 16 by omega)
      rw [Nat.succ_mul] at this; omega
    have := hr (V.first + j * V.copies + c) (by simp [TWRow.inst, V.first_eval]; omega)
      (by simp [TWRow.inst, V.first_eval, hfull, V.copies_eval]; omega)
    simp only [TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, UInt64.xor_zero,
      UInt64.zero_and, UInt64.and_zero, UInt64.zero_xor, UInt64.xor_eq_zero_iff, Chain.padConst, Ex.eval,
      eqE_eval, eval_add, eval_ofNat, V.domain_eval, List.getD_cons_zero] at this
    rw [show 20 + (t - 20) = t by omega] at this
    rw [show (V.first + j * V.copies + c) * 32 + t = (V.first + j * V.copies + c) * 2 ^ 5 + t by rfl,
      ← this]
    simp only [padVal]
    by_cases e1 : t = 4 + 16 <;> by_cases e2 : t = 20 <;> simp [e1, e2]
  · intro hb c hc t ht1 ht2
    have hw : ¬ (Ex.lt K.full K.blocks).eval ps env = 0 := by
      simp [Ex.eval, hfull, V.blocks_eval]; omega
    have hr := hR _ (by
      simp only [Many.eval, Chain.padRows, List.mem_append, ite_eq_right hw]
      exact .inr (mem_range _ _ _ _ _ (t - 4 - V.len % 16) (by simp [hrem]; omega) (mem_one _ _ _ _)))
    have := hr (V.first + V.len / 16 * V.copies + c) (by simp [TWRow.inst, V.first_eval, hfull, V.copies_eval])
      (by simp [TWRow.inst, V.first_eval, hfull, V.copies_eval]; omega)
    simp only [TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, UInt64.xor_zero,
      UInt64.zero_and, UInt64.and_zero, UInt64.zero_xor, UInt64.xor_eq_zero_iff, Chain.padConst, Ex.eval,
      eqE_eval, eval_add, eval_ofNat, V.domain_eval, hrem, List.getD_cons_zero] at this
    rw [show 4 + V.len % 16 + (t - 4 - V.len % 16) = t by omega] at this
    rw [show (V.first + V.len / 16 * V.copies + c) * 32 + t =
      (V.first + V.len / 16 * V.copies + c) * 2 ^ 5 + t by rfl, ← this]
    simp only [padVal]
    by_cases e1 : t = 4 + V.len % 16 <;> by_cases e2 : t = 20 <;> simp [e1, e2]

/-- **Block inputs.** Every input word of block `j` of chain `c` is the
    word `blockInput` gives for the carried digest and the message chunk. -/
theorem input_word (hid : ∀ x, ops 0 x = x)
    (hI : ∀ x ∈ K.items.eval TItem.inst ps env, x ∈ p.items)
    (hR : ∀ row ∈ K.padRows.eval TWRow.inst ps env, row.Holds ops 5 seg V.seg) (hL : p.Linked seg)
    (hlead : 0 < V.lead → V.copies = 1) (h16 : V.lead ≤ 16) :
    ∀ c < V.copies, ∀ j < V.blocks, ∀ t < 25,
      seg V.seg ((V.first + j * V.copies + c) * 32 + t) =
        (blockInput V.domain (V.carriedIn seg c j) (chunkAt (V.message seg c) j)).getD t 0 := by
  intro c hc j hj t ht
  rw [blockInput_get _ _ _ _ ht, chunkAt_length, V.message_length]
  have hb : j < (V.len + 15) / 16 := hj
  by_cases hA : t < 4 + min 16 (V.len - 16 * j)
  · rw [ite_eq_left hA]
    by_cases h4 : t < 4
    · rw [getD_left 0 (by rw [V.carriedIn_length]; exact h4)]
      unfold carriedIn
      by_cases hj0 : j = 0
      · subst hj0
        simp only [ite_true]
        cases c with
        | zero =>
          simp [entering, List.getD, h4]
        | succ c' =>
          simp only [entering]
          rw [V.out_get seg _ t h4, V.cross_link seg p env hI hL c' hc t h4]
          congr 1; simp only [Nat.zero_mul, Nat.add_zero]; omega
      · simp only [hj0, ite_false]
        rw [V.out_get seg _ t h4, V.carry_link seg p env hI hL (j - 1) (by omega) c hc t h4,
          show j - 1 + 1 = j by omega]
    · rw [getD_right 0 (by rw [V.carriedIn_length]; omega), V.carriedIn_length,
        chunkAt_get _ _ _ (by omega)]
      have hu : 16 * j + (t - 4) < V.len := by omega
      rw [V.message_get seg c _ hu, word]
      by_cases hl : 16 * j + (t - 4) < V.lead
      · have hj0 : j = 0 := by omega
        have hc0 : c = 0 := by have := hlead (by omega); omega
        subst hj0; subst hc0
        rw [ite_eq_left hl]; congr 1; omega
      · rw [ite_eq_right hl, V.message_link seg p env hI hL j hj c hc (t - 4) (by omega) (by omega) hu]
        congr 1; omega
  · rw [ite_eq_right hA]
    have pads := V.pad_hold seg ops env hid hR
    by_cases hf : j < V.len / 16
    · rw [show min 16 (V.len - 16 * j) = 16 by omega]
      exact pads.1 j hf c hc t (by omega) (by omega)
    · have hjf : j = V.len / 16 := by omega
      subst hjf
      rw [show min 16 (V.len - 16 * (V.len / 16)) = V.len % 16 by omega]
      exact pads.2 (by simp only [blocks]; omega) c hc t (by omega) (by omega)

/-- **The rolling digest.** For every chain `K` with field values `V`, on
    a table whose links, instances and padding rows satisfy `K.items` and
    `K.padRows`, the digest entering chain `c + 1` is the block chain of
    chain `c`'s message from the digest entering `c`.

    Hypotheses: `hI` and `hR` say the piece holds the chain's items and
    its padding rows hold, which the user's template and its word region
    give; `hL` and `hP` are the checks of `StructuredLinkCo` and the Keccak
    coprocessor (`perm` is Keccak-p[1600,12] there); `hid` is the reading
    of shift code 0; `hlead`, `h16` and `hlen` are the shape of the
    user's chain (lead words only with one chain, inside the first block,
    a nonempty message). -/
theorem chain_holds (hid : ∀ x, ops 0 x = x)
    (hI : ∀ x ∈ K.items.eval TItem.inst ps env, x ∈ p.items)
    (hR : ∀ row ∈ K.padRows.eval TWRow.inst ps env, row.Holds ops 5 seg V.seg)
    (hL : p.Linked seg) (hP : p.Permuted perm seg)
    (hlead : 0 < V.lead → V.copies = 1) (h16 : V.lead ≤ 16) (hlen : 0 < V.len) :
    ∀ c < V.copies, V.entering seg (c + 1) = digestChain perm V.domain (V.entering seg c) (V.message seg c) := by
  intro c hc
  have block : ∀ j < V.blocks, V.out seg (V.first + j * V.copies + c) =
      chainFrom perm V.domain (V.message seg c) (V.entering seg c) (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hin : state25 (seg V.seg) ((V.first + 0 * V.copies + c) * 32) =
          blockInput V.domain (V.carriedIn seg c 0) (chunkAt (V.message seg c) 0) :=
        eq_of_getD (by simp [state25]) (blockInput_length _ _ _) fun t ht => by
          rw [state25_get _ _ _ ht]; exact V.input_word seg ops p env hid hI hR hL hlead h16 c hc 0 hj t ht
      show (state25 (seg V.seg) ((V.instances + (V.first + 0 * V.copies + c)) * 32)).take 4 = _
      rw [V.chain_perm seg perm p env hI hP c hc 0 hj, hin]
      rfl
    | succ j ih =>
      intro hj
      have hin : state25 (seg V.seg) ((V.first + (j + 1) * V.copies + c) * 32) =
          blockInput V.domain (V.carriedIn seg c (j + 1)) (chunkAt (V.message seg c) (j + 1)) :=
        eq_of_getD (by simp [state25]) (blockInput_length _ _ _) fun t ht => by
          rw [state25_get _ _ _ ht]; exact V.input_word seg ops p env hid hI hR hL hlead h16 c hc (j + 1) hj t ht
      have hc' : V.carriedIn seg c (j + 1) = V.out seg (V.first + j * V.copies + c) := by
        simp only [carriedIn, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hc', ih (by omega)] at hin
      show (state25 (seg V.seg) ((V.instances + (V.first + (j + 1) * V.copies + c)) * 32)).take 4 = _
      rw [V.chain_perm seg perm p env hI hP c hc (j + 1) hj, hin]
      rfl
  have hb : 0 < V.blocks := by simp only [blocks]; omega
  show V.out seg (V.first + (V.blocks - 1) * V.copies + c) = _
  rw [block (V.blocks - 1) (by omega), digestChain, V.message_length,
    show V.blocks - 1 + 1 = (V.len + 15) / 16 by simp only [blocks] at hb ⊢; omega]

end holds
end ChainAt

section digest
variable (perm : List UInt64 → List UInt64) (r : Reg) (seg : Nat → Seg)

/-- Child `ch`'s digest words, read from its pins. -/
def childDigest (ch : Nat) : List UInt64 :=
  (List.range 4).map fun i => seg (2 + ch) (pinAt r.pinWord (r.pinned + i))

/-- The message lane `c` absorbs: a Join's right digest, its published
    words, its new state. -/
def laneMessage (c : Nat) : List UInt64 :=
  (if r.join then childDigest r seg 1 else []) ++ r.pub.map (lane r.wordVars (seg 0) c) ++
    r.stateOut.map (lane r.wordVars (seg 0) c)

/-- The first four output words of digest instance `i`. -/
def outDigest (i : Nat) : List UInt64 := (state25 (seg 1) ((r.instances + i) * 32)).take 4

/-- The digest entering application `c`: the (left) child's, then the
    output of the last block of application `c - 1`. -/
def entering : Nat → List UInt64
  | 0 => childDigest r seg 0
  | c + 1 => outDigest r seg (r.first + (r.blocks - 1) * r.copies + c)

theorem laneMessage_length (c : Nat) : (laneMessage r seg c).length = r.mlen := by
  simp only [laneMessage, Reg.mlen, Reg.lead, Reg.own, Reg.s, List.length_append, List.length_map]
  split <;> simp [childDigest]

theorem laneMessage_get (c u : Nat) (hl : r.lead ≤ u) (hu : u < r.mlen) :
    (laneMessage r seg c).getD u 0 = lane r.wordVars (seg 0) c (msgAt r u) := by
  have hlen : (if r.join then childDigest r seg 1 else []).length = r.lead := by
    simp only [Reg.lead]; split <;> simp [childDigest]
  simp only [laneMessage, List.append_assoc]
  rw [getD_right 0 (by omega), hlen, msgAt]
  by_cases hp : u - r.lead < r.own
  · rw [getD_left 0 (by simpa [Reg.own] using hp)]
    simp only [hp, ite_true]
    simp [List.getD, List.getElem?_eq_getElem (show u - r.lead < r.pub.length by simpa [Reg.own] using hp)]
  · rw [getD_right 0 (by simp [Reg.own] at hp ⊢; omega)]
    simp only [hp, ite_false, List.length_map]
    have : u - r.lead - r.pub.length < r.stateOut.length := by
      simp only [Reg.mlen, Reg.own, Reg.s] at hu hp ⊢; omega
    simp [List.getD, List.getElem?_eq_getElem this, Reg.own]

theorem laneMessage_lead (c u : Nat) (hj : r.join) (hu : u < 4) :
    (laneMessage r seg c).getD u 0 = seg 3 (pinAt r.pinWord (r.pinned + u)) := by
  simp only [laneMessage, hj, ite_true, List.append_assoc]
  rw [getD_left 0 (by simp [childDigest]; omega)]
  simp [childDigest, List.getD, hu]

theorem outDigest_get (i t : Nat) (ht : t < 4) :
    (outDigest r seg i).getD t 0 = seg 1 ((r.instances + i) * 32 + t) := by
  simp [outDigest, state25, List.getD, List.getElem?_take, ht, show t < 25 by omega]

theorem childDigest_get (ch t : Nat) (ht : t < 4) :
    (childDigest r seg ch).getD t 0 = seg (2 + ch) (pinAt r.pinWord (r.pinned + t)) := by
  simp [childDigest, List.getD, ht]

theorem entering_length (c : Nat) : (entering r seg c).length = 4 := by
  cases c <;> simp [entering, childDigest, outDigest, state25]

/-- The values of the work segment's chain `chainK` at `r.params`. -/
def workChain (r : Reg) : ChainAt chainK r.params where
  seg := 1
  instances := r.instances
  first := r.first
  copies := r.copies
  len := r.mlen
  domain := r.dom
  lead := r.lead
  msgSeg := 0
  msgStride := r.wordVars
  msgWord u := (Work.msgWord (.lit u)).eval r.params []
  seg_eval _ := rfl
  instances_eval env := instances_eval r env
  first_eval env := first_eval r env
  copies_eval env := copies_eval r env
  len_eval env := message_eval r env
  domain_eval env := domain_eval r env
  lead_eval env := lead_eval r env
  msgSeg_eval _ := rfl
  msgStride_eval env := wordVars_eval r env
  msgWord_eval _ _ := rfl

theorem msgWord_at (r : Reg) (u : Nat) (hl : r.lead ≤ u) (hu : u < r.mlen) :
    (workChain r).msgWord u = msgAt r u := by
  show (Work.msgWord (.lit u)).eval r.params [] = msgAt r u
  simp only [Work.msgWord, Ex.eval, eval_sub, lead_eval, pubWords_eval, msgAt]
  by_cases hp : u - r.lead < r.own
  · simp only [hp, ite_true, Nat.one_ne_zero, ite_false]
    rw [pub_eval r _ _ (by simpa [Ex.eval, Reg.own] using hp)]
    simp [Ex.eval]
  · simp only [hp, ite_false, ite_true]
    rw [stateOut_eval r _ _ (by simp [Ex.eval, Reg.mlen, Reg.s] at hu ⊢; omega)]
    simp [Ex.eval]

/-- **The rolling digest.** On a table satisfying the template, the digest
    entering application `c + 1` is the block chain of application `c`'s
    message from the digest entering it: `ChainAt.chain_holds` for
    `chainK`, with the children's digests linked into the first block. -/
theorem digest_hold (ops : Nat → UInt64 → UInt64) (hid : ∀ x, ops 0 x = x)
    (hj1 : r.join → r.copies = 1) (hs : 0 < r.s)
    (hW : (template.piece r.params).WordsHold ops seg) (hL : (template.piece r.params).Linked seg)
    (hP : (template.piece r.params).Permuted perm seg) :
    ∀ c < r.copies, entering r seg (c + 1) = digestChain perm r.dom (entering r seg c) (laneMessage r seg c) := by
  have hI : ∀ x ∈ chainK.items.eval TItem.inst r.params [], x ∈ (template.piece r.params).items := by
    intro x hx
    simp only [Chain.items, Many.eval, List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact in_messageLinks h
    · exact in_carryLinks h
    · exact in_chain h
  have hR : ∀ row ∈ chainK.padRows.eval TWRow.inst r.params [], row.Holds ops 5 seg (workChain r).seg :=
    fun row h => constants_rows ops r seg hW row (List.mem_append_left _ h)
  have hlead : 0 < (workChain r).lead → (workChain r).copies = 1 := by
    intro h
    show r.copies = 1
    apply hj1
    change 0 < r.lead at h
    simp only [Reg.lead] at h
    split at h <;> simp_all
  have h16 : (workChain r).lead ≤ 16 := by
    show r.lead ≤ 16
    simp only [Reg.lead]; split <;> omega
  have hlen : 0 < (workChain r).len := by
    show 0 < r.mlen
    simp only [Reg.mlen]; omega
  have hent : ∀ c, entering r seg c = (workChain r).entering seg c := by
    intro c
    cases c with
    | zero =>
      show childDigest r seg 0 = (List.range 4).map fun i => seg 1 (r.first * 32 + i)
      apply List.map_congr_left
      intro i hi
      have := digest_link r seg hL 0 (by split <;> omega) i (List.mem_range.1 hi)
      simpa using this
    | succ c => rfl
  have hmsg : ∀ c, laneMessage r seg c = (workChain r).message seg c := by
    intro c
    refine eq_of_getD (n := r.mlen) (laneMessage_length r seg c) ((workChain r).message_length seg c)
      fun u hu => ?_
    rw [(workChain r).message_get seg c u hu, ChainAt.word]
    by_cases hl : u < r.lead
    · have hjn : r.join := by simp only [Reg.lead] at hl; split at hl <;> simp_all
      have hu4 : u < 4 := by simp only [Reg.lead, hjn, ite_true] at hl; omega
      rw [ite_eq_left (show u < (workChain r).lead from hl), laneMessage_lead r seg c u hjn hu4,
        digest_link r seg hL 1 (by simp [hjn]) u hu4]
      show seg 1 _ = seg 1 (r.first * 32 + 4 + u)
      congr 1; omega
    · rw [ite_eq_right (show ¬ u < (workChain r).lead from hl), laneMessage_get r seg c u (by omega) hu,
        msgWord_at r u (by omega) hu]
      rfl
  intro c hc
  rw [hent, hent, hmsg]
  exact (workChain r).chain_holds seg ops perm _ [] hid hI hR hL hP hlead h16 hlen c hc

end digest

/-! ## Hash ports -/

/-- Hash port `q`'s input and output words. -/
def portIn (r : Reg) (q : Nat) : List Nat := (r.hashes.getD q ([], [])).1
def portOut (r : Reg) (q : Nat) : List Nat := (r.hashes.getD q ([], [])).2

/-- The tree instance of block `t` of port `q` in application `c`. -/
def portAt (r : Reg) (q t c : Nat) : Nat := r.hash0 + (r.portOffset q + t) * r.copies + c

/-- Rate word `i` of block `t` past `n` input words: the domain byte right
    after them, the final bit in word 16 of the last block. -/
def padNum (n t i : Nat) : Nat := (if 17 * t + i = n then 0x1f else 0) + (if i = 16 ∧ t = n / 17 then 2 ^ 63 else 0)

/-- Rate word `i` of block `t` of the sponge's padded input. -/
def spongeWord (msg : List UInt64) (t i : Nat) : UInt64 :=
  if 17 * t + i < msg.length then msg.getD (17 * t + i) 0 else UInt64.ofNat (padNum msg.length t i)

/-- A block's permutation input: the state before it with the block's rate
    words XORed in. -/
def blockIn (prev msg : List UInt64) (t : Nat) : List UInt64 :=
  (List.range 25).map fun i => prev.getD i 0 ^^^ if i < 17 then spongeWord msg t i else 0

/-- The state after block `t`. -/
def spongeFrom (perm : List UInt64 → List UInt64) (msg : List UInt64) : Nat → List UInt64
  | 0 => perm (blockIn [] msg 0)
  | t + 1 => perm (blockIn (spongeFrom perm msg t) msg (t + 1))

/-- `HashPort`'s sponge: the state after the last block, `msg.length / 17`. -/
def sponge (perm : List UInt64 → List UInt64) (msg : List UInt64) : List UInt64 :=
  spongeFrom perm msg (msg.length / 17)

section ports
variable (ops : Nat → UInt64 → UInt64) (perm : List UInt64 → List UInt64) (r : Reg) (seg : Nat → Seg)

theorem port_list (env : List Nat) (q : Ex) (t : Nat) (ht : t < 3) (hq : q.eval r.params env < r.hashes.length) :
    (6 + 3 * q + .lit t : Ex).eval r.params env < r.lists.length ∧
    r.lists.getD ((6 + 3 * q + .lit t : Ex).eval r.params env) [] =
      [portIn r (q.eval r.params env), portOut r (q.eval r.params env),
        [r.portOffset (q.eval r.params env)]].getD t [] := by
  simp only [eval_add, eval_mul, eval_ofNat, Ex.eval]
  refine ⟨by rw [lists_length]; omega, ?_⟩
  rw [Nat.add_assoc]; exact lists_hash r _ _ hq ht

theorem hashIn_eval (env : List Nat) (q j : Ex) (hq : q.eval r.params env < r.hashes.length)
    (hj : j.eval r.params env < (portIn r (q.eval r.params env)).length) :
    (hashIn q j).eval r.params env = (portIn r (q.eval r.params env)).getD (j.eval r.params env) 0 := by
  obtain ⟨hl, e⟩ := port_list r env q 0 (by decide) hq
  have e' : (6 + 3 * q : Ex).eval r.params env = (6 + 3 * q + .lit 0 : Ex).eval r.params env := by
    simp [Ex.eval]
  simp only [hashIn]
  rw [el_eval r env _ _ (by rw [e']; exact hl) (by rw [e', e]; simpa using hj), e', e]; simp

theorem hashInLen_eval (env : List Nat) (q : Ex) (hq : q.eval r.params env < r.hashes.length) :
    (hashInLen q).eval r.params env = (portIn r (q.eval r.params env)).length := by
  obtain ⟨hl, e⟩ := port_list r env q 0 (by decide) hq
  have e' : (6 + 3 * q : Ex).eval r.params env = (6 + 3 * q + .lit 0 : Ex).eval r.params env := by
    simp [Ex.eval]
  simp only [hashInLen]
  rw [len_eval r env _ (by rw [e']; exact hl), e', e]; simp

theorem hashOut_eval (env : List Nat) (q j : Ex) (hq : q.eval r.params env < r.hashes.length)
    (hj : j.eval r.params env < (portOut r (q.eval r.params env)).length) :
    (hashOut q j).eval r.params env = (portOut r (q.eval r.params env)).getD (j.eval r.params env) 0 := by
  obtain ⟨hl, e⟩ := port_list r env q 1 (by decide) hq
  have e' : (7 + 3 * q : Ex).eval r.params env = (6 + 3 * q + .lit 1 : Ex).eval r.params env := by
    simp [Ex.eval]; omega
  simp only [hashOut]
  rw [el_eval r env _ _ (by rw [e']; exact hl) (by rw [e', e]; simpa using hj), e', e]; simp

theorem hashOutLen_eval (env : List Nat) (q : Ex) (hq : q.eval r.params env < r.hashes.length) :
    (hashOutLen q).eval r.params env = (portOut r (q.eval r.params env)).length := by
  obtain ⟨hl, e⟩ := port_list r env q 1 (by decide) hq
  have e' : (7 + 3 * q : Ex).eval r.params env = (6 + 3 * q + .lit 1 : Ex).eval r.params env := by
    simp [Ex.eval]; omega
  simp only [hashOutLen]
  rw [len_eval r env _ (by rw [e']; exact hl), e', e]; simp

theorem portInst_eval (env : List Nat) (q t : Ex) (hq : q.eval r.params env < r.hashes.length) :
    (portInst q t).eval r.params env = r.hash0 + (r.portOffset (q.eval r.params env) + t.eval r.params env) * r.copies := by
  obtain ⟨hl, e⟩ := port_list r env q 2 (by decide) hq
  have e' : (8 + 3 * q : Ex).eval r.params env = (6 + 3 * q + .lit 2 : Ex).eval r.params env := by
    simp [Ex.eval]; omega
  simp only [portInst, portOffset, eval_add, eval_mul, hash0_eval, copies_eval]
  rw [el_eval r env _ _ (by rw [e']; exact hl) (by rw [e', e]; simp), e', e]; simp

theorem portBlocks_eval (env : List Nat) (q : Ex) (hq : q.eval r.params env < r.hashes.length) :
    (portBlocksE q).eval r.params env = (portIn r (q.eval r.params env)).length / 17 + 1 := by
  simp only [portBlocksE, eval_add, eval_div, eval_ofNat, hashInLen_eval r env q hq]

theorem ones_and (x : UInt64) : UInt64.ofNat (2 ^ 64 - 1) &&& x = x := by
  apply UInt64.toBitVec_inj.1
  simp only [UInt64.toBitVec_and]
  have : (UInt64.ofNat (2 ^ 64 - 1)).toBitVec = BitVec.allOnes 64 := by decide
  rw [this, BitVec.allOnes_and]

/-- Block 0's input words: the lane's input words, then padding and zeros. -/
theorem port_first (hid : ∀ x, ops 0 x = x) (hW : (template.piece r.params).WordsHold ops seg)
    (hL : (template.piece r.params).Linked seg) :
    ∀ q < r.hashes.length, ∀ c < r.copies, ∀ i < 25,
      seg 1 (portAt r q 0 c * 32 + i) =
        (blockIn [] ((portIn r q).map (lane r.wordVars (seg 0) c)) 0).getD i 0 := by
  intro q hq c hc i hi
  have hq' : (Ex.var 0).eval r.params [q] < r.hashes.length := hq
  simp only [blockIn, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, List.getElem?_nil, Option.getD_none, UInt64.zero_xor]
  by_cases hm : i < min (portIn r q).length 17
  · -- linked from the lane
    have hl := hL _ (link_mem (in_hashItems (mem_range _ _ _ _ _ q (by simpa using hq)
      (by simp only [Many.eval]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (mem_one _ _ _ _)))))))
    have hp := hl c (by simpa [TLink.inst] using hc) (pairInst r.params [i, q] _)
      (by simp only [TLink.inst]
          exact mem_range _ _ _ _ _ i (by simp only [Ex.eval]; rw [hashInLen_eval r _ _ hq']; exact hm)
            (mem_one _ _ _ _))
    have hv := hashIn_eval r [i, q] (.var 1) (.var 0) hq (show i < (portIn r q).length by omega)
    simp only [TLink.inst, pairInst, hv, strideIf_eval, copies_eval, wordVars_eval, input_eval,
      portInst_eval r [q] (.var 0) 0 hq', eval_ofNat, Ex.eval, List.getD_cons_zero, List.getD_cons_succ,
      mul_stride hc, Nat.zero_add] at hp
    have h17 : i < 17 := by omega
    have hL' : i < (portIn r q).length := by omega
    have g : (portIn r q).getD i 0 = (portIn r q)[i] := by simp [List.getD, List.getElem?_eq_getElem hL']
    simp only [h17, ite_true, spongeWord, List.length_map, Nat.mul_zero, Nat.zero_add, hL']
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hL', Option.map_some, Option.getD_some]
    rw [g] at hp
    simp only [lane]
    rw [hp, portAt]; congr 1; simp only [Nat.add_mul, Nat.zero_add, Nat.add_zero] <;> omega
  · -- padding and zeros
    have rows := constants_rows ops r seg hW
    have hj : i - min (portIn r q).length 17 < 32 - min (portIn r q).length 17 := by omega
    have hr := rows ((portFirstRow (.var 1) (.var 0)).inst r.params [i - min (portIn r q).length 17, q])
      (List.mem_append_right _ (mem_range _ _ _ _ _ q (by simpa using hq)
        (List.mem_append_left _ (mem_range _ _ _ _ _ _
          (by simp only [eval_sub, eval_ofNat, Ex.eval]; rw [hashInLen_eval r _ _ hq']; exact hj)
          (mem_one _ _ _ _)))))
    have hq1 : (Ex.var 1).eval r.params [i - min (portIn r q).length 17, q] < r.hashes.length := hq
    have := hr (portAt r q 0 c)
      (by simp only [portFirstRow, TWRow.inst]; rw [portInst_eval r _ _ _ hq1]; simp [portAt, Ex.eval])
      (by simp only [portFirstRow, TWRow.inst]; rw [portInst_eval r _ _ _ hq1]; simp [portAt, Ex.eval]; omega)
    simp only [portFirstRow, TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map,
      UInt64.xor_zero, UInt64.zero_and, UInt64.zero_xor, UInt64.xor_eq_zero_iff] at this
    simp only [Ex.eval, eval_add, eval_ofNat, List.getD_cons_zero, List.getD_cons_succ] at this
    rw [hashInLen_eval r _ _ hq1] at this
    have ev1 : (Ex.var 1).eval r.params [i - min (portIn r q).length 17, q] = q := rfl
    have hw : (portIn r q).length.min 17 + (i - min (portIn r q).length 17) = i := by
      show min (portIn r q).length 17 + _ = i; omega
    simp only [ev1] at this
    rw [hw] at this
    rw [show portAt r q 0 c * 32 + i = portAt r q 0 c * 2 ^ 5 + i from rfl, ← this]
    simp only [portPad, Ex.eval, eqE_eval, eval_add, eval_mul, eval_ofNat, eval_sub,
      List.getD_cons_zero, List.getD_cons_succ]
    simp only [hashInLen_eval r _ _ hq1, portBlocks_eval r _ _ hq1, ev1, hw]
    by_cases h17 : i < 17
    · have hge : ¬ (17 * 0 + i < ((portIn r q).map (lane r.wordVars (seg 0) c)).length) := by
        simp at hm ⊢; omega
      simp only [h17, ite_true, spongeWord, hge, ite_false, List.length_map, padNum]
      congr 1
      by_cases e1 : i = (portIn r q).length <;> by_cases e2 : i = 16 <;>
        by_cases e3 : (portIn r q).length / 17 = 0 <;> simp [e1, e2, e3, eq_comm (a := 0)] <;>
        (intro h; exfalso; simp at hm; omega)
    · simp [h17]

theorem xor_solve {x a b : UInt64} (h : x ^^^ (a ^^^ b) = 0) : a = b ^^^ x := by
  rw [UInt64.xor_eq_zero_iff] at h; subst h
  rw [← UInt64.xor_assoc, UInt64.xor_comm b a, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

theorem xor_solve' {x a b : UInt64} (h : (x ^^^ a) ^^^ b = 0) : a = b ^^^ x := by
  rw [UInt64.xor_assoc] at h; exact xor_solve h

theorem portAt_succ (q t c : Nat) : portAt r q (t + 1) c = portAt r q t c + r.copies := by
  simp only [portAt, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega

theorem getD_map_of_lt (xs : List Nat) (f : Nat → UInt64) (n : Nat) (h : n < xs.length) :
    (xs.map f).getD n 0 = f (xs.getD n 0) := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem getD_take {l : List UInt64} {n j : Nat} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD, h]

theorem blockIn_get (prev msg : List UInt64) (t i : Nat) (hi : i < 25) :
    (blockIn prev msg t).getD i 0 = prev.getD i 0 ^^^ if i < 17 then spongeWord msg t i else 0 := by
  simp only [blockIn, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

/-- Block `t ≥ 1` of a port is a step of the template's later-block range. -/
theorem later_lt (q t : Nat) (hq : q < r.hashes.length) (ht : t + 1 < (portIn r q).length / 17 + 1) :
    t < (portBlocksE (.var 0) - 1 : Ex).eval r.params [q] := by
  have hq0 : (Ex.var 0).eval r.params [q] < r.hashes.length := hq
  rw [eval_sub, portBlocks_eval r [q] (.var 0) hq0, eval_ofNat]
  show t < (portIn r q).length / 17 + 1 - 1
  omega

/-- The `c` form of a later block's row: the block's word `i` XOR the
    previous block's output word `i`, after the constant `k`. -/
theorem carry_eval (hid : ∀ x, ops 0 x = x) (env : List Nat) (i k : Ex) (w : Seg) (l : Nat) :
    (TWLin.inst r.params env { terms := portCarry i, const := k }).eval ops 5 w l =
      (UInt64.ofNat (k.eval r.params env) ^^^ w (l * 2 ^ 5 + i.eval r.params env)) ^^^
        w (((l : Int) + off r.params env instances copies).toNat * 2 ^ 5 + i.eval r.params env) := by
  simp only [TWLin.inst, WLin.eval, portCarry, Many.eval, List.singleton_append, List.foldl_cons,
    List.foldl_nil, TWTerm.inst, TLane.inst, LaneRef.resolve, eval_ofNat, hid]

/-- A satisfied input-word row of a later block on lane `l`: the block's
    word is the previous block's output word XOR the lane's input word. -/
theorem msgRow_holds (hid : ∀ x, ops 0 x = x) (q t i : Ex) (env : List Nat) (l : Nat)
    (h : (((portMsgRow q t i none).inst r.params env).a.eval ops 5 (seg 1) l &&&
      (((portMsgRow q t i none).inst r.params env).b.eval ops 5 (seg 1) l ^^^
        ((portMsgRow q t i none).inst r.params env).crossVal ops seg l)) ^^^
      ((portMsgRow q t i none).inst r.params env).c.eval ops 5 (seg 1) l = 0) :
    seg 1 (l * 2 ^ 5 + i.eval r.params env) =
      seg 1 (((l : Int) + off r.params env instances copies).toNat * 2 ^ 5 + i.eval r.params env) ^^^
        seg 0 ((l - (portInst q t).eval r.params env) * 2 ^ r.wordVars +
          (hashIn q (17 * t + i)).eval r.params env) := by
  have ha : ((portMsgRow q t i none).inst r.params env).a.eval ops 5 (seg 1) l =
      UInt64.ofNat (2 ^ 64 - 1) := rfl
  have hb : ((portMsgRow q t i none).inst r.params env).b.eval ops 5 (seg 1) l = 0 := rfl
  have hx : ((portMsgRow q t i none).inst r.params env).crossVal ops seg l =
      seg 0 ((l - (portInst q t).eval r.params env) * 2 ^ r.wordVars +
        (hashIn q (17 * t + i)).eval r.params env) := by
    simp only [WRow.crossVal, portMsgRow, TWRow.inst, Option.map, TCross.inst, hid, eval_ofNat,
      wordVars_eval, Nat.zero_add]
  have hc : ((portMsgRow q t i none).inst r.params env).c.eval ops 5 (seg 1) l = _ :=
    carry_eval ops r hid env i 0 (seg 1) l
  rw [ha, hb, hx, hc, ones_and, UInt64.zero_xor] at h
  simp only [eval_ofNat, ofNat_zero, UInt64.zero_xor] at h
  exact xor_solve h

/-- A satisfied padding row of a later block on lane `l`: the block's word
    is the previous block's output word XOR the row's constant. -/
theorem padRow_holds (hid : ∀ x, ops 0 x = x) (q t i : Ex) (env : List Nat) (l : Nat)
    (h : (((portPadRow q t i none).inst r.params env).a.eval ops 5 (seg 1) l &&&
      (((portPadRow q t i none).inst r.params env).b.eval ops 5 (seg 1) l ^^^
        ((portPadRow q t i none).inst r.params env).crossVal ops seg l)) ^^^
      ((portPadRow q t i none).inst r.params env).c.eval ops 5 (seg 1) l = 0) :
    seg 1 (l * 2 ^ 5 + i.eval r.params env) =
      seg 1 (((l : Int) + off r.params env instances copies).toNat * 2 ^ 5 + i.eval r.params env) ^^^
        UInt64.ofNat ((Ex.ite (.lt i 17) (portPad q t i) 0).eval r.params env) := by
  have ha : ((portPadRow q t i none).inst r.params env).a.eval ops 5 (seg 1) l = 0 := rfl
  have hb : ((portPadRow q t i none).inst r.params env).b.eval ops 5 (seg 1) l = 0 := rfl
  have hx : ((portPadRow q t i none).inst r.params env).crossVal ops seg l = 0 := rfl
  have hc : ((portPadRow q t i none).inst r.params env).c.eval ops 5 (seg 1) l = _ :=
    carry_eval ops r hid env i (Ex.ite (.lt i 17) (portPad q t i) 0) (seg 1) l
  rw [ha, hb, hx, UInt64.zero_and, UInt64.zero_xor, hc] at h
  exact xor_solve' h

/-- The constraint rows of block `t + 1` of port `q` hold. -/
theorem next_rows (hW : (template.piece r.params).WordsHold ops seg) (q t i : Nat)
    (hq : q < r.hashes.length) (ht : t + 1 < (portIn r q).length / 17 + 1) (hi : i < 32) (row : WRow)
    (h : row ∈ (portNextRows (.var 2) (.var 1 + 1) (.var 0) none).eval TWRow.inst r.params [i, t, q]) :
    row.Holds ops 5 seg 1 :=
  constants_rows ops r seg hW row (List.mem_append_right _ (mem_range _ _ _ _ _ q (by simpa using hq)
    (List.mem_append_right _ (mem_range _ _ _ _ _ t (later_lt r q t hq ht)
      (mem_range _ _ _ _ _ i (by simpa using hi) h)))))

/-- Block `t + 1`'s input words: block `t`'s output words XOR the block's
    rate words (input words of the lane, or padding). -/
theorem port_next (hid : ∀ x, ops 0 x = x) (hW : (template.piece r.params).WordsHold ops seg) :
    ∀ q < r.hashes.length, ∀ c < r.copies, ∀ t, t + 1 < (portIn r q).length / 17 + 1 → ∀ i < 25,
      seg 1 (portAt r q (t + 1) c * 32 + i) =
        seg 1 ((r.instances + portAt r q t c) * 32 + i) ^^^
          (if i < 17 then spongeWord ((portIn r q).map (lane r.wordVars (seg 0) c)) (t + 1) i else 0) := by
  intro q hq c hc t ht i hi
  have hq3 : (Ex.var 2).eval r.params [i, t, q] < r.hashes.length := hq
  have hst : (portInst (.var 2) (.var 1 + 1)).eval r.params [i, t, q] =
      r.hash0 + (r.portOffset q + (t + 1)) * r.copies := portInst_eval r _ _ _ hq3
  have hlo : r.hash0 + (r.portOffset q + (t + 1)) * r.copies ≤ portAt r q (t + 1) c := by
    simp only [portAt]; omega
  have hhi : portAt r q (t + 1) c < r.hash0 + (r.portOffset q + (t + 1)) * r.copies + r.copies := by
    simp only [portAt]; omega
  have hsh : ((portAt r q (t + 1) c : Int) + off r.params [i, t, q] instances copies).toNat =
      r.instances + portAt r q t c := by
    simp only [off, instances_eval, copies_eval, portAt_succ]; omega
  have ev0 : (Ex.var 0).eval r.params [i, t, q] = i := rfl
  have hw25 : ¬ (Ex.lt (.var 0) 25).eval r.params [i, t, q] = 0 := by simp [Ex.eval, hi]
  have hmsg : (inPortMsg (.var 2) (.var 1 + 1) (.var 0)).eval r.params [i, t, q] =
      if i < 17 ∧ 17 * (t + 1) + i < (portIn r q).length then 1 else 0 := by
    simp only [inPortMsg, Ex.eval, eval_add, eval_mul, eval_ofNat, List.getD_cons_zero,
      List.getD_cons_succ, hashInLen_eval r _ _ hq3]
    by_cases h1 : i < 17 <;> by_cases h2 : 17 * (t + 1) + i < (portIn r q).length <;> simp [h1, h2]
  have hrow := next_rows ops r seg hW q t i hq ht (by omega)
  rw [show portAt r q (t + 1) c * 32 + i = portAt r q (t + 1) c * 2 ^ 5 + i from rfl]
  by_cases hm : i < 17 ∧ 17 * (t + 1) + i < (portIn r q).length
  · have hmw : ¬ (inPortMsg (.var 2) (.var 1 + 1) (.var 0)).eval r.params [i, t, q] = 0 := by
      rw [hmsg, ite_eq_left hm]; decide
    have hmem : (portMsgRow (.var 2) (.var 1 + 1) (.var 0) none).inst r.params [i, t, q] ∈
        (portNextRows (.var 2) (.var 1 + 1) (.var 0) none).eval TWRow.inst r.params [i, t, q] := by
      simp only [portNextRows, Many.eval, ite_eq_right hw25, ite_eq_right hmw]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
    have h := msgRow_holds ops r seg hid _ _ _ _ _ (hrow _ hmem (portAt r q (t + 1) c)
      (by show (portInst (.var 2) (.var 1 + 1)).eval r.params [i, t, q] ≤ _; rw [hst]; exact hlo)
      (by show _ < (portInst (.var 2) (.var 1 + 1)).eval r.params [i, t, q] + copies.eval r.params [i, t, q]
          rw [hst, copies_eval]; exact hhi))
    have hv : (hashIn (.var 2) (17 * (.var 1 + 1) + .var 0)).eval r.params [i, t, q] =
        (portIn r q).getD (17 * (t + 1) + i) 0 := hashIn_eval r [i, t, q] (.var 2) _ hq3 hm.2
    have hc' : portAt r q (t + 1) c - (r.hash0 + (r.portOffset q + (t + 1)) * r.copies) = c := by
      simp only [portAt]; omega
    rw [hsh, ev0, hst, hv, hc'] at h
    have hlen : 17 * (t + 1) + i < ((portIn r q).map (lane r.wordVars (seg 0) c)).length := by
      rw [List.length_map]; exact hm.2
    rw [h, ite_eq_left hm.1, spongeWord, ite_eq_left hlen, getD_map_of_lt _ _ _ hm.2]
    rfl
  · have hmz : (inPortMsg (.var 2) (.var 1 + 1) (.var 0)).eval r.params [i, t, q] = 0 := by
      rw [hmsg, ite_eq_right hm]
    have hmw : ¬ (1 - inPortMsg (.var 2) (.var 1 + 1) (.var 0) : Ex).eval r.params [i, t, q] = 0 := by
      rw [eval_sub, hmz, eval_ofNat]; decide
    have hmem : (portPadRow (.var 2) (.var 1 + 1) (.var 0) none).inst r.params [i, t, q] ∈
        (portNextRows (.var 2) (.var 1 + 1) (.var 0) none).eval TWRow.inst r.params [i, t, q] := by
      simp only [portNextRows, Many.eval, ite_eq_right hw25, ite_eq_right hmw]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    have h := padRow_holds ops r seg hid _ _ _ _ _ (hrow _ hmem (portAt r q (t + 1) c)
      (by show (portInst (.var 2) (.var 1 + 1)).eval r.params [i, t, q] ≤ _; rw [hst]; exact hlo)
      (by show _ < (portInst (.var 2) (.var 1 + 1)).eval r.params [i, t, q] + copies.eval r.params [i, t, q]
          rw [hst, copies_eval]; exact hhi))
    rw [hsh, ev0] at h
    have hK : UInt64.ofNat ((Ex.ite (.lt (.var 0) 17) (portPad (.var 2) (.var 1 + 1) (.var 0)) 0).eval
          r.params [i, t, q]) =
        (if i < 17 then spongeWord ((portIn r q).map (lane r.wordVars (seg 0) c)) (t + 1) i else 0) := by
      by_cases h17 : i < 17
      · have hge : ¬ 17 * (t + 1) + i < ((portIn r q).map (lane r.wordVars (seg 0) c)).length := by
          rw [List.length_map]; exact fun h => hm ⟨h17, h⟩
        rw [ite_eq_left h17, spongeWord, ite_eq_right hge, List.length_map]
        congr 1
        simp only [portPad, Ex.eval, eqE_eval, eval_add, eval_mul, eval_ofNat, eval_sub, List.getD_cons_zero,
          List.getD_cons_succ, hashInLen_eval r _ _ hq3, portBlocks_eval r _ _ hq3, padNum]
        by_cases e1 : 17 * (t + 1) + i = (portIn r q).length <;> by_cases e2 : i = 16 <;>
          by_cases e3 : t + 1 = (portIn r q).length / 17 <;> simp [e1, e2, e3, h17] <;> omega
      · rw [ite_eq_right h17]
        simp [Ex.eval, h17, ofNat_zero]
    rw [h, hK]

theorem perm_at (p : TPerm) (env : List Nat) (q t c : Nat)
    (hm : TItem.inst r.params env (.perm p) ∈ (template.piece r.params).items)
    (hP : (template.piece r.params).Permuted perm seg) (hseg : p.seg.eval r.params env = 1)
    (hs : p.src.eval r.params env = (r.hash0 + (r.portOffset q + t) * r.copies) * 32)
    (hd : p.dst.eval r.params env = (r.instances + (r.hash0 + (r.portOffset q + t) * r.copies)) * 32)
    (hst : p.stride.eval r.params env = 5) (hcnt : c < p.count.eval r.params env) :
    state25 (seg 1) ((r.instances + portAt r q t c) * 32) = perm (state25 (seg 1) (portAt r q t c * 32)) := by
  have := hP _ (tperm_mem hm) c (by simpa [TPerm.inst] using hcnt)
  simp only [TPerm.inst, hs, hd, hst, hseg] at this
  rw [show (r.instances + portAt r q t c) * 32 =
      (r.instances + (r.hash0 + (r.portOffset q + t) * r.copies)) * 32 + c * 2 ^ 5 by
        simp only [portAt, Nat.add_mul] <;> omega,
    show portAt r q t c * 32 = (r.hash0 + (r.portOffset q + t) * r.copies) * 32 + c * 2 ^ 5 by
        simp only [portAt, Nat.add_mul] <;> omega]
  exact this

/-- Every block of every port permutes, in every application. -/
theorem port_perm (hP : (template.piece r.params).Permuted perm seg) :
    ∀ q < r.hashes.length, ∀ t < (portIn r q).length / 17 + 1, ∀ c < r.copies,
      state25 (seg 1) ((r.instances + portAt r q t c) * 32) = perm (state25 (seg 1) (portAt r q t c * 32)) := by
  intro q hq t ht c hc
  cases t with
  | zero =>
    have hq' : (Ex.var 0).eval r.params [q] < r.hashes.length := hq
    refine perm_at perm r seg _ [q] q 0 c (in_hashItems (mem_range _ _ _ _ _ q (by simpa using hq)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_one _ _ _ _))))))
      hP rfl ?_ ?_ rfl (by simpa using hc)
    · simp only [input_eval, portInst_eval r _ _ _ hq']; rfl
    · simp only [output_eval, portInst_eval r _ _ _ hq']; rfl
  | succ t =>
    have hq' : (Ex.var 1).eval r.params [t, q] < r.hashes.length := hq
    refine perm_at perm r seg _ [t, q] q (t + 1) c (in_hashItems (mem_range _ _ _ _ _ q (by simpa using hq)
      (List.mem_append_left _ (List.mem_append_right _ (mem_range _ _ _ _ _ t (later_lt r q t hq ht)
        (List.mem_append_right _ (mem_one _ _ _ _)))))))
      hP rfl ?_ ?_ rfl (by simpa using hc)
    · simp only [input_eval, portInst_eval r _ _ _ hq']; rfl
    · simp only [output_eval, portInst_eval r _ _ _ hq']; rfl

/-- The lane's output words of port `q` are the first words of its last
    block's output. -/
theorem port_last (hL : (template.piece r.params).Linked seg) :
    ∀ q < r.hashes.length, ∀ c < r.copies, ∀ j < (portOut r q).length,
      lane r.wordVars (seg 0) c ((portOut r q).getD j 0) =
        seg 1 ((r.instances + portAt r q ((portIn r q).length / 17) c) * 32 + j) := by
  intro q hq c hc j hj
  have hq0 : (Ex.var 0).eval r.params [q] < r.hashes.length := hq
  have hq1 : (Ex.var 1).eval r.params [j, q] < r.hashes.length := hq
  have hl := hL _ (link_mem (in_hashItems (mem_range _ _ _ _ _ q (by simpa using hq)
    (List.mem_append_right _ (mem_one _ _ _ _)))))
  have hp := hl c (by simpa [TLink.inst] using hc) (pairInst r.params [j, q] _)
    (by simp only [TLink.inst]
        exact mem_range _ _ _ _ _ j (by rw [hashOutLen_eval r _ _ hq0]; exact hj) (mem_one _ _ _ _))
  have hv : (hashOut (.var 1) (.var 0)).eval r.params [j, q] = (portOut r q).getD j 0 :=
    hashOut_eval r [j, q] (.var 1) (.var 0) hq1 hj
  simp only [TLink.inst, pairInst, hv, strideIf_eval, copies_eval, wordVars_eval, output_eval,
    portInst_eval r [q] (.var 0) _ hq0, eval_sub, portBlocks_eval r [q] (.var 0) hq0, eval_ofNat, Ex.eval,
    List.getD_cons_zero, List.getD_cons_succ, mul_stride hc, Nat.zero_add, Nat.add_sub_cancel] at hp
  rw [show lane r.wordVars (seg 0) c ((portOut r q).getD j 0) =
    seg 0 (c * 2 ^ r.wordVars + (portOut r q).getD j 0) from rfl, ← hp]
  congr 1
  simp only [portAt, Nat.add_mul]
  omega

/-- **Hash ports.** On a table satisfying the template, the output words
    of every port of every application are the first words of the sponge
    (rate seventeen words, domain byte `0x1f`) of its input words. -/
theorem hash_hold (hid : ∀ x, ops 0 x = x) (hW : (template.piece r.params).WordsHold ops seg)
    (hL : (template.piece r.params).Linked seg) (hP : (template.piece r.params).Permuted perm seg) :
    ∀ q < r.hashes.length, ∀ c < r.copies, (portOut r q).length ≤ 25 →
      (portOut r q).map (lane r.wordVars (seg 0) c) =
        (sponge perm ((portIn r q).map (lane r.wordVars (seg 0) c))).take (portOut r q).length := by
  intro q hq c hc hout
  have block : ∀ t ≤ (portIn r q).length / 17,
      state25 (seg 1) ((r.instances + portAt r q t c) * 32) =
        spongeFrom perm ((portIn r q).map (lane r.wordVars (seg 0) c)) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [port_perm perm r seg hP q hq 0 (by omega) c hc]
      show perm _ = perm (blockIn [] _ 0)
      congr 1
      exact eq_of_getD (n := 25) (by simp [state25]) (by simp [blockIn]) fun i hi => by
        rw [state25_get _ _ _ hi]; exact port_first ops r seg hid hW hL q hq c hc i hi
    | succ t ih =>
      intro ht
      rw [port_perm perm r seg hP q hq (t + 1) (by omega) c hc]
      show perm _ = perm (blockIn (spongeFrom perm _ t) _ (t + 1))
      congr 1
      refine eq_of_getD (n := 25) (by simp [state25]) (by simp [blockIn]) fun i hi => ?_
      rw [state25_get _ _ _ hi, port_next ops r seg hid hW q hq c hc t (by omega) i hi,
        ← state25_get (seg 1) ((r.instances + portAt r q t c) * 32) i hi, ih (by omega),
        blockIn_get _ _ _ _ hi]
  rw [sponge, List.length_map, ← block _ (Nat.le_refl _)]
  refine eq_of_getD (n := (portOut r q).length) (by simp)
    (by simp only [List.length_take, state25, List.length_map, List.length_range]; omega) fun j hj => ?_
  rw [getD_map_of_lt _ _ _ hj, port_last r seg hL q hq c hc j hj, getD_take hj,
    state25_get _ _ _ (by omega)]

end ports

/-! ## The theorem -/

/-- **What a satisfying table holds.** For every registration `r` and
    every table whose word rows, links, Keccak instances and statement
    words satisfy `Work.template` at `r.params`, with `w l` the words of
    work lane `l`:

    * every lane below `copies` satisfies every program row and fixed word;
    * each state-in word of lane `l + 1` is the matching state-out word of
      lane `l`, and lane 0's state-in words are the children's pinned
      state words;
    * the digest entering application `c + 1` is the block chain of lane
      `c`'s message from the digest entering `c`, which for `c = 0` is the
      (left) child's pinned digest;
    * every hash port of every lane outputs the first words of the
      sponge of its input words (`perm` over rate-seventeen blocks, domain
      byte `0x1f`), when it has at most 25 output words;
    * the statement holds the last lane's state and published words, zero
      padding and the digest after the last lane.

    Hypotheses: `hid` (shift code 0 is the identity) holds for the reading
    of `ShiftOp::pack` codes; `hk`, `hs`, `hj1` and `hin` are what
    `Program::new`, `Program::repeated` and `work::join` require before
    registering. `hW`, `hL`, `hP` and `hX` are the checks of the key:
    `StructuredWordCo` (word rows), `StructuredLinkCo` (links), the Keccak
    coprocessor over the tree segment (`perm` is Keccak-p[1600,12] there)
    and the statement's binding of `dynamic_positions`. -/
theorem apply_holds (ops : Nat → UInt64 → UInt64) (perm : List UInt64 → List UInt64) (r : Reg)
    (seg : Nat → Seg) (x : Nat → UInt64) (hid : ∀ v, ops 0 v = v)
    (hk : 0 < r.copies) (hs : 0 < r.s) (hj1 : r.join → r.copies = 1)
    (hin : r.stateIn.length = (1 + if r.join then 1 else 0) * r.s)
    (hW : (template.piece r.params).WordsHold ops seg) (hL : (template.piece r.params).Linked seg)
    (hP : (template.piece r.params).Permuted perm seg) (hX : (template.piece r.params).Published seg x) :
    let w := lane r.wordVars (seg 0)
    (∀ l < r.copies, ∀ i < r.rows.length, RowSat ops (w l) (r.rows.getD i noRow)) ∧
    (∀ l < r.copies, ∀ j < r.fixed.length, w l (r.fixed.getD j (0, 0)).1 = UInt64.ofNat (r.fixed.getD j (0, 0)).2) ∧
    (∀ l, l + 1 < r.copies → ∀ j < r.s, w (l + 1) (r.stateIn.getD j 0) = w l (r.stateOut.getD j 0)) ∧
    (∀ ch < 1 + (if r.join then 1 else 0), ∀ j < r.s,
      w 0 (r.stateIn.getD (ch * r.s + j) 0) = seg (2 + ch) (pinAt r.pinWord (r.pos + j))) ∧
    (∀ c < r.copies, entering r seg (c + 1) = digestChain perm r.dom (entering r seg c) (laneMessage r seg c)) ∧
    (∀ q < r.hashes.length, ∀ c < r.copies, (portOut r q).length ≤ 25 →
      (portOut r q).map (w c) = (sponge perm ((portIn r q).map (w c))).take (portOut r q).length) ∧
    (∀ j < r.s, x (r.pos + j) = w (r.copies - 1) (r.stateOut.getD j 0)) ∧
    (∀ j < r.own, x (r.pos + r.s + j) = w (r.copies - 1) (r.pub.getD j 0)) ∧
    (∀ j < r.pad, x (r.pos + r.s + r.own + j) = 0) ∧
    (∀ i < 4, x (r.pinned + i) = (entering r seg r.copies).getD i 0) := by
  intro w
  have hp := published r seg x hX
  refine ⟨rows_hold ops r seg hW, fixed_hold ops r seg hid hW,
    carry_hold ops r seg hid (by rw [hin]; exact Nat.le_mul_of_pos_left _ (by omega)) hW,
    state_link r seg hin hL, digest_hold perm r seg ops hid hj1 hs hW hL hP,
    hash_hold ops perm r seg hid hW hL hP, hp.1, hp.2.1, ?_, ?_⟩
  · intro j hj
    rw [hp.2.2.1 j hj, show r.words + 4 + j = r.words + (4 + j) by omega]
    exact zero_hold ops r seg hid hW (4 + j) (by omega)
  · intro i hi
    have hb : 0 < r.blocks := by simp only [Reg.blocks, Reg.mlen]; omega
    rw [hp.2.2.2 i hi]
    obtain ⟨k, hk'⟩ : ∃ k, r.copies = k + 1 := ⟨r.copies - 1, by omega⟩
    rw [hk']
    show _ = (outDigest r seg (r.first + (r.blocks - 1) * r.copies + k)).getD i 0
    rw [outDigest_get r seg _ i hi]
    congr 2
    simp only [Reg.hash0]
    rw [hk']
    obtain ⟨b, hb'⟩ : ∃ b, r.blocks = b + 1 := ⟨r.blocks - 1, by omega⟩
    rw [hb', Nat.add_sub_cancel, Nat.succ_mul]
    omega

/-! ## The Base template -/

namespace BaseSound

open Dsig.Sheetpan.Work.Base

variable (r : Base.Reg) (env : List Nat)

def header : List Nat :=
  [if r.tip then 1 else 0, r.tipPin, r.pinWord, r.words, r.pad, r.pos, r.wordVars, r.instances, r.first,
    r.treeLaneVars]

theorem hd_eval' (i : Nat) (h : i < 10) : (hd i).eval r.params env = (header r).getD i 0 := by
  simp only [hd, Ex.eval, Base.Reg.params, header]
  exact encode_hd _ _ i (by simp; omega)

@[simp] theorem tip_eval : tip.eval r.params env = if r.tip then 1 else 0 := hd_eval' r env 0 (by decide)
@[simp] theorem tipPin_eval : tipPin.eval r.params env = r.tipPin := hd_eval' r env 1 (by decide)
@[simp] theorem pinWord_eval : Base.pinWord.eval r.params env = r.pinWord := hd_eval' r env 2 (by decide)
@[simp] theorem words_eval : Base.words.eval r.params env = r.words := hd_eval' r env 3 (by decide)
@[simp] theorem pad_eval : Base.pad.eval r.params env = r.pad := hd_eval' r env 4 (by decide)
@[simp] theorem pos_eval : Base.pos.eval r.params env = r.pos := hd_eval' r env 5 (by decide)
@[simp] theorem wordVars_eval : Base.wordVars.eval r.params env = r.wordVars := hd_eval' r env 6 (by decide)
@[simp] theorem instances_eval' : Base.instances.eval r.params env = r.instances := hd_eval' r env 7 (by decide)
@[simp] theorem first_eval' : Base.first.eval r.params env = r.first := hd_eval' r env 8 (by decide)
@[simp] theorem treeLaneVars_eval' : Base.treeLaneVars.eval r.params env = r.treeLaneVars :=
  hd_eval' r env 9 (by decide)

def lists : List (List Nat) := [r.stateOut, r.pub, r.start, r.checkpoint]

theorem list_eval (i : Nat) (hi : i < 4) (j : Ex) (hj : j.eval r.params env < ((lists r).getD i []).length) :
    (el Base.H (.lit i) j).eval r.params env = ((lists r).getD i []).getD (j.eval r.params env) 0 := by
  have := encode_el (header r) (lists r) i _ (by simp [lists]; omega) hj
  simp only [header, List.length_cons, List.length_nil] at this
  simp only [el, Base.H, Ex.eval, eval_add, eval_mul, eval_ofNat, Base.Reg.params]
  exact this

theorem len_eval' (i : Nat) (hi : i < 4) :
    (len Base.H (.lit i)).eval r.params env = ((lists r).getD i []).length := by
  have := (encode_dir (header r) (lists r) i (by simp [lists]; omega)).2
  simp only [header, List.length_cons, List.length_nil] at this
  simp only [len, Base.H, Ex.eval, eval_add, eval_mul, eval_ofNat, Base.Reg.params]
  exact this

@[simp] theorem state_eval' : Base.state.eval r.params env = r.stateOut.length := by
  simp only [Base.state]; exact len_eval' r env 0 (by decide)
@[simp] theorem pubWords_eval' : Base.pubWords.eval r.params env = r.pub.length := by
  simp only [Base.pubWords]; exact len_eval' r env 1 (by decide)
@[simp] theorem starts_eval' : Base.starts.eval r.params env = r.start.length := by
  simp only [Base.starts]; exact len_eval' r env 2 (by decide)
@[simp] theorem checkpoints_eval' : Base.checkpoints.eval r.params env = r.checkpoint.length := by
  simp only [Base.checkpoints]; exact len_eval' r env 3 (by decide)

theorem items_eq' (ps : List Nat) : (Base.template.piece ps).items =
    [Base.region.inst ps []] ++ (Many.when tip (.one tipLink)).eval TItem.inst ps [] ++
      [Base.tree.inst ps []] ++ leafChain.items.eval TItem.inst ps [] ++ [Base.check.inst ps []] ++
      [Base.publish.inst ps []] ++ [Base.digest.inst ps []] := rfl

theorem assign_holds (ops : Nat → UInt64 → UInt64) (hid : ∀ x, ops 0 x = x) (wv : Nat) (seg : Nat → Seg)
    (ps env : List Nat) (word const : Ex)
    (h : ∀ row ∈ (assign word const).eval TWRow.inst ps env, row.Holds ops wv seg 0) :
    seg 0 (word.eval ps env) = UInt64.ofNat (const.eval ps env) := by
  have := h _ (mem_one _ _ _ _) 0 (by simp [TWRow.inst]) (by simp [TWRow.inst])
  simp only [TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, Option.map, UInt64.xor_zero, UInt64.zero_and, UInt64.and_zero, UInt64.zero_xor,
    UInt64.xor_eq_zero_iff, Nat.zero_mul, Nat.zero_add] at this
  exact this.symm

/-- A one-lane row fixing one word of segment `s`, on lane `st`. -/
theorem fixed_holds (ops : Nat → UInt64 → UInt64) (hid : ∀ x, ops 0 x = x) (wv s : Nat) (seg : Nat → Seg)
    (ps env : List Nat) (st word const : Ex) (dst : Option Ex)
    (h : ({ start := st, count := 1, dst, c := { terms := .one { word }, const } } : TWRow).inst ps env |>.Holds
      ops wv seg s) :
    seg s (st.eval ps env * 2 ^ wv + word.eval ps env) = UInt64.ofNat (const.eval ps env) := by
  have := h (st.eval ps env) (by simp [TWRow.inst]) (by simp [TWRow.inst, eval_ofNat])
  simp only [TWRow.inst, one_term ops hid, lin_zero, WRow.crossVal, UInt64.zero_and,
    UInt64.zero_xor, UInt64.xor_eq_zero_iff] at this
  exact this.symm

/-- The values of the leaf chain's fields at `r.params`. -/
def leafAt : ChainAt leafChain r.params where
  seg := 2
  instances := r.instances
  first := r.first
  copies := 1
  len := r.stateOut.length
  domain := leafDomain
  lead := 0
  msgSeg := 0
  msgStride := r.wordVars
  msgWord u := (Base.stateOut (.lit u)).eval r.params []
  seg_eval _ := rfl
  instances_eval env := instances_eval' r env
  first_eval env := first_eval' r env
  copies_eval _ := rfl
  len_eval env := state_eval' r env
  domain_eval _ := rfl
  lead_eval _ := rfl
  msgSeg_eval _ := rfl
  msgStride_eval env := wordVars_eval r env
  msgWord_eval _ _ := rfl

/-- The start a leaf states: the state-out words of its work lane. -/
def stated (seg : Nat → Seg) : List UInt64 := r.stateOut.map fun w => seg 0 w

/-- The leaf digest of a start: one `Chain` of it from the zero digest
    under `leafDomain` (`work.rs` `leaf_digest`). -/
def leafDigest (perm : List UInt64 → List UInt64) (s : List UInt64) : List UInt64 :=
  digestChain perm leafDomain [0, 0, 0, 0] s

/-- **The Base statement.** For every Base registration `r` with a
    nonempty state and every table whose word rows, links, Keccak
    instances and statement words satisfy `Work.Base.template` at
    `r.params`: the statement publishes the stated start `stated r seg`
    (fixed to `r.start` where that list reaches, and with `tip` to the
    anchor tip's words from the child's pins), zero published words and
    padding, and the leaf digest `leafDigest perm` of the stated start,
    fixed to the checkpoint words where that list reaches. `hid` holds for
    the reading of shift codes; `hs` is checked by `work::base`; `hW`,
    `hL`, `hP`, `hX` are the checks of `StructuredWordCo`,
    `StructuredLinkCo`, the key's Keccak coprocessor and the statement
    binding. -/
theorem base_holds (ops : Nat → UInt64 → UInt64) (perm : List UInt64 → List UInt64)
    (seg : Nat → Seg) (x : Nat → UInt64)
    (hid : ∀ v, ops 0 v = v) (hs : 0 < r.stateOut.length)
    (hW : (Base.template.piece r.params).WordsHold ops seg)
    (hL : (Base.template.piece r.params).Linked seg)
    (hP : (Base.template.piece r.params).Permuted perm seg)
    (hX : (Base.template.piece r.params).Published seg x) :
    (∀ j < r.stateOut.length, x (r.pos + j) = (stated r seg).getD j 0) ∧
    (∀ j < r.start.length, j < r.stateOut.length →
      (stated r seg).getD j 0 = UInt64.ofNat (r.start.getD j 0)) ∧
    (r.tip = true → ∀ j < r.stateOut.length,
      (stated r seg).getD j 0 = seg 1 (pinAt r.pinWord (r.tipPin + j))) ∧
    (∀ j < r.pub.length, x (r.pos + r.stateOut.length + j) = 0) ∧
    (∀ j < r.pad, x (r.pos + r.stateOut.length + r.pub.length + j) = 0) ∧
    (∀ i < 4, x (r.pos + r.stateOut.length + r.pub.length + r.pad + i) =
      (leafDigest perm (stated r seg)).getD i 0) ∧
    (∀ i < r.checkpoint.length, i < 4 →
      x (r.pos + r.stateOut.length + r.pub.length + r.pad + i) = UInt64.ofNat (r.checkpoint.getD i 0)) := by
  have hreg := hW (regionT.inst r.params []) (word_mem (p := Base.template.piece r.params)
    (by rw [items_eq']; simp [Base.region, TItem.inst]))
  simp only [regionT, TWRegion.inst, WRegion.Holds, Ex.eval, eval_ofNat, wordVars_eval] at hreg
  have htree := hW (treeT.inst r.params []) (word_mem (p := Base.template.piece r.params)
    (by rw [items_eq']; simp [Base.tree, TItem.inst]))
  simp only [treeT, TWRegion.inst, WRegion.Holds, eval_ofNat] at htree
  have hchk := hW (checkT.inst r.params []) (word_mem (p := Base.template.piece r.params)
    (by rw [items_eq']; simp [Base.check, TItem.inst]))
  simp only [checkT, TWRegion.inst, WRegion.Holds, eval_ofNat] at hchk
  have hpub := hX (publishT.inst r.params []) (publish_mem (p := Base.template.piece r.params)
    (by rw [items_eq']; simp [Base.publish, TItem.inst]))
  simp only [publishT, TPublish.inst, eval_ofNat] at hpub
  have hdig := hX (digestT.inst r.params []) (publish_mem (p := Base.template.piece r.params)
    (by rw [items_eq']; simp [Base.digest, TItem.inst]))
  simp only [digestT, TPublish.inst, eval_ofNat] at hdig
  have outv : ∀ j < r.stateOut.length, (Base.stateOut (.var 0)).eval r.params [j] = r.stateOut.getD j 0 :=
    fun j hj => list_eval r [j] 0 (by decide) (.var 0) (by show j < _; simpa [lists] using hj)
  have pubv : ∀ j < r.pub.length, (Base.pub (.var 0)).eval r.params [j] = r.pub.getD j 0 :=
    fun j hj => list_eval r [j] 1 (by decide) (.var 0) (by show j < _; simpa [lists] using hj)
  have startv : ∀ j < r.start.length, (Base.start (.var 0)).eval r.params [j] = r.start.getD j 0 :=
    fun j hj => list_eval r [j] 2 (by decide) (.var 0) (by show j < _; simpa [lists] using hj)
  have chkv : ∀ j < r.checkpoint.length, (Base.checkpoint (.var 0)).eval r.params [j] = r.checkpoint.getD j 0 :=
    fun j hj => list_eval r [j] 3 (by decide) (.var 0) (by show j < _; simpa [lists] using hj)
  have statedv : ∀ j < r.stateOut.length, (stated r seg).getD j 0 = seg 0 (r.stateOut.getD j 0) := by
    intro j hj
    simp [stated, List.getD, List.getElem?_eq_getElem hj]
  -- The leaf chain.
  let V := leafAt r
  have hblocks : V.blocks = (r.stateOut.length + 15) / 16 := rfl
  have hb : 1 ≤ V.blocks := by rw [hblocks]; omega
  have hI : ∀ y ∈ leafChain.items.eval TItem.inst r.params [], y ∈ (Base.template.piece r.params).items := by
    intro y hy; rw [items_eq']; simp [hy]
  have hR : ∀ row ∈ leafChain.padRows.eval TWRow.inst r.params [], row.Holds ops 5 seg V.seg :=
    fun row h => htree row (by simp only [Many.eval, List.mem_append]; exact .inl h)
  have hchain := V.chain_holds seg ops perm _ [] hid hI hR hL hP (fun _ => rfl)
    (Nat.zero_le 16) hs 0 Nat.one_pos
  have henter : V.entering seg 0 = [0, 0, 0, 0] := by
    show (List.range 4).map (fun i => seg 2 (r.first * 32 + i)) = _
    have z : ∀ i < 4, seg 2 (r.first * 32 + i) = 0 := by
      intro i hi
      have := fixed_holds ops hid 5 2 seg r.params [i] Base.first (.var 0) 0 (some 0)
        (htree _ (by
          simp only [Many.eval, List.mem_append]
          exact .inr (mem_range_one _ _ _ _ _ i (by simpa using hi))))
      simpa [Ex.eval, ofNat_zero] using this
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, z 0 (by decide), z 1 (by decide), z 2 (by decide),
      z 3 (by decide)]
  have hmsg : V.message seg 0 = stated r seg := by
    refine eq_of_getD (n := r.stateOut.length) (V.message_length seg 0) (by simp [stated]) fun u hu => ?_
    rw [V.message_get seg 0 u hu, statedv u hu]
    show (if u < 0 then _ else seg 0 (0 * 2 ^ r.wordVars + (Base.stateOut (.lit u)).eval r.params [])) = _
    simp only [Nat.not_lt_zero, ite_false, Nat.zero_mul, Nat.zero_add]
    congr 1
    exact list_eval r [] 0 (by decide) (.lit u) (by show u < _; simpa [lists] using hu)
  have hfinal : V.entering seg 1 = leafDigest perm (stated r seg) := by
    rw [leafDigest, ← henter, ← hmsg]; exact hchain
  have hlast : r.first + (V.blocks - 1) * 1 + 0 = r.first + (r.stateOut.length + 15) / 16 - 1 := by
    rw [hblocks] at hb ⊢; omega
  have hout : ∀ i < 4, seg 2 ((r.instances + (r.first + (r.stateOut.length + 15) / 16 - 1)) * 32 + i) =
      (leafDigest perm (stated r seg)).getD i 0 := by
    intro i hi
    rw [← hfinal]
    show _ = (V.out seg (V.first + (V.blocks - 1) * V.copies + 0)).getD i 0
    rw [V.out_get seg _ i hi]
    show _ = seg 2 ((r.instances + (r.first + (V.blocks - 1) * 1 + 0)) * 32 + i)
    rw [hlast]
  have lastv : ∀ env, Base.last.eval r.params env = r.first + (r.stateOut.length + 15) / 16 - 1 :=
    fun env => by simp [Base.last, Chain.blocks, leafChain]
  have outx : ∀ i < 4, x (r.pos + r.stateOut.length + r.pub.length + r.pad + i) =
      seg 2 ((r.instances + (r.first + (r.stateOut.length + 15) / 16 - 1)) * 32 + i) := by
    intro i hi
    have := hdig (pairInst r.params [i] _) (mem_range_one _ _ _ _ _ i (by simpa using hi))
    simpa [pairInst, Chain.output, leafChain, Ex.eval, lastv] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => (outx i hi).trans (hout i hi), ?_⟩
  · intro j hj
    have hx := hpub (pairInst r.params [j] _) (by
      simp only [Many.eval, List.mem_append]
      exact .inl (.inl (mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _))))
    simp only [pairInst, eval_add, pos_eval, Ex.eval, List.getD_cons_zero, outv j hj] at hx
    rw [hx, statedv j hj]
  · intro j hj hj'
    have := assign_holds ops hid r.wordVars seg r.params [j] _ _ (fun y hy =>
      hreg y (by
        simp only [Many.eval, List.mem_append]
        exact .inl (.inl (mem_range _ _ _ _ _ j (by simpa using hj) hy))))
    rw [outv j hj', startv j hj] at this
    rw [statedv j hj', this]
  · intro ht j hj
    have hw : tip.eval r.params [] ≠ 0 := by simp [ht]
    have hl := hL (tipLinkT.inst r.params []) (link_mem (p := Base.template.piece r.params) (by
      rw [items_eq']; simp only [Many.eval, hw, ite_false, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inr (mem_one _ _ _ _))))))))
    have := hl 0 (by simp [TLink.inst, tipLinkT]) (pairInst r.params [j] _)
      (by simp only [tipLinkT, TLink.inst]
          exact mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _))
    simp only [tipLinkT, TLink.inst, pairInst, compact_eval, eval_add, Ex.eval, eval_ofNat,
      List.getD_cons_zero, Nat.zero_mul, Nat.zero_add, outv j hj, pinWord_eval, tipPin_eval] at this
    rw [statedv j hj, pinAt]
    exact this.symm
  · intro j hj
    have hx := hpub (pairInst r.params [j] _) (by
      simp only [Many.eval, List.mem_append]
      exact .inl (.inr (mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _))))
    simp only [pairInst, eval_add, pos_eval, state_eval', Ex.eval, List.getD_cons_zero, pubv j hj] at hx
    rw [hx]
    have := assign_holds ops hid r.wordVars seg r.params [j] _ _ (fun y hy =>
      hreg y (by
        simp only [Many.eval, List.mem_append]
        exact .inl (.inr (mem_range _ _ _ _ _ j (by simpa using hj) hy))))
    rw [pubv j hj] at this
    simpa [Ex.eval] using this
  · intro j hj
    have hx := hpub (pairInst r.params [j] _) (by
      simp only [Many.eval, List.mem_append]
      exact .inr (mem_range _ _ _ _ _ j (by simpa using hj) (mem_one _ _ _ _)))
    simp only [pairInst, eval_add, pos_eval, state_eval', pubWords_eval', words_eval, Ex.eval,
      List.getD_cons_zero] at hx
    rw [hx]
    have := assign_holds ops hid r.wordVars seg r.params [j] _ _ (fun y hy =>
      hreg y (by
        simp only [Many.eval, List.mem_append]
        exact .inr (mem_range _ _ _ _ _ j (by simpa [Ex.eval] using hj) hy)))
    simpa [Ex.eval] using this
  · intro i hi hi4
    rw [outx i hi4]
    have := fixed_holds ops hid 5 2 seg r.params [i] (Base.instances + Base.last) (.var 0)
      (Base.checkpoint (.var 0)) none (hchk _ (mem_range_one _ _ _ _ _ i (by simpa using hi)))
    rw [chkv i hi] at this
    simpa [Ex.eval, lastv, Nat.add_mul] using this

end BaseSound

end Dsig.Sheetpan.WorkSound

#assert_std_axioms Dsig.Sheetpan.WorkSound.apply_holds Dsig.Sheetpan.WorkSound.BaseSound.base_holds
  Dsig.Sheetpan.WorkSound.ChainAt.chain_holds

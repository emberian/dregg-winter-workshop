-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Passkey.StandardVcSound
import PanZk.Passkey.JsonText
import PanZk.Passkey.CborText

/-!
# What a filled form says, and what its statement keeps to itself

`StandardVcSound` gives a text that is a form with its cells filled. This module says what that text means, by readers of JSON and CBOR
that know nothing of the circuit (`JsonText`, `CborText`), and that the lengths of the values are in no statement.

* `filledText_parts`: the text is the contents of the cells one after the other (`Form.parts`).
* `json_meaning`: a filled JSON form is read as the form's own tree with the contents in its holes. The contents of a string's cell
  are bytes a string can have, and those of a number's cell are digits.
* `cbor_meaning`, `item_meaning`: the same for a security object and for a signed item, whose text is read with the length its head
  writes.
* `shown_holds`: whatever the values of a credential are, and of whatever lengths, as long as each fits its cell, there is an opening of the
  statement for them. The statement is one the verifier wrote before it saw anything of the credential, with the two outputs.
* `lengths_hidden`: so two credentials that both show what is asked have statements with the same words, the pseudonym and the port
  apart.
-/

namespace PanZk.Passkey.StandardVc

open PanZk.Passkey.VcGadgets
open PanZk.Passkey.Sha256Words
open PanZk.Authmesh.UniformBlindVc

set_option autoImplicit false

/-! ## Cells and their contents -/

/-- What each cell of a padded text holds, its filler apart. -/
def Form.parts (f : Nat → UInt8) (g : Nat → Nat) : Form → Nat → Nat → List (List UInt8)
  | [], _, _ => []
  | c :: r, o, v =>
    if c.most.isSome then take (fun p => f (o + (g v + p))) (c.width - g v) :: Form.parts f g r (o + c.width) (v + 1)
    else take (fun p => f (o + p)) c.width :: Form.parts f g r (o + c.width) v

/-- Where cell `i` starts. -/
def Form.off (F : Form) (i : Nat) : Nat := ((F.take i).map Cell.width).sum

theorem length_cell (c : Cell) : c.pads.length = c.width := by cases c <;> simp [Cell.pads, Cell.width]

theorem most_le (c : Cell) (m : Nat) (h : c.most = some m) : m ≤ c.width := by
  cases c with
  | lit c => simp [Cell.most] at h
  | raw n => simp [Cell.most] at h
  | cborText n => simp [Cell.most] at h; simp [Cell.width]; omega
  | text n a => cases a <;> simp [Cell.most] at h; simp [Cell.width]; omega
  | digits n a => cases a <;> simp [Cell.most] at h; simp [Cell.width]; omega

theorem gapsFrom_cons (c : Cell) (r : Form) (o : Nat) : Form.gapsFrom (c :: r) o =
    match c.most with | some m => ⟨o, m⟩ :: Form.gapsFrom r (o + c.width) | none => Form.gapsFrom r (o + c.width) := rfl

theorem gapsFrom_start : ∀ (F : Form) (o : Nat), ∀ x ∈ F.gapsFrom o, o ≤ x.start
  | [], _, _, h => by simp [Form.gapsFrom] at h
  | c :: r, o, x, h => by
    rw [gapsFrom_cons] at h
    cases hm : c.most with
    | none => rw [hm] at h; have := gapsFrom_start r _ x h; omega
    | some m =>
      rw [hm] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_refl _
      · have := gapsFrom_start r _ x h; omega

/-- The fillers of a list of cells, `v` being the number of the first. -/
def shifts (g : Nat → Nat) : List Gap → Nat → List (Nat × Nat)
  | [], _ => []
  | x :: r, v => (x.start, g v) :: shifts g r (v + 1)

theorem squeeze_below (f : Nat → UInt8) : ∀ (l : List (Nat × Nat)) (p : Nat), (∀ x ∈ l, p < x.1) → squeeze l f p = f p
  | [], _, _ => rfl
  | (s, g) :: r, p, h => by
    have := h (s, g) List.mem_cons_self
    simp only at this
    rw [squeeze, dropAt, ite_eq_right (by omega)]
    exact squeeze_below f r p fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem shifts_start (g : Nat → Nat) : ∀ (l : List Gap) (v o : Nat), (∀ x ∈ l, o ≤ x.start) → ∀ x ∈ shifts g l v, o ≤ x.1
  | [], _, _, _, _, h => by simp [shifts] at h
  | y :: r, v, o, hl, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hl y List.mem_cons_self
    · exact shifts_start g r (v + 1) o (fun z hz => hl z (List.mem_cons_of_mem _ hz)) x h

theorem take_nil (f : Nat → UInt8) : take f 0 = [] := rfl

theorem parts_flat (f : Nat → UInt8) (g : Nat → Nat) : ∀ (F : Form) (o v : Nat),
    (∀ u x, (F.gapsFrom o)[u]? = some x → g (v + u) ≤ x.most) →
    take (fun p => squeeze (shifts g (F.gapsFrom o) v) f (o + p)) (F.parts f g o v).flatten.length = (F.parts f g o v).flatten
  | [], _, _, _ => rfl
  | c :: r, o, v, hg => by
    rw [gapsFrom_cons] at hg ⊢
    cases hm : c.most with
    | none =>
      rw [hm] at hg
      have ih := parts_flat f g r (o + c.width) v hg
      simp only [Form.parts, hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.length_append, length_take]
      rw [take_add]
      congr 1
      · refine take_congr fun p hp => squeeze_below f _ _ fun x hx => ?_
        have := shifts_start g _ v _ (gapsFrom_start r (o + c.width)) x hx; omega
      · rw [← ih, length_take]
        exact take_congr fun p _ => by rw [← Nat.add_assoc]
    | some m =>
      rw [hm] at hg
      have h0 : g v ≤ m := hg 0 _ rfl
      have hw := most_le c m hm
      have ih := parts_flat f g r (o + c.width) (v + 1) fun u x hx => by
        have := hg (u + 1) x hx
        rwa [show v + (u + 1) = v + 1 + u by omega] at this
      simp only [Form.parts, hm, Option.isSome_some, ↓reduceIte, List.flatten_cons, List.length_append, length_take, shifts, squeeze]
      rw [take_add]
      congr 1
      · refine take_congr fun p hp => ?_
        rw [dropAt, ite_eq_left (by omega), show o + p + g v = o + (g v + p) by omega]
        refine squeeze_below f _ _ fun x hx => ?_
        have := shifts_start g _ (v + 1) _ (gapsFrom_start r (o + c.width)) x hx; omega
      · rw [← ih, length_take]
        refine take_congr fun p _ => ?_
        rw [dropAt, ite_eq_left (by omega)]
        congr 1; omega

theorem parts_length (f : Nat → UInt8) (g : Nat → Nat) : ∀ (F : Form) (o v : Nat),
    (∀ u x, (F.gapsFrom o)[u]? = some x → g (v + u) ≤ x.most) →
    (F.parts f g o v).flatten.length + ((shifts g (F.gapsFrom o) v).map (·.2)).sum = F.len
  | [], _, _, _ => rfl
  | c :: r, o, v, hg => by
    have hl : Form.len (c :: r) = c.width + Form.len r := by
      simp [Form.len, Form.pads, length_cell]
    rw [gapsFrom_cons] at hg ⊢
    cases hm : c.most with
    | none =>
      rw [hm] at hg
      have ih := parts_length f g r (o + c.width) v hg
      simp only [Form.parts, hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.length_append, length_take]
      omega
    | some m =>
      rw [hm] at hg
      have h0 : g v ≤ m := hg 0 _ rfl
      have hw := most_le c m hm
      have ih := parts_length f g r (o + c.width) (v + 1) fun u x hx => by
        have := hg (u + 1) x hx
        rwa [show v + (u + 1) = v + 1 + u by omega] at this
      simp only [Form.parts, hm, Option.isSome_some, ↓reduceIte, List.flatten_cons, List.length_append, length_take, shifts, List.map_cons,
        List.sum_cons]
      omega

theorem shifts_eq (g : Nat → Nat) : ∀ (l : List Gap) (d : Gap) (v : Nat),
    shifts g l v = (List.range l.length).map fun i => ((l.getD i d).start, g (v + i))
  | [], _, _ => rfl
  | x :: r, d, v => by
    rw [shifts, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, shifts_eq g r d (v + 1)]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.getD_cons_succ]
    rw [show v + 1 + i = v + (i + 1) by omega]

/-- The circuit's fillers are the form's, and then empty ones. -/
theorem fillers_eq (F : Form) (g : Nat → Nat) (V : Nat) (h : (F.gapsFrom 0).length ≤ V) :
    F.fillers g V = shifts g (F.gapsFrom 0) 0 ++
      (List.range (V - (F.gapsFrom 0).length)).map fun i => (F.len, g ((F.gapsFrom 0).length + i)) := by
  rw [Form.fillers, show V = (F.gapsFrom 0).length + (V - (F.gapsFrom 0).length) by omega, List.range_add, List.map_append,
    shifts_eq g _ ⟨F.len, 0⟩, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    rw [Nat.zero_add]; rfl
  · rw [show (F.gapsFrom 0).length + (V - (F.gapsFrom 0).length) - (F.gapsFrom 0).length = V - (F.gapsFrom 0).length by omega]
    refine List.map_congr_left fun i _ => ?_
    simp [Form.gap]

theorem squeeze_none (f : Nat → UInt8) : ∀ l : List (Nat × Nat), (∀ x ∈ l, x.2 = 0) → squeeze l f = f
  | [], _ => rfl
  | (s, g) :: r, h => by
    have : g = 0 := h (s, g) List.mem_cons_self
    subst this
    rw [squeeze, squeeze_none f r fun x hx => h x (List.mem_cons_of_mem _ hx)]
    funext p; simp [dropAt]

theorem sum_fillers (F : Form) (g : Nat → Nat) : ∀ V, ((F.fillers g V).map (·.2)).sum = sum g V
  | 0 => rfl
  | V + 1 => by rw [fillers_succ, List.map_append, List.sum_append, sum_fillers F g V]; simp [sum]

section
variable {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}

theorem gap_most (hok : FormOk b64 h F start a shift) (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) (u : Nat) (x : Gap)
    (hx : (F.gapsFrom 0)[u]? = some x) : g (0 + u) ≤ x.most := by
  have hlt : u < (F.gapsFrom 0).length := (List.getElem?_eq_some_iff.1 hx).1
  have := hg u (by have := hok.count; omega)
  rw [Nat.zero_add]
  rwa [Form.gap, List.getD_eq_getElem?_getD, hx, Option.getD_some] at this

theorem spare_gap (hok : FormOk b64 h F start a shift) (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) :
    ∀ x ∈ (List.range (h.V - (F.gapsFrom 0).length)).map fun i => (F.len, g ((F.gapsFrom 0).length + i)), x.2 = 0 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hi
  have := hg ((F.gapsFrom 0).length + i) (by omega)
  simp [Form.gap] at this
  exact this

theorem parts_len (hok : FormOk b64 h F start a shift) (hg : ∀ v, v < h.V → g v ≤ (F.gap v).most) :
    (F.parts f g 0 0).flatten.length + sum g h.V = F.len := by
  have h2 := parts_length f g F 0 0 (gap_most hok hg)
  have h3 : sum g h.V = ((shifts g (F.gapsFrom 0) 0).map (·.2)).sum := by
    rw [← sum_fillers F, fillers_eq F g h.V hok.count, List.map_append, List.sum_append]
    have : ((List.map (fun i => (F.len, g ((F.gapsFrom 0).length + i))) (List.range (h.V - (F.gapsFrom 0).length))).map (·.2)).sum = 0 := by
      have hz := spare_gap hok hg
      generalize (List.map (fun i => (F.len, g ((F.gapsFrom 0).length + i))) (List.range (h.V - (F.gapsFrom 0).length))) = l at hz
      induction l with
      | nil => rfl
      | cons y l ih =>
        rw [List.map_cons, List.sum_cons, hz y List.mem_cons_self, ih fun x hx => hz x (List.mem_cons_of_mem _ hx)]
    omega
  omega

/-- **The text without its fillers is the contents of its cells.** -/
theorem filledText_parts (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) :
    filledText h F f g L = (F.parts f g 0 0).flatten := by
  have h1 := parts_flat f g F 0 0 (gap_most hok hF.most)
  have h2 := parts_len hok hF.most (f := f)
  have hlen := hF.len
  have hL : L = (F.parts f g 0 0).flatten.length := by omega
  rw [filledText, fillers_eq F g h.V hok.count, squeeze_append, squeeze_none f _ (spare_gap hok hF.most), hL]
  simpa using h1

end

/-- Where the contents of cell `i` are. -/
theorem parts_at (f : Nat → UInt8) (g : Nat → Nat) : ∀ (F : Form) (o v i : Nat) (c : Cell), F[i]? = some c →
    ∃ k, (F.parts f g o v)[i]? = some (take (fun p => f (o + F.off i + (k + p))) (c.width - k)) ∧
      ((c.most = none ∧ k = 0) ∨ ∃ u m, c.most = some m ∧ k = g (v + u) ∧ (F.gapsFrom o)[u]? = some ⟨o + F.off i, m⟩)
  | [], _, _, _, _, h => by simp at h
  | c :: r, o, v, 0, d, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have h0 : Form.off (c :: r) 0 = 0 := rfl
    rw [gapsFrom_cons, h0]
    cases hm : c.most with
    | none => exact ⟨0, by simp [Form.parts, hm], .inl ⟨rfl, rfl⟩⟩
    | some m => exact ⟨g v, by simp [Form.parts, hm], .inr ⟨0, m, rfl, rfl, rfl⟩⟩
  | c :: r, o, v, i + 1, d, h => by
    simp only [List.getElem?_cons_succ] at h
    have ho : o + Form.off (c :: r) (i + 1) = o + c.width + Form.off r i := by simp [Form.off]; omega
    rw [gapsFrom_cons, ho]
    cases hm : c.most with
    | none =>
      obtain ⟨k, h1, h2⟩ := parts_at f g r (o + c.width) v i d h
      exact ⟨k, by simpa [Form.parts, hm] using h1, h2⟩
    | some m =>
      obtain ⟨k, h1, h2⟩ := parts_at f g r (o + c.width) (v + 1) i d h
      refine ⟨k, by simpa [Form.parts, hm] using h1, ?_⟩
      rcases h2 with h2 | ⟨u, m', h3, h4, h5⟩
      · exact .inl h2
      · exact .inr ⟨u + 1, m', h3, by rw [h4]; congr 1; omega, h5⟩

theorem pads_at : ∀ (F : Form) (i j : Nat) (c : Cell), F[i]? = some c → j < c.width → F.pads[F.off i + j]? = c.pads[j]?
  | [], _, _, _, h, _ => by simp at h
  | c :: r, 0, j, d, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [Form.off, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, Form.pads, List.flatMap_cons]
    exact List.getElem?_append_left (by rw [length_cell]; exact hj)
  | c :: r, i + 1, j, d, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    have ho : Form.off (c :: r) (i + 1) = c.width + Form.off r i := by simp [Form.off]
    rw [ho, Form.pads, List.flatMap_cons, List.getElem?_append_right (by rw [length_cell]; omega), length_cell,
      show c.width + Form.off r i + j - c.width = Form.off r i + j by omega]
    exact pads_at r i j d h hj

theorem off_le (F : Form) (i : Nat) (c : Cell) (h : F[i]? = some c) : F.off i + c.width ≤ F.len := by
  induction F generalizing i with
  | nil => simp at h
  | cons d r ih =>
    have hl : Form.len (d :: r) = d.width + Form.len r := by simp [Form.len, Form.pads, length_cell]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rw [hl]; simp [Form.off]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih i h
      rw [hl]; simp only [Form.off, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢; omega

theorem parts_count (f : Nat → UInt8) (g : Nat → Nat) : ∀ (F : Form) (o v : Nat), (F.parts f g o v).length = F.length
  | [], _, _ => rfl
  | c :: r, o, v => by
    cases hm : c.most <;> simp [Form.parts, hm, parts_count f g r]

/-- The contents of a cell of a padded text: `k` bytes of filler, then the value to the cell's end. -/
theorem part_filled {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}
    (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (i : Nat) (c : Cell) (hc : F[i]? = some c) :
    ∃ k, (F.parts f g 0 0)[i]? = some (take (fun p => f (F.off i + (k + p))) (c.width - k)) ∧
      (∀ p, p < k → f (F.off i + p) = 48) ∧ k ≤ c.most.getD 0 ∧
      (c.most = none ∨ ∃ u, u < h.V ∧ k = g u ∧ F.gap u = ⟨F.off i, c.most.getD 0⟩) := by
  obtain ⟨k, h1, h2⟩ := parts_at f g F 0 0 i c hc
  simp only [Nat.zero_add] at h1 h2
  refine ⟨k, h1, ?_⟩
  rcases h2 with ⟨hm, rfl⟩ | ⟨u, m, hm, hk, hu⟩
  · exact ⟨fun p hp => by omega, Nat.zero_le _, .inl hm⟩
  · have hlt : u < (F.gapsFrom 0).length := (List.getElem?_eq_some_iff.1 hu).1
    have hV : u < h.V := by have := hok.count; omega
    have hgap : F.gap u = ⟨F.off i, m⟩ := by rw [Form.gap, List.getD_eq_getElem?_getD, hu]; rfl
    have hmo := hF.most u hV
    have hfi := hF.fill u hV
    rw [hgap] at hmo hfi
    refine ⟨fun p hp => hfi _ (by simp) (by simp only; omega), by rw [hm, hk]; exact hmo, .inr ⟨u, hV, hk, by rw [hm]; exact hgap⟩⟩

/-! ## JSON -/

open JsonText (Sym Kind Body Digits Good read bytes text)

/-- A form as a JSON template: cell `i` is hole `i`. -/
def Form.json : Form → Nat → List Sym
  | [], _ => []
  | .lit c :: r, i => .byte c :: Form.json r (i + 1)
  | .digits _ _ :: r, i => .hole .digits i :: Form.json r (i + 1)
  | _ :: r, i => .hole .text i :: Form.json r (i + 1)

/-- What the verifier checks of a JSON form: no two strings' cells touch, and the digits of each number's cell are among those the
circuit reads as a number. -/
structure JsonOk (F : Form) (nums : List Num) : Prop where
  text : ∀ (i n : Nat) (any : Bool), F[i]? = some (Cell.text n any) →
    (F.off i = 0 ∨ F.strs (F.off i - 1) = false) ∧ F.strs (F.off i + n) = false
  digits : ∀ (i n : Nat) (any : Bool), F[i]? = some (Cell.digits n any) → 0 < n ∧ ∃ m ∈ nums, m.off ≤ F.off i ∧ F.off i + n ≤ m.off + 20 ∧
    ∀ j, j < n → m.act (F.off i + j - m.off) = true
  raw : ∀ i n : Nat, F[i]? ≠ some (Cell.raw n) ∧ F[i]? ≠ some (Cell.cborText n)

theorem take_succ (f : Nat → UInt8) (n : Nat) : take f (n + 1) = f 0 :: take (fun p => f (1 + p)) n := by
  rw [Nat.add_comm n 1, take_add]; rfl

theorem body_run {f' : Nat → UInt8} {H : Nat → Bool} {N : Nat} {st : Nat → Bool} (hs : Strings f' H N st) :
    ∀ (n p : Nat), p + n ≤ N → JsonText.body (st p) (take (fun j => f' (p + j)) n) = some (st (p + n))
  | 0, _, _ => rfl
  | n + 1, p, h => by
    have ih := body_run hs n (p + 1) (by omega)
    have hl := hs.low p (by omega); have hq := hs.quote p (by omega); have hn := hs.next p (by omega)
    rw [take_succ, Nat.add_zero]
    have e : take (fun j => f' (p + (1 + j))) n = take (fun j => f' (p + 1 + j)) n := take_congr fun j _ => by rw [Nat.add_assoc]
    rw [e, show p + (n + 1) = p + 1 + n by omega, ← ih]
    cases hst : st p with
    | true =>
      rw [hst] at hn
      simp only [JsonText.body, show ¬ (f' p).toNat < 32 by omega, ↓reduceIte, hn]; simp
    | false =>
      rw [hst] at hn
      have h34 : (f' p).toNat ≠ 34 := fun e => by have := hq e; rw [hst] at this; cases this
      simp only [JsonText.body, h34, show ¬ (f' p).toNat < 32 by omega, or_self, ↓reduceIte, hn]; simp

theorem strs_text {F : Form} {i n : Nat} {any : Bool} (h : F[i]? = some (.text n any)) (j : Nat) (hj : j < n) :
    F.strs (F.off i + j) = true := by
  rw [Form.strs, pads_at F i j _ h hj]; simp [Cell.pads, hj]

theorem lit_part {F : Form} {f : Nat → UInt8} {g : Nat → Nat} {i : Nat} {c : UInt8} {l : List UInt8}
    (hlit : ∀ (p : Nat) (c : UInt8), F.pads[p]? = some (.lit c) → f p = c) (h : F[i]? = some (.lit c))
    (hp : (F.parts f g 0 0)[i]? = some l) : l = [c] := by
  obtain ⟨k, h1, h2⟩ := parts_at f g F 0 0 i _ h
  have hk : k = 0 := by
    rcases h2 with ⟨_, h⟩ | ⟨_, _, h, _⟩
    · exact h
    · simp [Cell.most] at h
  subst hk
  rw [hp] at h1
  simp only [Option.some.injEq] at h1
  rw [h1]
  have := pads_at F i 0 _ h (by simp [Cell.width])
  simp only [Cell.pads, Nat.add_zero, List.getElem?_cons_zero] at this
  simp [take, Cell.width, List.range_succ, hlit _ _ this]

theorem text_json (σ : JsonText.Fill) : ∀ (F : Form) (n : Nat) (P : List (List UInt8)), P.length = F.length →
    (∀ i, i < F.length → σ (n + i) = P.getD i []) → (∀ (i : Nat) (c : UInt8), F[i]? = some (Cell.lit c) → P[i]? = some [c]) →
    text σ (F.json n) = P.flatten
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, h, _, _ => by simp at h
  | _ :: _, _, [], h, _, _ => by simp at h
  | c :: r, n, l :: P, hl, hσ, hlit => by
    have ih := text_json σ r (n + 1) P (by simpa using hl)
      (fun i hi => by have := hσ (i + 1) (by simp; omega); rw [show n + 1 + i = n + (i + 1) by omega, this]; simp)
      fun i d h => by simpa using hlit (i + 1) d (by simpa using h)
    have h0 : σ n = l := by simpa using hσ 0 (by simp)
    have hcons : ∀ x : Sym, text σ (x :: Form.json r (n + 1)) =
        (match x with | .byte c => [c] | .hole _ i => σ i) ++ P.flatten := fun x => by
      rw [← ih]; cases x <;> simp only [text, List.flatMap_cons]
    cases c with
    | lit c =>
      have := hlit 0 c rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at this
      simp only [Form.json, hcons, this, List.flatten_cons]
    | _ => simp only [Form.json, hcons, h0, List.flatten_cons]

theorem json_hole : ∀ (F : Form) (n : Nat) (k : Kind) (j : Nat), Sym.hole k j ∈ F.json n → ∃ (i : Nat) (c : Cell), j = n + i ∧ F[i]? = some c ∧
    (k = .digits ∧ (∃ m any, c = .digits m any) ∨ k = .text ∧ ((∃ m any, c = .text m any) ∨ (∃ m, c = .raw m) ∨ ∃ m, c = .cborText m))
  | [], _, _, _, h => by simp [Form.json] at h
  | c :: r, n, k, j, h => by
    have go : Sym.hole k j ∈ Form.json r (n + 1) → ∃ (i : Nat) (d : Cell), j = n + i ∧ (c :: r)[i]? = some d ∧
        (k = .digits ∧ (∃ m any, d = .digits m any) ∨ k = .text ∧ ((∃ m any, d = .text m any) ∨ (∃ m, d = .raw m) ∨ ∃ m, d = .cborText m)) := by
      intro h
      obtain ⟨i, d, h1, h2, h3⟩ := json_hole r (n + 1) k j h
      exact ⟨i + 1, d, by omega, by simpa using h2, h3⟩
    cases c <;> simp only [Form.json, List.mem_cons, reduceCtorEq, false_or, Sym.hole.injEq] at h
    case lit => exact go h
    case text m any =>
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨0, _, rfl, rfl, .inr ⟨rfl, .inl ⟨m, any, rfl⟩⟩⟩
      · exact go h
    case digits m any =>
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨0, _, rfl, rfl, .inl ⟨rfl, m, any, rfl⟩⟩
      · exact go h
    case raw m =>
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨0, _, rfl, rfl, .inr ⟨rfl, .inr (.inl ⟨m, rfl⟩)⟩⟩
      · exact go h
    case cborText m =>
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨0, _, rfl, rfl, .inr ⟨rfl, .inr (.inr ⟨m, rfl⟩)⟩⟩
      · exact go h

/-- The state of a string before a cell and through its filler is closed. -/
theorem closed_before {F : Form} {f : Nat → UInt8} {N : Nat} {st : Nat → Bool}
    (hs : Strings (fun p => if F.strs p then f p else 48) F.strs N st) (o k : Nat) (hN : o + k ≤ N)
    (h0 : o = 0 ∨ F.strs (o - 1) = false) (hf : ∀ p, p < k → f (o + p) = 48) : ∀ j, j ≤ k → st (o + j) = false
  | 0, _ => by
    by_cases ho : o = 0
    · subst ho; exact hs.start
    · have hp : F.strs (o - 1) = false := h0.resolve_left ho
      have := hs.next (o - 1) (by omega)
      rw [show o - 1 + 1 = o + 0 by omega] at this
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at this
      rw [this]; rfl
  | j + 1, hj => by
    have := hs.next (o + j) (by omega)
    simp only [hf j (by omega), ite_self] at this
    rw [← Nat.add_assoc, this]; rfl

/-- **A filled JSON form says what the form says, with its holes filled.** The hole of cell `i` holds the contents of cell `i`: bytes
that a string can have, or digits. The tree is that of the form alone. -/
theorem json_meaning {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}
    (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (nums : List Num) (hj : JsonOk F nums)
    (hn : ∀ m ∈ nums, ∀ p, p < 20 → m.act p = true → 48 ≤ (f (m.off + p)).toNat ∧ (f (m.off + p)).toNat ≤ 57) :
    ∃ σ : JsonText.Fill, (∀ i, i < F.length → σ i = (F.parts f g 0 0).getD i []) ∧ Good σ (F.json 0) ∧
      filledText h F f g L = text σ (F.json 0) ∧
      ∀ T, read (F.json 0) = some T → read (bytes (filledText h F f g L)) = some (T.fill σ) := by
  let σ : JsonText.Fill := fun i => (F.parts f g 0 0).getD i []
  have hgood : Good σ (F.json 0) := by
    intro k j hm
    obtain ⟨i, c, hi, hc, hk⟩ := json_hole F 0 k j hm
    rw [Nat.zero_add] at hi
    subst hi
    obtain ⟨q, h1, hfill, hq, -⟩ := part_filled hok hF j c hc
    have hσ : σ j = take (fun p => f (F.off j + (q + p))) (c.width - q) := by
      show (F.parts f g 0 0).getD j [] = _
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have hoff := off_le F j c hc
    have hcap := hok.cap
    rcases hk with ⟨rfl, n, any, rfl⟩ | ⟨rfl, ⟨n, any, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩⟩
    · obtain ⟨hn0, m, hm, ho1, ho2, hact⟩ := hj.digits j n any hc
      have hqn : q < n := by cases any <;> simp [Cell.most] at hq <;> omega
      simp only
      rw [hσ]
      refine ⟨fun e => ?_, fun c hc => ?_⟩
      · have := congrArg List.length e
        rw [length_take] at this; simp [Cell.width] at this; omega
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
        have hp := List.mem_range.1 hp
        simp only [Cell.width] at hp
        have := hn m hm (F.off j + (q + p) - m.off) (by omega) (hact (q + p) (by omega))
        rwa [show m.off + (F.off j + (q + p) - m.off) = F.off j + (q + p) by omega] at this
    · obtain ⟨hb, he⟩ := hj.text j n any hc
      obtain ⟨st, hs⟩ := hF.strs
      have hqn : q ≤ n := by cases any <;> simp [Cell.most] at hq <;> omega
      simp only [Cell.width] at hoff hσ
      have hst := closed_before hs (F.off j) q (by omega) hb hfill q (Nat.le_refl _)
      have hrun := body_run hs (n - q) (F.off j + q) (by omega)
      rw [hst, show F.off j + q + (n - q) = F.off j + n by omega] at hrun
      have hend : st (F.off j + n) = false := by
        by_cases hz : n = 0
        · have : q = 0 := by omega
          rw [this] at hst; rw [hz]; exact hst
        · cases hx : st (F.off j + n) with
          | false => rfl
          | true =>
            have := hs.stop (F.off j + n - 1) (by omega) (by rw [show F.off j + n - 1 + 1 = F.off j + n by omega]; exact hx)
            rw [show F.off j + n - 1 + 1 = F.off j + n by omega, he] at this; cases this
      simp only
      rw [Body, hσ, ← hend, ← hrun]
      congr 1
      refine take_congr fun p hp => ?_
      rw [show F.off j + q + p = F.off j + (q + p) by omega, strs_text hc (q + p) (by omega)]; rfl
    · exact absurd hc (hj.raw j n).1
    · exact absurd hc (hj.raw j n).2
  have htext : filledText h F f g L = text σ (F.json 0) := by
    rw [filledText_parts hok hF]
    refine (text_json σ F 0 _ (parts_count f g F 0 0) (fun i _ => by rw [Nat.zero_add]) fun i c hc => ?_).symm
    have hlt : i < (F.parts f g 0 0).length := by rw [parts_count]; exact (List.getElem?_eq_some_iff.1 hc).1
    rw [List.getElem?_eq_getElem hlt, lit_part hF.lit hc (List.getElem?_eq_getElem hlt)]
  exact ⟨σ, fun _ _ => rfl, hgood, htext, fun T hT => by rw [htext]; exact JsonText.read_fill σ _ T hgood hT⟩

/-! ## CBOR -/

/-- A form as a CBOR template: cell `i` is the hidden bytes or the hidden text `i`. -/
def Form.cbor : Form → Nat → List CborText.Sym
  | [], _ => []
  | .lit c :: r, i => .byte c :: Form.cbor r (i + 1)
  | .cborText _ :: r, i => .text i :: Form.cbor r (i + 1)
  | c :: r, i => (List.range c.width).map (.any i) ++ Form.cbor r (i + 1)

theorem wire_cbor (σ : CborText.Fill) : ∀ (F : Form) (n : Nat) (P : List (List UInt8)), P.length = F.length →
    (∀ (i : Nat) (c : Cell) (l : List UInt8), F[i]? = some c → P[i]? = some l → match c with
      | .lit c => l = [c]
      | .cborText _ => l = CborText.textHead (σ (n + i)).length ++ σ (n + i)
      | c => σ (n + i) = l ∧ l.length = c.width) →
    CborText.wire σ (F.cbor n) = P.flatten
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | c :: r, n, l :: P, hl, hP => by
    have ih := wire_cbor σ r (n + 1) P (by simpa using hl) fun i d m h1 h2 => by
      have := hP (i + 1) d m (by simpa using h1) (by simpa using h2)
      rwa [show n + (i + 1) = n + 1 + i by omega] at this
    have h0 := hP 0 c l rfl rfl
    rw [Nat.add_zero] at h0
    have many : ∀ m, σ n = l → l.length = m →
        CborText.wire σ ((List.range m).map (.any n) ++ Form.cbor r (n + 1)) = l ++ P.flatten := by
      intro m h1 h2
      rw [CborText.wire, List.flatMap_append]
      have e : List.flatMap (CborText.Sym.wire σ) ((List.range m).map (.any n)) = l := by
        rw [List.flatMap_map]
        simp only [CborText.Sym.wire, h1]
        rw [← List.map_eq_flatMap]
        subst h2
        apply list_ext_getD
        · simp
        · intro p hp; simp at hp; simp [List.getD_eq_getElem?_getD, hp]
      rw [e]; congr 1
    cases c with
    | lit c =>
      simp only at h0
      rw [h0, List.flatten_cons, ← ih]; rfl
    | cborText m =>
      simp only at h0
      rw [List.flatten_cons, ← ih, h0]; rfl
    | text m any => exact many _ h0.1 h0.2
    | digits m any => exact many _ h0.1 h0.2
    | raw m => exact many _ h0.1 h0.2

theorem fixed_part {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}
    (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (i : Nat) (c : Cell) (hc : F[i]? = some c) (hm : c.most = none) :
    (F.parts f g 0 0)[i]? = some (take (fun p => f (F.off i + p)) c.width) := by
  obtain ⟨k, h1, -, hk, -⟩ := part_filled hok hF i c hc
  rw [hm] at hk
  have : k = 0 := by simpa using hk
  subst this
  simpa using h1

/-- **A filled security object says what its form says**, with its digests, key and dates in it. -/
theorem cbor_meaning {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}
    (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (hfix : ∀ (i : Nat) (c : Cell), F[i]? = some c → c.most = none) :
    ∃ σ : CborText.Fill, (∀ i, i < F.length → σ i = (F.parts f g 0 0).getD i []) ∧
      ∀ T, CborText.read (F.cbor 0) = some T → CborText.read (CborText.bytes (filledText h F f g L)) = some (T.fill σ) := by
  let σ : CborText.Fill := fun i => (F.parts f g 0 0).getD i []
  have hw : CborText.wire σ (F.cbor 0) = (F.parts f g 0 0).flatten := by
    refine wire_cbor σ F 0 _ (parts_count f g F 0 0) fun i c l h1 h2 => ?_
    have hσ : σ (0 + i) = l := by
      show (F.parts f g 0 0).getD (0 + i) [] = l
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, h2]; rfl
    have hl := fixed_part hok hF i c h1 (hfix i c h1)
    rw [h2, Option.some.injEq] at hl
    cases c with
    | lit c => exact lit_part hF.lit h1 h2
    | cborText m => have := hfix i _ h1; simp [Cell.most] at this
    | _ => exact ⟨hσ, by rw [hl, length_take]⟩
  have hg : CborText.Good σ (F.cbor 0) := by
    intro j hj
    have none : ∀ (F : Form) (n : Nat), (∀ (i : Nat) (c : Cell), F[i]? = some c → c.most = none) → CborText.Sym.text j ∉ F.cbor n := by
      intro F
      induction F with
      | nil => intro n _ h; simp [Form.cbor] at h
      | cons c r ih =>
        intro n hf h
        have ih := ih (n + 1) fun i c h => hf (i + 1) c (by simpa using h)
        have hc := hf 0 c rfl
        cases c <;> simp [Form.cbor, Cell.most] at h hc <;> exact ih h
    exact absurd hj (none F 0 hfix)
  exact ⟨σ, fun _ _ => rfl, fun T hT => by rw [filledText_parts hok hF, ← hw]; exact CborText.read_fill σ _ T hg hT⟩

/-- What the verifier checks of the form of a signed item: `D8 18 58`, the length, and an item in which at most one text is of a hidden
length. -/
structure ItemForm (F B : Form) : Prop where
  shape : F = .lit 0xD8 :: .lit 0x18 :: .lit 0x58 :: .raw 1 :: B
  only : ∀ (i : Nat) (c : Cell), F[i]? = some c → c.most = none ∨ ∃ n, c = .cborText n ∧ F.cborCell = some (F.off i, n)

/-- **A filled signed item says what its form says.** Hole `i` holds the contents of cell `i`, a text without its head. -/
theorem item_meaning {b64 : Bool} {h : Shape} {F B : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}
    (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (hco : CborOk h F) (hi : ItemForm F B)
    (hl : CborLens F (squeeze (F.fillers g h.V) f) g L) :
    ∃ σ : CborText.Fill,
      (∀ (i : Nat) (c : Cell), F[i]? = some c → match c with
        | .cborText _ => (F.parts f g 0 0).getD i [] = CborText.textHead (σ i).length ++ σ i
        | _ => σ i = (F.parts f g 0 0).getD i []) ∧
      ∀ T, CborText.read (B.cbor 4) = some T → CborText.readItem (filledText h F f g L) = some (T.fill σ) := by
  let P := F.parts f g 0 0
  let σ : CborText.Fill := fun i => match F[i]? with
    | some (.cborText _) => (P.getD i []).drop (if (P.getD i []).length ≤ 24 then 1 else 2)
    | _ => P.getD i []
  have hhead : ∀ i n : Nat, F[i]? = some (Cell.cborText n) →
      P.getD i [] = CborText.textHead (σ i).length ++ σ i ∧ (σ i).length < 256 := by
    intro i n hc
    rcases hi.only i _ hc with hno | ⟨n', he, hcell⟩
    · simp [Cell.most] at hno
    simp only [Cell.cborText.injEq] at he
    subst he
    obtain ⟨hV, hgap, hn0, hn, hon⟩ := hco.cell _ _ hcell
    obtain ⟨k, h1, -, hk, h3⟩ := part_filled hok hF i _ hc
    have hk0 : k = g 0 := by
      rcases h3 with h3 | ⟨u, hu, hku, -⟩
      · simp [Cell.most] at h3
      · rw [hku]; congr 1; omega
    simp only [Cell.most, Option.getD_some] at hk
    have hsq : ∀ p, squeeze (F.fillers g h.V) f (F.off i + p) = f (F.off i + (k + p)) := by
      intro p
      rw [hV, show F.fillers g 1 = [((F.gap 0).start, g 0)] from rfl, hgap]
      simp only [squeeze, dropAt]
      rw [ite_eq_left (by omega), hk0]; congr 1; omega
    have hPi : P.getD i [] = take (fun p => f (F.off i + (k + p))) (n - k) := by
      show (F.parts f g 0 0).getD i [] = _
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have hlen : (P.getD i []).length = n - k := by rw [hPi, length_take]
    have hσ : σ i = (P.getD i []).drop (if n - k ≤ 24 then 1 else 2) := by
      show (match F[i]? with | some (.cborText _) => _ | _ => _) = _
      rw [hc]; simp only [hlen]
    have ht := hl.text _ _ hcell
    rw [← hk0] at ht
    have hz := hsq 0
    rw [Nat.add_zero, Nat.add_zero] at hz
    rcases ht with ⟨hm1, hm2, hb⟩ | ⟨hm1, hb0, hb1⟩
    · rw [hz] at hb
      have e : P.getD i [] = f (F.off i + k) :: σ i := by
        rw [hσ, ite_eq_left hm2, hPi, show n - k = (n - k - 1) + 1 by omega, take_succ]; rfl
      have hsl : (σ i).length = n - k - 1 := by
        have := congrArg List.length e
        rw [hlen] at this; simp only [List.length_cons] at this; omega
      refine ⟨?_, by omega⟩
      rw [e, CborText.textHead, ite_eq_left (by omega)]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      apply UInt8.toNat_inj.1
      rw [hb, UInt8.toNat_ofNat', hsl]; omega
    · rw [hz] at hb0
      rw [hsq 1] at hb1
      have e : P.getD i [] = f (F.off i + k) :: f (F.off i + (k + 1)) :: σ i := by
        rw [hσ, ite_eq_right (by omega), hPi, show n - k = (n - k - 2) + 1 + 1 by omega, take_succ, take_succ]; rfl
      have hsl : (σ i).length = n - k - 2 := by
        have := congrArg List.length e
        rw [hlen] at this; simp only [List.length_cons] at this; omega
      refine ⟨?_, by omega⟩
      rw [e, CborText.textHead, ite_eq_right (by omega), hb0]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
      apply UInt8.toNat_inj.1
      rw [UInt8.toNat_ofNat', hsl]; omega
  have hother : ∀ (i : Nat) (c : Cell), F[i]? = some c → (∀ n, c ≠ .cborText n) → σ i = P.getD i [] := by
    intro i c hc hne
    show (match F[i]? with | some (.cborText _) => _ | _ => _) = _
    rw [hc]
    cases c with
    | cborText n => exact absurd rfl (hne n)
    | _ => rfl
  refine ⟨σ, fun i c hc => ?_, fun T hT => ?_⟩
  · cases c with
    | cborText n => exact (hhead i n hc).1
    | _ => exact hother i _ hc fun n => by simp
  have hPl : P.length = F.length := parts_count f g F 0 0
  have hall : CborText.wire σ (F.cbor 0) = P.flatten := by
    refine wire_cbor σ F 0 P hPl fun i c l h1 h2 => ?_
    have hgd : P.getD i [] = l := by rw [List.getD_eq_getElem?_getD, h2]; rfl
    rw [Nat.zero_add]
    cases c with
    | lit c => exact lit_part hF.lit h1 h2
    | cborText m => simp only; rw [← hgd]; exact (hhead i m h1).1
    | text m any =>
      refine ⟨by rw [hother i _ h1 fun n => by simp, hgd], ?_⟩
      rcases hi.only i _ h1 with hno | ⟨n', he, -⟩
      · have := fixed_part hok hF i _ h1 hno
        rw [h2, Option.some.injEq] at this; rw [this, length_take]
      · simp at he
    | digits m any =>
      refine ⟨by rw [hother i _ h1 fun n => by simp, hgd], ?_⟩
      rcases hi.only i _ h1 with hno | ⟨n', he, -⟩
      · have := fixed_part hok hF i _ h1 hno
        rw [h2, Option.some.injEq] at this; rw [this, length_take]
      · simp at he
    | raw m =>
      refine ⟨by rw [hother i _ h1 fun n => by simp, hgd], ?_⟩
      have := fixed_part hok hF i _ h1 rfl
      rw [h2, Option.some.injEq] at this; rw [this, length_take]
  have hg : CborText.Good σ (B.cbor 4) := by
    have mem : ∀ (F : Form) (n j : Nat), CborText.Sym.text j ∈ F.cbor n → ∃ i m : Nat, j = n + i ∧ F[i]? = some (Cell.cborText m) := by
      intro F
      induction F with
      | nil => intro n j h; simp [Form.cbor] at h
      | cons c r ih =>
        intro n j h
        have go : CborText.Sym.text j ∈ Form.cbor r (n + 1) → ∃ i m : Nat, j = n + i ∧ (c :: r)[i]? = some (Cell.cborText m) := fun h => by
          obtain ⟨i, m, h1, h2⟩ := ih (n + 1) j h
          exact ⟨i + 1, m, by omega, by simpa using h2⟩
        cases c <;> simp [Form.cbor] at h
        case cborText m =>
          rcases h with rfl | h
          · exact ⟨0, m, rfl, rfl⟩
          · exact go h
        all_goals exact go h
    intro j hj
    obtain ⟨i, m, rfl, hm⟩ := mem B 4 j hj
    refine (hhead (4 + i) m ?_).2
    rw [hi.shape, show 4 + i = i + 1 + 1 + 1 + 1 by omega]
    simpa using hm
  have htext := filledText_parts hok hF
  have hw4 : CborText.wire σ (F.cbor 0) = [0xD8, 0x18, 0x58, (σ 3).getD 0 0] ++ CborText.wire σ (B.cbor 4) := by
    rw [hi.shape]; rfl
  have hbody := CborText.read_fill σ _ T hg hT
  have hfl : filledText h F f g L = [0xD8, 0x18, 0x58, (σ 3).getD 0 0] ++ CborText.wire σ (B.cbor 4) := by
    rw [htext, ← hall, hw4]
  have hLl : (filledText h F f g L).length = L := length_take _ _
  have h3 : (filledText h F f g L).getD 3 0 = squeeze (F.fillers g h.V) f 3 := by
    refine take_getD _ _ _ ?_
    have := congrArg List.length hfl
    rw [hLl] at this; simp at this; omega
  have hitem := hl.item.2.2.2
  rw [hfl] at hLl h3 ⊢
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.length_cons] at hLl h3 ⊢
  rw [CborText.readItem, ite_eq_left ⟨rfl, rfl, rfl, by rw [h3]; omega⟩]
  exact hbody

/-! ## Every credential of the form has the same statement -/

/-- What a cell may hold. -/
def Cell.Fits : Cell → List UInt8 → Prop
  | .lit c, v => v = [c]
  | .text n any, v => Body v ∧ if any then v.length ≤ n else v.length = n
  | .digits n any, v => Digits v ∧ if any then v.length ≤ n else v.length = n
  | .raw n, v => v.length = n
  | .cborText n, v => v ≠ [] ∧ v.length ≤ n

/-- `vs` are contents for the cells of a form. -/
def Form.Fits : Form → List (List UInt8) → Prop
  | [], [] => True
  | c :: r, v :: vs => c.Fits v ∧ Form.Fits r vs
  | _, _ => False

theorem Cell.Fits.len {c : Cell} {v : List UInt8} (h : c.Fits v) :
    v.length ≤ c.width ∧ (c.most = none → v.length = c.width) ∧ ∀ m, c.most = some m → c.width - v.length ≤ m := by
  cases c with
  | lit c => subst h; simp [Cell.width, Cell.most]
  | raw n => simp only [Cell.Fits] at h; simp [Cell.width, Cell.most, h]
  | text n any => cases any <;> simp [Cell.Fits] at h <;> simp [Cell.width, Cell.most, h.2]
  | digits n any =>
    have h1 : 0 < v.length := List.length_pos_iff.2 h.1.1
    cases any <;> simp [Cell.Fits] at h <;> simp [Cell.width, Cell.most, h.2]
    omega
  | cborText n =>
    have h1 : 0 < v.length := List.length_pos_iff.2 h.1
    simp [Cell.Fits] at h; simp [Cell.width, Cell.most, h.2]; omega

/-- A value at the right end of its cell. -/
def padCell (c : Cell) (v : List UInt8) : List UInt8 := List.replicate (c.width - v.length) 48 ++ v

def Form.pad : Form → List (List UInt8) → List UInt8
  | c :: r, v :: vs => padCell c v ++ Form.pad r vs
  | _, _ => []

def Form.gapLens : Form → List (List UInt8) → List Nat
  | c :: r, v :: vs => if c.most.isSome then (c.width - v.length) :: Form.gapLens r vs else Form.gapLens r vs
  | _, _ => []

/-- The padded text of contents `vs`, and its fillers' lengths. -/
def Form.padded (F : Form) (vs : List (List UInt8)) (p : Nat) : UInt8 := (F.pad vs).getD p 0
def Form.fillerLens (F : Form) (vs : List (List UInt8)) (v : Nat) : Nat := (F.gapLens vs).getD v 0

theorem length_padCell {c : Cell} {v : List UInt8} (h : c.Fits v) : (padCell c v).length = c.width := by
  have := h.len.1; simp [padCell]; omega

theorem getD_mid (a b c : List UInt8) (p : Nat) (hp : p < b.length) : (a ++ (b ++ c)).getD (a.length + p) 0 = b.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show a.length + p - a.length = p by omega, List.getElem?_append_left hp]

theorem take_getD_self (l : List UInt8) : take (fun p => l.getD p 0) l.length = l := by
  apply list_ext_getD
  · exact length_take _ _
  · intro p hp; rw [length_take] at hp; exact take_getD _ _ _ hp

theorem parts_padded : ∀ (F : Form) (vs : List (List UInt8)) (pre : List UInt8) (gl : List Nat), F.Fits vs →
    F.parts (fun p => (pre ++ F.pad vs).getD p 0) (fun v => (gl ++ F.gapLens vs).getD v 0) pre.length gl.length = vs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | c :: r, v :: vs, pre, gl, h => by
    obtain ⟨hc, hr⟩ := h
    have hl := hc.len
    have hp := length_padCell hc
    have ih := fun gl' => parts_padded r vs (pre ++ padCell c v) gl' hr
    simp only [List.append_assoc, List.length_append, hp] at ih
    cases hm : c.most with
    | none =>
      have hw := hl.2.1 hm
      simp only [Form.parts, hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Form.pad, Form.gapLens]
      rw [ih gl]
      congr 1
      have e : padCell c v = v := by simp [padCell, hw]
      rw [← hw]
      refine (take_congr fun p hp => ?_).trans (take_getD_self v)
      rw [e]; exact getD_mid _ _ _ _ hp
    | some m =>
      simp only [Form.parts, hm, Option.isSome_some, ↓reduceIte, Form.pad, Form.gapLens]
      have hg : (gl ++ (c.width - v.length) :: Form.gapLens r vs).getD gl.length 0 = c.width - v.length := by simp
      have ih2 := ih (gl ++ [c.width - v.length])
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at ih2
      rw [hg, ih2]
      congr 1
      rw [show c.width - (c.width - v.length) = v.length by omega]
      refine (take_congr fun p hp' => ?_).trans (take_getD_self v)
      rw [getD_mid _ _ _ _ (by rw [hp]; omega), padCell]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp)]; simp

theorem pad_lit : ∀ (F : Form) (vs : List (List UInt8)), F.Fits vs → ∀ (p : Nat) (c : UInt8), F.pads[p]? = some (.lit c) →
    (F.pad vs).getD p 0 = c
  | [], _, _, p, c, h => by simp [Form.pads] at h
  | _ :: _, [], h, _, _, _ => h.elim
  | d :: r, v :: vs, h, p, c, hp => by
    obtain ⟨hc, hr⟩ := h
    have hl := length_padCell hc
    simp only [Form.pads, List.flatMap_cons] at hp
    simp only [Form.pad, List.getD_eq_getElem?_getD]
    by_cases hw : p < d.width
    · rw [List.getElem?_append_left (by rw [length_cell]; exact hw)] at hp
      rw [List.getElem?_append_left (by rw [hl]; exact hw)]
      cases d <;> simp only [Cell.pads, List.getElem?_replicate] at hp
      case lit e =>
        have : p = 0 := by simp [Cell.width] at hw; exact hw
        subst this
        simp at hp; subst hp
        have hv : v = [e] := hc
        subst hv; simp [padCell, Cell.width]
      all_goals (split at hp <;> simp at hp)
    · rw [List.getElem?_append_right (by rw [length_cell]; omega), length_cell] at hp
      rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      have := pad_lit r vs hr _ c hp
      rwa [List.getD_eq_getElem?_getD] at this

theorem gapLens_most : ∀ (F : Form) (vs : List (List UInt8)), F.Fits vs → ∀ (o u : Nat) (d : Gap),
    (F.gapLens vs).getD u 0 ≤ ((F.gapsFrom o).getD u d).most ∨ (F.gapsFrom o).length ≤ u ∧ (F.gapLens vs).getD u 0 = 0
  | [], [], _, _, _, _ => .inr ⟨by simp [Form.gapsFrom], by simp [Form.gapLens]⟩
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | c :: r, v :: vs, h, o, u, d => by
    obtain ⟨hc, hr⟩ := h
    rw [gapsFrom_cons]
    cases hm : c.most with
    | none =>
      simp only [Form.gapLens, hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact gapLens_most r vs hr _ u d
    | some m =>
      simp only [Form.gapLens, hm, Option.isSome_some, ↓reduceIte]
      cases u with
      | zero => left; simpa using hc.len.2.2 m hm
      | succ u =>
        rcases gapLens_most r vs hr (o + c.width) u d with h | h
        · left; simpa using h
        · right; simpa using h

theorem pad_fill : ∀ (F : Form) (vs : List (List UInt8)), F.Fits vs → ∀ (o u p : Nat) (x : Gap), (F.gapsFrom o)[u]? = some x →
    x.start ≤ o + p → o + p < x.start + (F.gapLens vs).getD u 0 → (F.pad vs).getD p 0 = 48
  | [], _, _, _, _, _, _, h, _, _ => by simp [Form.gapsFrom] at h
  | _ :: _, [], h, _, _, _, _, _, _, _ => h.elim
  | c :: r, v :: vs, h, o, u, p, x, hx, h1, h2 => by
    obtain ⟨hc, hr⟩ := h
    have hl := length_padCell hc
    have hlen := hc.len
    have go : ∀ u, (Form.gapsFrom r (o + c.width))[u]? = some x → o + p < x.start + (Form.gapLens r vs).getD u 0 →
        (Form.pad (c :: r) (v :: vs)).getD p 0 = 48 := by
      intro u hx h2
      have hs := gapsFrom_start r _ x (List.mem_of_getElem? hx)
      have := pad_fill r vs hr (o + c.width) u (p - c.width) x hx (by omega) (by omega)
      simp only [Form.pad, List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by omega), hl]; exact this
    rw [gapsFrom_cons] at hx
    cases hm : c.most with
    | none =>
      simp only [hm] at hx
      simp only [Form.gapLens, hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2
      exact go u hx h2
    | some m =>
      simp only [hm] at hx
      simp only [Form.gapLens, hm, Option.isSome_some, ↓reduceIte] at h2
      cases u with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        simp only [List.getD_cons_zero] at h2 h1
        simp only [Form.pad, padCell, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left (by omega)]; rfl
      | succ u => exact go u (by simpa using hx) (by simpa using h2)

/-- The cell a place is in. -/
theorem locate : ∀ (F : Form) (p : Nat), p < F.len → ∃ (i : Nat) (c : Cell) (j : Nat), F[i]? = some c ∧ p = F.off i + j ∧ j < c.width
  | [], p, h => by simp [Form.len, Form.pads] at h
  | c :: r, p, h => by
    have hl : Form.len (c :: r) = c.width + Form.len r := by simp [Form.len, Form.pads, length_cell]
    by_cases hw : p < c.width
    · exact ⟨0, c, p, rfl, by simp [Form.off], hw⟩
    · obtain ⟨i, d, j, h1, h2, h3⟩ := locate r (p - c.width) (by omega)
      exact ⟨i + 1, d, j, by simpa using h1, by simp only [Form.off, List.take_succ_cons, List.map_cons, List.sum_cons] at h2 ⊢; omega, h3⟩

theorem pad_at : ∀ (F : Form) (vs : List (List UInt8)), F.Fits vs → ∀ (i : Nat) (c : Cell), F[i]? = some c →
    ∃ v, vs[i]? = some v ∧ c.Fits v ∧ ∀ j, j < c.width → (F.pad vs).getD (F.off i + j) 0 = (padCell c v).getD j 0
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => h.elim
  | d :: r, v :: vs, h, 0, c, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    refine ⟨v, rfl, h.1, fun j hj => ?_⟩
    simp only [Form.off, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, Form.pad, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [length_padCell h.1]; exact hj)]
  | d :: r, v :: vs, h, i + 1, c, hc => by
    obtain ⟨w, h1, h2, h3⟩ := pad_at r vs h.2 i c (by simpa using hc)
    refine ⟨w, by simpa using h1, h2, fun j hj => ?_⟩
    have ho : Form.off (d :: r) (i + 1) = d.width + Form.off r i := by simp [Form.off]
    rw [← h3 j hj, ho]
    simp only [Form.pad, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [length_padCell h.1]; omega), length_padCell h.1]
    congr 2; omega

/-- Whether a backslash is open before each byte. -/
def open' (f : Nat → UInt8) : Nat → Bool
  | 0 => false
  | p + 1 => decide ((f p).toNat = 92) && !open' f p

theorem open_succ (f : Nat → UInt8) (p : Nat) : open' f (p + 1) = (decide ((f p).toNat = 92) && !open' f p) := rfl

theorem body_step : ∀ (v : List UInt8) (e e' : Bool), JsonText.body e v = some e' → ∀ q, q < v.length → ∀ s,
    JsonText.body e (v.take q) = some s → 32 ≤ (v.getD q 0).toNat ∧ ((v.getD q 0).toNat = 34 → s = true) ∧
      JsonText.body e (v.take (q + 1)) = some (decide ((v.getD q 0).toNat = 92) && !s)
  | [], _, _, _, _, h, _, _ => by simp at h
  | c :: v, e, e', h, 0, _, s, hs => by
    simp only [List.take_zero, JsonText.body, Option.some.injEq] at hs
    subst hs
    cases e with
    | true =>
      simp only [JsonText.body] at h
      by_cases h32 : c.toNat < 32
      · simp [h32] at h
      · simp [JsonText.body, h32]; omega
    | false =>
      simp only [JsonText.body] at h
      by_cases hc : c.toNat = 34 ∨ c.toNat < 32
      · simp [hc] at h
      · have h1 : c.toNat ≠ 34 := fun x => hc (.inl x)
        have h2 : ¬ c.toNat < 32 := fun x => hc (.inr x)
        simp [JsonText.body, h1, h2]; omega
  | c :: v, e, e', h, q + 1, hq, s, hs => by
    simp only [List.length_cons] at hq
    simp only [List.take_succ_cons, List.getD_cons_succ] at hs ⊢
    cases e with
    | true =>
      simp only [JsonText.body] at h hs ⊢
      by_cases h32 : c.toNat < 32
      · simp [h32] at h
      · simp only [h32, ↓reduceIte] at h hs ⊢
        exact body_step v _ e' h q (by omega) s hs
    | false =>
      simp only [JsonText.body] at h hs ⊢
      by_cases hc : c.toNat = 34 ∨ c.toNat < 32
      · simp [hc] at h
      · simp only [hc, ↓reduceIte] at h hs ⊢
        exact body_step v _ e' h q (by omega) s hs

/-- **Contents that fit have an opening.** Any contents of the cells of a form, of any lengths the cells take, are what some padded
text of the form holds. -/
theorem fill_form {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} (hok : FormOk b64 h F start a shift)
    (hsep : ∀ i n any, F[i]? = some (Cell.text n any) →
      (F.off i = 0 ∨ F.strs (F.off i - 1) = false) ∧ F.strs (F.off i + n) = false)
    (vs : List (List UInt8)) (hv : F.Fits vs) :
    Filled h F (F.padded vs) (F.fillerLens vs) vs.flatten.length ∧ F.parts (F.padded vs) (F.fillerLens vs) 0 0 = vs ∧
      filledText h F (F.padded vs) (F.fillerLens vs) vs.flatten.length = vs.flatten := by
  have hparts : F.parts (F.padded vs) (F.fillerLens vs) 0 0 = vs := by
    have := parts_padded F vs [] [] hv
    simp only [List.nil_append, List.length_nil] at this
    exact this
  have hmost : ∀ v, v < h.V → F.fillerLens vs v ≤ (F.gap v).most := by
    intro v _
    rcases gapLens_most F vs hv 0 v ⟨F.len, 0⟩ with h | ⟨_, h⟩
    · exact h
    · rw [Form.fillerLens, h]; exact Nat.zero_le _
  have hlen := parts_len hok hmost (f := F.padded vs)
  rw [hparts] at hlen
  let f' := fun p => if F.strs p then F.padded vs p else 48
  have key : ∀ p, F.strs p = true → 32 ≤ (f' p).toNat ∧ ((f' p).toNat = 34 → open' f' p = true) ∧
      (open' f' (p + 1) = true → F.strs (p + 1) = true) := by
    intro p hp
    have hplt : p < F.len := by
      apply Nat.lt_of_not_le; intro hge
      have : F.pads[p]? = none := List.getElem?_eq_none hge
      simp [Form.strs, this] at hp
    obtain ⟨i, c, j, hc, rfl, hj⟩ := locate F p hplt
    have hct : ∃ n any, c = .text n any := by
      rw [Form.strs, pads_at F i j c hc hj] at hp
      cases c with
      | text n any => exact ⟨n, any, rfl⟩
      | lit c => cases j <;> simp [Cell.pads] at hp
      | _ => simp [Cell.pads, List.getElem?_replicate] at hp
    obtain ⟨n, any, rfl⟩ := hct
    obtain ⟨v, -, hfit, hpad⟩ := pad_at F vs hv i _ hc
    obtain ⟨hs1, hs2⟩ := hsep i n any hc
    have hb : JsonText.body false v = some false := hfit.1
    have hl := hfit.len.1
    simp only [Cell.width] at hj hl hpad
    have hf' : ∀ j, j < n → f' (F.off i + j) = (padCell (.text n any) v).getD j 0 := fun j hj => by
      show (if F.strs _ then _ else _) = _
      rw [strs_text hc j hj]; exact hpad j hj
    have hcell : ∀ j, j < n → (padCell (.text n any) v).getD j 0 = if j < n - v.length then 48 else v.getD (j - (n - v.length)) 0 := by
      intro j _
      simp only [padCell, Cell.width, List.getD_eq_getElem?_getD]
      by_cases h : j < n - v.length
      · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, ite_eq_left h, ite_eq_left h]; rfl
      · rw [List.getElem?_append_right (by simpa using h), ite_eq_right h]; simp
    have ho0 : open' f' (F.off i) = false := by
      by_cases h0 : F.off i = 0
      · rw [h0]; rfl
      · have h1 := hs1.resolve_left h0
        have : open' f' (F.off i - 1 + 1) = false := by
          have : f' (F.off i - 1) = 48 := by show (if F.strs _ then _ else _) = _; rw [h1]; rfl
          rw [open_succ, this]; rfl
        rwa [show F.off i - 1 + 1 = F.off i by omega] at this
    have hfill : ∀ j, j ≤ n - v.length → open' f' (F.off i + j) = false := by
      intro j
      induction j with
      | zero => intro _; exact ho0
      | succ j _ =>
        intro hj
        rw [← Nat.add_assoc, open_succ, hf' j (by omega), hcell j (by omega), ite_eq_left (by omega)]; rfl
    have hbody : ∀ q, q ≤ v.length → JsonText.body false (v.take q) = some (open' f' (F.off i + (n - v.length + q))) := by
      intro q
      induction q with
      | zero => intro _; rw [Nat.add_zero, hfill _ (Nat.le_refl _)]; rfl
      | succ q ih =>
        intro hq
        have := (body_step v false false hb q (by omega) _ (ih (by omega))).2.2
        rw [this, show F.off i + (n - v.length + (q + 1)) = F.off i + (n - v.length + q) + 1 by omega, open_succ, hf' _ (by omega),
          hcell _ (by omega), ite_eq_right (by omega),
          show n - v.length + q - (n - v.length) = q by omega]
    have hnext : open' f' (F.off i + j + 1) = true → F.strs (F.off i + j + 1) = true := by
      intro ho
      by_cases hj1 : j + 1 < n
      · rw [Nat.add_assoc]; exact strs_text hc (j + 1) hj1
      · have := hbody v.length (Nat.le_refl _)
        rw [List.take_length, hb, show F.off i + (n - v.length + v.length) = F.off i + j + 1 by omega, ho] at this
        cases this
    refine ⟨?_, ?_, hnext⟩ <;> rw [hf' j hj, hcell j hj]
    · by_cases hk : j < n - v.length
      · rw [ite_eq_left hk]; decide
      · rw [ite_eq_right hk]
        exact (body_step v false false hb _ (by omega) _ (hbody (j - (n - v.length)) (by omega))).1
    · by_cases hk : j < n - v.length
      · rw [ite_eq_left hk]; intro h; exact absurd h (by decide)
      · rw [ite_eq_right hk]
        intro h34
        have := (body_step v false false hb _ (by omega) _ (hbody (j - (n - v.length)) (by omega))).2.1 h34
        rwa [show n - v.length + (j - (n - v.length)) = j by omega] at this
  have hF : Filled h F (F.padded vs) (F.fillerLens vs) vs.flatten.length := by
    refine ⟨fun p c hp => pad_lit F vs hv p c hp, hmost, fun v hvV p h1 h2 => ?_, ⟨open' f', rfl, fun p _ => ?_, fun p _ => ?_, fun p _ => rfl,
      fun p _ ho => ?_⟩, hlen⟩
    · by_cases hlt : v < (F.gapsFrom 0).length
      · have hx := List.getElem?_eq_getElem hlt
        have hgap : F.gap v = (F.gapsFrom 0)[v] := by rw [Form.gap, List.getD_eq_getElem?_getD, hx]; rfl
        rw [hgap] at h1 h2
        exact pad_fill F vs hv 0 v p _ hx (by omega) (by rw [Nat.zero_add]; exact h2)
      · have := hmost v hvV
        have h0 : (F.gap v).most = 0 := by
          rw [Form.gap, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        omega
    · by_cases hp : F.strs p = true
      · exact (key p hp).1
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; decide
    · by_cases hp : F.strs p = true
      · exact (key p hp).2.1
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; intro h; exact absurd h (by decide)
    · by_cases hp : F.strs p = true
      · exact (key p hp).2.2 ho
      · have : f' p = 48 := by show (if F.strs p then _ else _) = _; rw [ite_eq_right hp]
        have : open' f' (p + 1) = false := by rw [open_succ, this]; rfl
        rw [this] at ho; cases ho
  exact ⟨hF, hparts, by rw [filledText_parts hok hF, hparts]⟩

/-- A credential, as the contents of the cells of its document and of the claims it opens, with the holder's key. -/
structure Values where
  doc : List (List UInt8)
  item : Nat → List (List UInt8)
  x : List UInt8
  y : List UInt8
  n : Nat → BitVec 64
  m : Nat → BitVec 64

/-- The opening of a statement for a credential. -/
def Values.opening (C : Values) (s : Stmt) : Opening where
  doc := s.form.padded C.doc
  gaps := s.form.fillerLens C.doc
  len := C.doc.flatten.length
  item i := (s.items i).form.padded (C.item i)
  itemGaps i := (s.items i).form.fillerLens (C.item i)
  itemLen i := (C.item i).flatten.length
  n := C.n
  m := C.m

/-- No two strings' cells touch. -/
def Form.Apart (F : Form) : Prop := ∀ i n any, F[i]? = some (Cell.text n any) →
  (F.off i = 0 ∨ F.strs (F.off i - 1) = false) ∧ F.strs (F.off i + n) = false

/-- A credential shows what a statement asks: its values fit the cells, its key and digests are where the form has them, and its numbers
are in range. -/
structure Shows (z : Size) (s : Stmt) (C : Values) : Prop where
  doc : s.form.Fits C.doc
  item : ∀ i, i < itemCount → (s.items i).form.Fits (C.item i)
  key : C.x.length = 32 ∧ C.y.length = 32
  hx : Written z.b64 C.x fun p => s.form.padded C.doc (s.xOff + p)
  hy : Written z.b64 C.y fun p => s.form.padded C.doc (s.yOff + p)
  nums : ∀ k, k < docNums → NumHolds (s.nums k) (s.form.padded C.doc) (C.m k)
  itemNum : ∀ i, i < itemCount → NumHolds (s.items i).num ((s.items i).form.padded (C.item i)) (C.n i)
  place : ∀ i, i < itemCount → ∃ k, k < 2 ^ slotBits ∧
    Written z.b64 (sha256 (encode z.b64 (C.item i).flatten)) fun p => s.form.padded C.doc (s.slots k + p)
  cbor : z.b64 = false → ∀ i, i < itemCount → CborLens (s.items i).form
    (squeeze ((s.items i).form.fillers ((s.items i).form.fillerLens (C.item i)) z.item.V) ((s.items i).form.padded (C.item i)))
    ((s.items i).form.fillerLens (C.item i)) (C.item i).flatten.length

/-- A request with a credential's outputs. -/
def Stmt.out (s : Stmt) (tag port : List (BitVec 64)) : Stmt := { s with scopeTag := tag, busPortCommit := port }

/-- The credential's pseudonym in the scope of `s`. -/
def Values.tag (C : Values) (s : Stmt) : List (BitVec 64) :=
  vcScopeNullifier s.schemaId ((C.opening s).blind s C.x C.y) s.scope

/-- Its port under `salt`. -/
def Values.port (C : Values) (s : Stmt) (salt : List (BitVec 64)) : List (BitVec 64) :=
  vcBusCommit s.busSchema (vcAttrLeaf s.schemaId s.issuerEpoch s.issuerPkDigest (C.opening s).attrs ((C.opening s).blind s C.x C.y))
    s.leafHolder s.effBudget s.effOps salt

/-- **Every credential that shows what is asked has an opening**, for its own document and claims. -/
theorem shown_holds (z : Size) (s : Stmt) (hok : StmtOk z s) (hd : s.form.Apart) (hi : ∀ i, i < itemCount → (s.items i).form.Apart)
    (C : Values) (h : Shows z s C) (salt : List (BitVec 64)) (hs : salt.length = 4) :
    Holds z (s.out (C.tag s) (C.port s salt)) (sha256 (s.header ++ encode z.b64 C.doc.flatten)) C.x C.y (C.opening s) := by
  obtain ⟨h1, -, h3⟩ := fill_form hok.form hd C.doc h.doc
  have hit : ∀ i, i < itemCount → ItemOk z (s.items i) := fun i hi => by
    obtain h | h : i = 0 ∨ i = 1 := by unfold itemCount at hi; omega
    · subst h; exact hok.item0
    · subst h; exact hok.item1
  have hsha : ∀ m, (sha256 m).length = 32 := fun m => by rw [sha256, length_digestBytes]
  refine ⟨h1, ?_, h.hx, h.hy, h.nums, fun i hlt => ?_, ⟨rfl, salt, hs, rfl⟩, hsha _, h.key.1, h.key.2⟩
  · show _ = sha256 (s.header ++ encode z.b64 (filledText z.doc s.form (s.form.padded C.doc) (s.form.fillerLens C.doc) C.doc.flatten.length))
    rw [h3]
  · obtain ⟨g1, -, g3⟩ := fill_form (hit i hlt).form (hi i hlt) (C.item i) (h.item i hlt)
    refine ⟨g1, ?_, h.itemNum i hlt, fun hb => h.cbor hb i hlt⟩
    show ∃ k, k < 2 ^ slotBits ∧ Written z.b64 (sha256 (encode z.b64 (filledText z.item (s.items i).form
      ((s.items i).form.padded (C.item i)) ((s.items i).form.fillerLens (C.item i)) (C.item i).flatten.length))) _
    rw [g3]; exact h.place i hlt

theorem regionWord_same (bad : Nat → Prop) : ∀ (rs rs' : List Region) (i : Nat), rs.map (·.1) = rs'.map (·.1) →
    (∀ (k : Nat) (r r' : Region), rs[k]? = some r → rs'[k]? = some r' → bad k ∨ r.2 = r'.2) →
    (∀ (k : Nat) (r : Region), rs[k]? = some r → bad k → ¬ (regionBase (rs.map (·.1)) k ≤ i ∧ i < regionBase (rs.map (·.1)) k + r.1)) →
    regionWord rs i = regionWord rs' i
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | (n, f) :: rs, (n', f') :: rs', i, hl, hs, hb => by
    simp only [List.map_cons, List.cons.injEq] at hl
    obtain ⟨rfl, hl⟩ := hl
    by_cases hi : i < n
    · rw [regionWord, regionWord, ite_eq_left hi, ite_eq_left hi]
      rcases hs 0 _ _ rfl rfl with h | h
      · exact absurd ⟨Nat.zero_le _, by simpa [regionBase] using hi⟩ (hb 0 _ rfl h)
      · exact congrFun h i
    · rw [regionWord, regionWord, ite_eq_right hi, ite_eq_right hi]
      refine regionWord_same (fun k => bad (k + 1)) rs rs' (i - n) hl (fun k r r' h1 h2 => hs (k + 1) r r' (by simpa using h1) (by simpa using h2))
        fun k r h1 h2 h3 => hb (k + 1) r (by simpa using h1) h2 ?_
      simp only [List.map_cons, regionBase]; omega

/-- The outputs are in their own words. -/
theorem words_out (z : Size) (s : Stmt) (t t' p p' : List (BitVec 64)) (i : Nat)
    (h1 : ¬ (R z 34 ≤ i ∧ i < R z 34 + 4)) (h2 : ¬ (R z 37 ≤ i ∧ i < R z 37 + 4)) :
    ((s.out t p).pubIo z).getD i 0#64 = ((s.out t' p').pubIo z).getD i 0#64 := by
  have e : regionWord ((s.out t p).regions z) i = regionWord ((s.out t' p').regions z) i := by
    refine regionWord_same (fun k => k = 34 ∨ k = 37) _ _ i (by rw [regions_lens, regions_lens]) (fun k r r' hr hr' => ?_) fun k r hr hk => ?_
    · have hlt : k < 41 := (List.getElem?_eq_some_iff.1 hr).1
      by_cases hk : k = 34 ∨ k = 37
      · exact .inl hk
      · right
        have : ∀ k : Fin 41, ¬ (k.val = 34 ∨ k.val = 37) →
            (((s.out t p).regions z)[k.val]?).map (·.2) = (((s.out t' p').regions z)[k.val]?).map (·.2) := by
          intro k hk
          match k with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩
          | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩ | ⟨20, _⟩ | ⟨21, _⟩ | ⟨22, _⟩ | ⟨23, _⟩ | ⟨24, _⟩
          | ⟨25, _⟩ | ⟨26, _⟩ | ⟨27, _⟩ | ⟨28, _⟩ | ⟨29, _⟩ | ⟨30, _⟩ | ⟨31, _⟩ | ⟨32, _⟩ | ⟨33, _⟩ | ⟨35, _⟩ | ⟨36, _⟩ | ⟨38, _⟩
          | ⟨39, _⟩ | ⟨40, _⟩ => rfl
          | ⟨34, _⟩ => exact absurd (.inl rfl) hk
          | ⟨37, _⟩ => exact absurd (.inr rfl) hk
          | ⟨n + 41, h⟩ => exact absurd h (by omega)
        have := this ⟨k, hlt⟩ hk
        simp only [hr, hr', Option.map_some, Option.some.injEq] at this
        exact this
    · rw [regions_lens]
      rcases hk with rfl | rfl
      · have : r.1 = 4 := by
          have : ((s.out t p).regions z)[34]? = some (4, _) := rfl
          rw [hr] at this; exact congrArg Prod.fst (Option.some.inj this)
        rw [this]; exact h1
      · have : r.1 = 4 := by
          have : ((s.out t p).regions z)[37]? = some (4, _) := rfl
          rw [hr] at this; exact congrArg Prod.fst (Option.some.inj this)
        rw [this]; exact h2
  simp only [Stmt.pubIo, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < pubCount z
  · rw [List.getElem?_range hi]; exact e
  · rw [List.getElem?_eq_none (by simpa using hi)]; rfl

/-- **The lengths of what is hidden are not in the statement.** `s` is a request, written before anything of a credential is seen. Any two
credentials that show what it asks, whatever their hidden values and however long those are, both have openings, and the words of their
two statements are the same everywhere but in the pseudonym and the port, which are hashes of the credentials' secrets. -/
theorem lengths_hidden (z : Size) (s : Stmt) (hok : StmtOk z s) (hd : s.form.Apart) (hi : ∀ i, i < itemCount → (s.items i).form.Apart)
    (C C' : Values) (h : Shows z s C) (h' : Shows z s C') (salt salt' : List (BitVec 64)) (hs : salt.length = 4) (hs' : salt'.length = 4) :
    Holds z (s.out (C.tag s) (C.port s salt)) (sha256 (s.header ++ encode z.b64 C.doc.flatten)) C.x C.y (C.opening s) ∧
    Holds z (s.out (C'.tag s) (C'.port s salt')) (sha256 (s.header ++ encode z.b64 C'.doc.flatten)) C'.x C'.y (C'.opening s) ∧
    ∀ i, ¬ (R z 34 ≤ i ∧ i < R z 34 + 4) → ¬ (R z 37 ≤ i ∧ i < R z 37 + 4) →
      ((s.out (C.tag s) (C.port s salt)).pubIo z).getD i 0#64 = ((s.out (C'.tag s) (C'.port s salt')).pubIo z).getD i 0#64 :=
  ⟨shown_holds z s hok hd hi C h salt hs, shown_holds z s hok hd hi C' h' salt' hs', fun i h1 h2 => words_out z s _ _ _ _ i h1 h2⟩

#assert_std_axioms filledText_parts json_meaning cbor_meaning item_meaning fill_form shown_holds lengths_hidden

end PanZk.Passkey.StandardVc

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Passkey.StandardVcMeaning
import PanZk.Passkey.StandardVcPresentation
import PanZk.Passkey.Delegation

/-!
# One credential, one pseudonym

The pseudonym of a standard credential is a hash of 32 bytes of its first opened claim, which hold the issuer's salt, of the holder's
key, which its document names, and of the scope. The prover holds the lengths of the fillers, so it has to be shown that it cannot choose
what those bytes are: two openings of one document, or of one claim, under one form have the same contents in every cell
(`fits_once`), so the same key and the same salt (`blind_once`).

`Readable` is what a verifier checks of a request's forms, once, for that and for the documents to have a meaning.
-/

namespace PanZk.Passkey.StandardVc

open PanZk.Passkey.VcGadgets
open PanZk.Passkey.Sha256Words
open JsonText (Body Digits)

set_option autoImplicit false

/-- After each value of a hidden length comes a byte that the value cannot have, or nothing of a hidden length. -/
def Form.Once : Form → Prop
  | [] => True
  | c :: r => (match c with
    | .text _ true => ∃ r', r = .lit 34 :: r'
    | .digits _ true => ∃ d r', r = .lit d :: r' ∧ ¬ (48 ≤ d.toNat ∧ d.toNat ≤ 57)
    | .cborText _ => ∀ d ∈ r, d.most = none
    | _ => True) ∧ Form.Once r

theorem body_append : ∀ (v w : List UInt8) (e s : Bool), JsonText.body e v = some s → JsonText.body e (v ++ w) = JsonText.body s w
  | [], _, _, _, h => by simp only [JsonText.body, Option.some.injEq] at h; subst h; rfl
  | c :: v, w, true, s, h => by
    simp only [JsonText.body, List.cons_append] at h ⊢
    by_cases hc : c.toNat < 32
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h ⊢; exact body_append v w _ s h
  | c :: v, w, false, s, h => by
    simp only [JsonText.body, List.cons_append] at h ⊢
    by_cases hc : c.toNat = 34 ∨ c.toNat < 32
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h ⊢; exact body_append v w _ s h

/-- Two values before the same stop byte, which neither can go past, are one. -/
theorem stop_once (P : List UInt8 → Prop) (d : UInt8) (hP : ∀ v t, P v → ¬ P (v ++ d :: t)) {v v' a b : List UInt8} (h : P v) (h' : P v')
    (e : v ++ d :: a = v' ++ d :: b) : v = v' := by
  rcases List.append_eq_append_iff.1 e with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
  · cases t with
    | nil => simpa using h1.symm
    | cons x t =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1] at h'
      exact absurd h' (hP v t h)
  · cases t with
    | nil => simpa using h1
    | cons x t =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1] at h
      exact absurd h (hP v' t h')

theorem fixed_length : ∀ (F : Form) (vs : List (List UInt8)), F.Fits vs → (∀ d ∈ F, d.most = none) → vs.flatten.length = F.len
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | c :: r, v :: vs, h, hn => by
    have := fixed_length r vs h.2 fun d hd => hn d (List.mem_cons_of_mem _ hd)
    have hv := h.1.len.2.1 (hn c List.mem_cons_self)
    have hl : Form.len (c :: r) = c.width + Form.len r := by simp [Form.len, Form.pads, length_cell]
    rw [List.flatten_cons, List.length_append, this, hv, hl]

/-- **The text determines the contents of the cells.** -/
theorem fits_once : ∀ (F : Form) (vs vs' : List (List UInt8)), F.Once → F.Fits vs → F.Fits vs' → vs.flatten = vs'.flatten → vs = vs'
  | [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | c :: r, v :: vs, v' :: vs', ho, h, h', e => by
    simp only [List.flatten_cons] at e
    have done : v = v' → v :: vs = v' :: vs' := fun hv => by
      subst hv
      rw [fits_once r vs vs' ho.2 h.2 h'.2 (List.append_cancel_left e)]
    have byLen : v.length = v'.length → v = v' := fun hl => (List.append_inj e hl).1
    have fixed : c.most = none → v :: vs = v' :: vs' := fun hm => done (byLen (by rw [h.1.len.2.1 hm, h'.1.len.2.1 hm]))
    have stop : ∀ (d : UInt8) (r' : Form), r = .lit d :: r' → ∃ a b, vs.flatten = d :: a ∧ vs'.flatten = d :: b := by
      intro d r' hr
      subst hr
      have hs := h.2; have hs' := h'.2
      cases vs with
      | nil => exact hs.elim
      | cons x xs =>
        cases vs' with
        | nil => exact hs'.elim
        | cons y ys =>
          have hx : x = [d] := hs.1
          have hy : y = [d] := hs'.1
          exact ⟨xs.flatten, ys.flatten, by rw [hx]; rfl, by rw [hy]; rfl⟩
    cases c with
    | lit c => exact fixed rfl
    | raw n => exact fixed rfl
    | text n any =>
      cases any with
      | false => exact fixed rfl
      | true =>
        obtain ⟨r', hr⟩ := ho.1
        obtain ⟨a, b, ha, hb⟩ := stop 34 r' hr
        rw [ha, hb] at e
        exact done (stop_once Body 34 (fun v t hv hv' => by
          rw [Body, body_append v _ false false hv] at hv'; simp [JsonText.body] at hv') h.1.1 h'.1.1 e)
    | digits n any =>
      cases any with
      | false => exact fixed rfl
      | true =>
        obtain ⟨d, r', hr, hd⟩ := ho.1
        obtain ⟨a, b, ha, hb⟩ := stop d r' hr
        rw [ha, hb] at e
        exact done (stop_once Digits d (fun v t _ hv' => hd (hv'.2 d (by simp))) h.1.1 h'.1.1 e)
    | cborText n =>
      have h1 := fixed_length r vs h.2 ho.1
      have h2 := fixed_length r vs' h'.2 ho.1
      refine done (byLen ?_)
      have := congrArg List.length e
      simp only [List.length_append] at this
      omega

theorem fits_of_at : ∀ (F : Form) (vs : List (List UInt8)), vs.length = F.length →
    (∀ (i : Nat) (c : Cell) (v : List UInt8), F[i]? = some c → vs[i]? = some v → c.Fits v) → F.Fits vs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | c :: r, v :: vs, h, hf =>
    ⟨hf 0 c v rfl rfl, fits_of_at r vs (by simpa using h) fun i d w h1 h2 => hf (i + 1) d w (by simpa using h1) (by simpa using h2)⟩

section
variable {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} {f : Nat → UInt8} {g : Nat → Nat} {L : Nat}

theorem part_length (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (i : Nat) (c : Cell) (v : List UInt8)
    (hc : F[i]? = some c) (hv : (F.parts f g 0 0)[i]? = some v) :
    v.length ≤ c.width ∧ (c.most = none → v.length = c.width) ∧ c.width - (c.most.getD 0) ≤ v.length := by
  obtain ⟨k, h1, -, hk, -⟩ := part_filled hok hF i c hc
  rw [hv, Option.some.injEq] at h1
  rw [h1, length_take]
  exact ⟨by omega, fun hm => by rw [hm] at hk; simp at hk; omega, by omega⟩

theorem parts_fit_json (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (nums : List Num) (hj : JsonOk F nums)
    (hn : ∀ m ∈ nums, ∀ p, p < 20 → m.act p = true → 48 ≤ (f (m.off + p)).toNat ∧ (f (m.off + p)).toNat ≤ 57) :
    F.Fits (F.parts f g 0 0) := by
  obtain ⟨σ, hσ, hg, -, -⟩ := json_meaning hok hF nums hj hn
  refine fits_of_at _ _ (parts_count f g F 0 0) fun i c v hc hv => ?_
  have hlt : i < F.length := (List.getElem?_eq_some_iff.1 hc).1
  have hs : σ i = v := by rw [hσ i hlt, List.getD_eq_getElem?_getD, hv]; rfl
  obtain ⟨l1, l2, -⟩ := part_length hok hF i c v hc hv
  have mem : ∀ (F : Form) (n i : Nat) (c : Cell), F[i]? = some c →
      (∀ m any, c = .text m any → JsonText.Sym.hole .text (n + i) ∈ F.json n) ∧
        ∀ m any, c = .digits m any → JsonText.Sym.hole .digits (n + i) ∈ F.json n := by
    intro F
    induction F with
    | nil => intro n i c h; simp at h
    | cons d r ih =>
      intro n i c h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨fun m any e => by subst e; simp [Form.json], fun m any e => by subst e; simp [Form.json]⟩
      | succ i =>
        obtain ⟨i1, i2⟩ := ih (n + 1) i c (by simpa using h)
        have up : ∀ x, x ∈ Form.json r (n + 1) → x ∈ Form.json (d :: r) n := fun x hx => by
          cases d <;> simp [Form.json, hx]
        rw [show n + (i + 1) = n + 1 + i by omega]
        exact ⟨fun m any e => up _ (i1 m any e), fun m any e => up _ (i2 m any e)⟩
  obtain ⟨m1, m2⟩ := mem F 0 i c hc
  rw [Nat.zero_add] at m1 m2
  cases c with
  | lit c => exact lit_part hF.lit hc hv
  | text n any =>
    have hb : Body (σ i) := hg _ _ (m1 n any rfl)
    rw [hs] at hb
    refine ⟨hb, ?_⟩
    cases any with
    | true => exact l1
    | false => exact l2 rfl
  | digits n any =>
    have hb : Digits (σ i) := hg _ _ (m2 n any rfl)
    rw [hs] at hb
    refine ⟨hb, ?_⟩
    cases any with
    | true => exact l1
    | false => exact l2 rfl
  | raw n => exact absurd hc (hj.raw i n).1
  | cborText n => exact absurd hc (hj.raw i n).2

/-- A CBOR form has bytes and at most texts of hidden lengths. -/
def Form.Cbor (F : Form) : Prop := ∀ c ∈ F, match c with
  | .lit _ | .raw _ => True
  | .cborText n => 0 < n
  | _ => False

theorem parts_fit_cbor (hok : FormOk b64 h F start a shift) (hF : Filled h F f g L) (hc' : F.Cbor) : F.Fits (F.parts f g 0 0) := by
  refine fits_of_at _ _ (parts_count f g F 0 0) fun i c v hc hv => ?_
  obtain ⟨l1, l2, l3⟩ := part_length hok hF i c v hc hv
  have hm := hc' c (List.mem_of_getElem? hc)
  cases c with
  | lit c => exact lit_part hF.lit hc hv
  | raw n => exact l2 rfl
  | cborText n =>
    simp only at hm
    simp only [Cell.most, Option.getD_some, Cell.width] at l1 l3
    exact ⟨fun e => by rw [e] at l3; simp at l3; omega, l1⟩
  | text n any => exact hm.elim
  | digits n any => exact hm.elim

/-- **One text, one padded text.** -/
theorem padded_once {f' : Nat → UInt8} {g' : Nat → Nat} {L' : Nat} (hok : FormOk b64 h F start a shift) (ho : F.Once)
    (hF : Filled h F f g L) (hF' : Filled h F f' g' L') (hv : F.Fits (F.parts f g 0 0)) (hv' : F.Fits (F.parts f' g' 0 0))
    (e : filledText h F f g L = filledText h F f' g' L') : ∀ p, p < F.len → f p = f' p := by
  rw [filledText_parts hok hF, filledText_parts hok hF'] at e
  have hp := fits_once F _ _ ho hv hv' e
  intro p hlt
  obtain ⟨i, c, j, hc, rfl, hj⟩ := locate F p hlt
  obtain ⟨k, h1, h2, hk, -⟩ := part_filled hok hF i c hc
  obtain ⟨k', h1', h2', hk', -⟩ := part_filled hok hF' i c hc
  have hw : c.most.getD 0 ≤ c.width := by
    cases hm : c.most with
    | none => simp
    | some m => exact most_le c m hm
  rw [hp, h1', Option.some.injEq] at h1
  have hkk : k = k' := by
    have := congrArg List.length h1
    rw [length_take, length_take] at this; omega
  subst hkk
  by_cases hjk : j < k
  · rw [h2 j hjk, h2' j hjk]
  · have := congrArg (fun l => l.getD (j - k) 0) h1
    rw [take_getD _ _ _ (by omega), take_getD _ _ _ (by omega), show k + (j - k) = j by omega] at this
    exact this.symm

end

/-- What a verifier checks of the forms of a request, once: they are JSON or CBOR with cells in the right places, and the key and the salt
are inside them. -/
structure Readable (z : Size) (s : Stmt) : Prop where
  once : s.form.Once ∧ (s.items 0).form.Once
  json : z.b64 = true → JsonOk s.form [s.nums 0, s.nums 1, s.nums 2] ∧ ∀ i, i < itemCount → JsonOk (s.items i).form [(s.items i).num]
  cbor : z.b64 = false → s.form.Cbor ∧ (∀ (i : Nat) (c : Cell), s.form[i]? = some c → c.most = none) ∧
    ∀ i, i < itemCount → (s.items i).form.Cbor ∧ ∃ B, ItemForm (s.items i).form B
  key : s.xOff + 43 ≤ s.form.len ∧ s.yOff + 43 ≤ s.form.len
  salt : s.saltOff + 32 ≤ (s.items 0).form.len

theorem docs_fit {z : Size} {s : Stmt} (hok : StmtOk z s) (hr : Readable z s) {e x y : List UInt8} {o : Opening}
    (H : Holds z s e x y o) : s.form.Fits (s.form.parts o.doc o.gaps 0 0) ∧
      (s.items 0).form.Fits ((s.items 0).form.parts (o.item 0) (o.itemGaps 0) 0 0) := by
  have h0 := H.items 0 (by decide)
  cases hb : z.b64 with
  | true =>
    obtain ⟨j1, j2⟩ := hr.json hb
    refine ⟨parts_fit_json hok.form H.filled _ j1 fun m hm p hp ha => ?_, parts_fit_json hok.item0.form h0.filled _ (j2 0 (by decide)) fun m hm p hp ha => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact (H.nums 0 (by decide)).1 p hp ha
      · exact (H.nums 1 (by decide)).1 p hp ha
      · exact (H.nums 2 (by decide)).1 p hp ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact h0.num.1 p hp ha
  | false =>
    obtain ⟨c1, -, c2⟩ := hr.cbor hb
    exact ⟨parts_fit_cbor hok.form H.filled c1, parts_fit_cbor hok.item0.form h0.filled (c2 0 (by decide)).1⟩

theorem encode_inj (b64 : Bool) {x y : List UInt8} (h : encode b64 x = encode b64 y) : x = y := by
  cases b64 with
  | false => exact h
  | true => exact PanZk.Passkey.Delegation.base64url_inj x y h

/-- Two requests that ask of the document and the first claim in the same words. -/
structure SameForms (s s' : Stmt) : Prop where
  form : s.form = s'.form
  item : (s.items 0).form = (s'.items 0).form
  xOff : s.xOff = s'.xOff
  yOff : s.yOff = s'.yOff
  saltOff : s.saltOff = s'.saltOff

/-- **One credential, one secret.** Two openings, of any two requests with the same forms, of one document and one first claim have the
same blinding words, whatever else they show and wherever the prover put the fillers. -/
theorem blind_once {z : Size} {s s' : Stmt} (hok : StmtOk z s) (hr : Readable z s) (hok' : StmtOk z s') (hr' : Readable z s')
    (hs : SameForms s s') {e x y e' x' y' : List UInt8} {o o' : Opening} (H : Holds z s e x y o) (H' : Holds z s' e' x' y' o')
    (hdoc : o.text z s = o'.text z s') (hclaim : o.claim z s 0 = o'.claim z s' 0) : o.blind s x y = o'.blind s' x' y' := by
  obtain ⟨f1, f2⟩ := docs_fit hok hr H
  obtain ⟨g1, g2⟩ := docs_fit hok' hr' H'
  have h0 := (H.items 0 (by decide)).filled
  have h0' := (H'.items 0 (by decide)).filled
  have hF' := H'.filled
  unfold Opening.text at hdoc
  unfold Opening.claim at hclaim
  rw [← hs.form] at hdoc g1 hF'
  rw [← hs.item] at hclaim g2 h0'
  have pd := padded_once hok.form hr.once.1 H.filled hF' f1 g1 hdoc
  have pi := padded_once hok.item0.form hr.once.2 h0 h0' f2 g2 hclaim
  have hx : x = x' := by
    refine encode_inj z.b64 (H.hx.trans (Eq.trans (take_congr fun p hp => ?_) H'.hx.symm))
    rw [← hs.xOff]; refine pd _ ?_
    have := hr.key.1; cases hb : z.b64 <;> simp [hb] at hp <;> omega
  have hy : y = y' := by
    refine encode_inj z.b64 (H.hy.trans (Eq.trans (take_congr fun p hp => ?_) H'.hy.symm))
    rw [← hs.yOff]; refine pd _ ?_
    have := hr.key.2; cases hb : z.b64 <;> simp [hb] at hp <;> omega
  subst hx; subst hy
  unfold Opening.blind credBlind
  rw [wordsBE_congr (f := fun p => o.item 0 (s.saltOff + p)) (g := fun p => o'.item 0 (s'.saltOff + p)) fun p hp => by
    rw [← hs.saltOff]; exact pi _ (by have := hr.salt; omega)]

#assert_std_axioms fits_once padded_once blind_once

end PanZk.Passkey.StandardVc

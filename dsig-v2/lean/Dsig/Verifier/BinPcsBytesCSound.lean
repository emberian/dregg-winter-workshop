import Dsig.Verifier.BinPcsBytesC
import Dsig.Verifier.BinPcsCModel
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-! # The compiled parser of an opening's bytes reads what `decodeProof` decodes

`Dsig.Verifier.BinPcsBytesC` at its model (`Mt b`: the bytes `b`, the table a function of its slots)
against `BinPcsVerify.decodeProof (8 dw)`, `dw` the digests' words:

* `parse_iff`: the parser accepts (slot `0` is `1`) exactly when `decodeProof` returns a proof, for
  every byte string shorter than `2^64` bytes. `decodeProof` refuses a count above its limit, a list
  that does not fit in the bytes left and any byte after the proof, so the parser does.
* `parse_reads`: at accepted bytes the readers give the decoded proof's parts (`Reads`): `pwordAt` is
  `BinPcsCModel.pwordM`, and the element at `valAt`, the symbol at `baseAt` and the digest at
  `rootAt` and `sibAt` are the proof's, every place inside the bytes and `bad` exactly past
  what the proof holds.
* `decodeProof_inj`: two byte strings that decode to one proof are the same byte string.

The proof follows the bytes by word positions. `Hom b p w R` says that `decodeProof`'s parser `p`, on
`b` from word `w`, does what `R` says in positions; `proofR` is the whole proof in that form
(`decodeProof_eq`). A position of the compiled code represents an optional one of these (`Rp`), and
`bad` represents none.
-/

namespace Dsig.Verifier.BinPcsBytesCSound

set_option autoImplicit false

open Dsig.Spine.BinPcsVerify
open Dsig.Verifier.BinPcsBytesC
open Dsig.BinField Dsig.Piop CommRingOps

/-! ## The bytes by words -/

/-- Bytes `8 w .. 8 (w + n)`. -/
def sl (b : Bytes) (n w : Nat) : Bytes := (b.drop (8 * w)).take (8 * n)

/-- Word `w`, little-endian, what is past the end read as zero. -/
def W (b : Bytes) (w : Nat) : Nat := leNat (sl b 1 w)

/-- The element at words `w .. w + 5`. -/
def extW (b : Bytes) (w : Nat) : E := extOf (sl b 5 w)

/-- The symbol at word `w`. -/
def gfW (b : Bytes) (w : Nat) : GF2_64 := gfOf (sl b 1 w)

theorem leNat_lt : ∀ bs : Bytes, leNat bs < 256 ^ bs.length
  | [] => by simp [leNat]
  | b :: bs => by
    have := leNat_lt bs
    have hb := b.toNat_lt
    show b.toNat + 256 * leNat bs < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ]; omega

theorem W_lt (b : Bytes) (w : Nat) : W b w < 2 ^ 64 := by
  refine Nat.lt_of_lt_of_le (leNat_lt _) ?_
  have : (sl b 1 w).length ≤ 8 := by simp only [sl, List.length_take]; omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)

/-- `R` is what the parser `p` does on `b` from word `w`: the value and the position after it. -/
def Hom {α : Type} (b : Bytes) (p : Dec α) (w : Nat) (R : Option (α × Nat)) : Prop :=
  p (b.drop (8 * w)) = R.map (fun x => (x.1, b.drop (8 * x.2))) ∧ ∀ x, R = some x → 8 * x.2 ≤ b.length

theorem hom_ret {α : Type} (b : Bytes) (a : α) (w : Nat) (hw : 8 * w ≤ b.length) :
    Hom b (Dec.ret a) w (some (a, w)) :=
  ⟨rfl, fun x h => by cases h; exact hw⟩

theorem hom_bnd {α β : Type} {b : Bytes} {p : Dec α} {f : α → Dec β} {w : Nat} {R : Option (α × Nat)}
    {S : α × Nat → Option (β × Nat)} (h : Hom b p w R)
    (hf : ∀ x, R = some x → 8 * x.2 ≤ b.length → Hom b (f x.1) x.2 (S x)) :
    Hom b (Dec.bnd p f) w (R.bind S) := by
  obtain ⟨h1, h2⟩ := h
  cases R with
  | none => exact ⟨by simp [Dec.bnd, h1], by simp⟩
  | some x =>
    obtain ⟨g1, g2⟩ := hf x rfl (h2 x rfl)
    exact ⟨by simpa [Dec.bnd, h1] using g1, by simpa using g2⟩

theorem hom_fmap {α β : Type} {b : Bytes} {p : Dec α} {f : α → β} {w : Nat} {R : Option (α × Nat)}
    (h : Hom b p w R) : Hom b (Dec.fmap f p) w (R.bind fun x => some (f x.1, x.2)) :=
  hom_bnd h fun x _ hx => hom_ret b (f x.1) x.2 hx

/-- `p` reads `n` words, wherever they are, as `f` of their position. -/
def Fix {α : Type} (b : Bytes) (p : Dec α) (n : Nat) (f : Nat → α) : Prop :=
  ∀ w, 8 * w ≤ b.length → Hom b p w (if 8 * (w + n) ≤ b.length then some (f w, w + n) else none)

theorem fix_take (b : Bytes) (n : Nat) : Fix b (Dec.take (8 * n)) n (sl b n) := by
  intro w hw
  have hl : ((b.drop (8 * w)).take (8 * n)).length = min (8 * n) (b.length - 8 * w) := by simp
  by_cases h : 8 * (w + n) ≤ b.length
  · rw [ite_eq_left h]
    refine ⟨?_, fun x hx => by cases hx; exact h⟩
    simp only [Dec.take, hl]
    rw [ite_eq_left (by omega), List.drop_drop]
    simp [sl, Nat.mul_add]
  · rw [ite_eq_right h]
    refine ⟨?_, fun x hx => by cases hx⟩
    simp only [Dec.take, hl]
    rw [ite_eq_right (by omega)]; rfl

theorem fix_fmap {α β : Type} {b : Bytes} {p : Dec α} {n : Nat} {f : Nat → α} (g : α → β) (h : Fix b p n f) :
    Fix b (Dec.fmap g p) n (fun w => g (f w)) := by
  intro w hw
  have := hom_fmap (f := g) (h w hw)
  by_cases c : 8 * (w + n) ≤ b.length
  · rw [ite_eq_left c] at this ⊢; exact this
  · rw [ite_eq_right c] at this ⊢; exact this

theorem fix_ext (b : Bytes) : Fix b Dec.ext 5 (extW b) := fix_fmap extOf (fix_take b 5)
theorem fix_gf (b : Bytes) : Fix b Dec.gf 1 (gfW b) := fix_fmap gfOf (fix_take b 1)
theorem fix_word (b : Bytes) : Fix b Dec.word 1 (W b) := fix_fmap leNat (fix_take b 1)

theorem fix_pair (b : Bytes) : Fix b Dec.pair 10 (fun w => (extW b w, extW b (w + 5))) := by
  intro w hw
  have h := hom_bnd (f := fun a => Dec.fmap (a, ·) Dec.ext) (fix_ext b w hw)
    (fun x _ hx => fix_fmap (x.1, ·) (fix_ext b) x.2 hx)
  by_cases c : 8 * (w + 10) ≤ b.length
  · rw [ite_eq_left (by omega)] at h
    simp only [Option.bind_some, Nat.add_assoc] at h
    rw [ite_eq_left (by omega)] at h
    rwa [ite_eq_left c]
  · rw [ite_eq_right c]
    by_cases c' : 8 * (w + 5) ≤ b.length
    · rw [ite_eq_left c'] at h
      simp only [Option.bind_some, Nat.add_assoc] at h
      rwa [ite_eq_right (by omega)] at h
    · rwa [ite_eq_right c'] at h

/-- `m` items of `n` words from `w`. -/
def items {α : Type} (f : Nat → α) (n m w : Nat) : List α := (List.range m).map fun i => f (w + n * i)

theorem items_succ {α : Type} (f : Nat → α) (n m w : Nat) : items f n (m + 1) w = f w :: items f n m (w + n) := by
  simp only [items, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congr (congrArg _ (by simp)) (List.map_congr_left fun i _ => ?_)
  show f (w + n * (i + 1)) = _
  rw [Nat.mul_add, Nat.mul_one]; congr 1; omega

theorem items_length {α : Type} (f : Nat → α) (n m w : Nat) : (items f n m w).length = m := by simp [items]

theorem items_get? {α : Type} (f : Nat → α) (n m w i : Nat) :
    (items f n m w)[i]? = if i < m then some (f (w + n * i)) else none := by
  by_cases h : i < m <;> simp [items, h]

theorem fix_many {α : Type} {b : Bytes} {p : Dec α} {n : Nat} {f : Nat → α} (h : Fix b p n f) :
    ∀ m, Fix b (Dec.many p m) (n * m) (items f n m)
  | 0 => fun w hw => by
    rw [ite_eq_left (by simpa using hw)]; exact hom_ret b [] w hw
  | m + 1 => fun w hw => by
    have g := hom_bnd (f := fun a => Dec.fmap (a :: ·) (Dec.many p m)) (h w hw)
      (fun x _ hx => fix_fmap (x.1 :: ·) (fix_many h m) x.2 hx)
    have e : w + n + n * m = w + n * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    by_cases c : 8 * (w + n * (m + 1)) ≤ b.length
    · rw [ite_eq_left (by omega)] at g
      simp only [Option.bind_some] at g
      rw [e, ite_eq_left c] at g
      rwa [ite_eq_left c, items_succ]
    · rw [ite_eq_right c]
      by_cases c' : 8 * (w + n) ≤ b.length
      · rw [ite_eq_left c'] at g
        simp only [Option.bind_some] at g
        rwa [e, ite_eq_right c] at g
      · rwa [ite_eq_right c'] at g

/-! ## Counts and lists -/

/-- The list whose count is word `w` is taken: the count is there, at most `lim`, and that many items of
`n` words fit. -/
def Fits (b : Bytes) (lim n w : Nat) : Prop :=
  8 * (w + 1) ≤ b.length ∧ W b w ≤ lim ∧ W b w ≤ (b.length - 8 * (w + 1)) / (8 * n)

instance (b : Bytes) (lim n w : Nat) : Decidable (Fits b lim n w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Fits.room {b : Bytes} {lim n w : Nat} (h : Fits b lim n w) : 8 * (w + 1 + n * W b w) ≤ b.length := by
  obtain ⟨h1, -, h3⟩ := h
  have := Nat.mul_le_mul_left (8 * n) h3
  have := Nat.mul_div_le (b.length - 8 * (w + 1)) (8 * n)
  have e : 8 * n * W b w = 8 * (n * W b w) := Nat.mul_assoc _ _ _
  omega

theorem hom_count (b : Bytes) (lim n w : Nat) (hn : 1 ≤ n) (hw : 8 * w ≤ b.length) :
    Hom b (Dec.count lim (8 * n)) w (if Fits b lim n w then some (W b w, w + 1) else none) := by
  obtain ⟨h1, h2⟩ := fix_take b 1 w hw
  unfold Dec.count
  by_cases c : 8 * (w + 1) ≤ b.length
  · rw [ite_eq_left c] at h1
    have hlen : (b.drop (8 * (w + 1))).length = b.length - 8 * (w + 1) := List.length_drop
    refine ⟨?_, fun x hx => ?_⟩
    · show (match Dec.take (8 * 1) (b.drop (8 * w)) with | some (b, s) => _ | none => none) = _
      rw [h1]
      show (if leNat (sl b 1 w) ≤ lim ∧ leNat (sl b 1 w) ≤ (b.drop (8 * (w + 1))).length / max (8 * n) 1 then _ else _) = _
      rw [hlen, Nat.max_eq_left (by omega)]
      by_cases f : Fits b lim n w
      · rw [ite_eq_left f]; exact ite_eq_left f.2
      · rw [ite_eq_right f]; exact ite_eq_right fun g => f ⟨c, g⟩
    · split at hx
      · cases hx; exact c
      · cases hx
  · rw [ite_eq_right c] at h1
    rw [ite_eq_right fun f => c f.1]
    refine ⟨?_, fun x hx => by cases hx⟩
    show (match Dec.take (8 * 1) (b.drop (8 * w)) with | some (b, s) => _ | none => none) = _
    rw [h1]; rfl

/-- The items of the list whose count is word `w`. -/
def lst {α : Type} (b : Bytes) (f : Nat → α) (n w : Nat) : List α := items f n (W b w) (w + 1)

/-- That list, when it is taken, and the position after it. -/
def vecR {α : Type} (b : Bytes) (lim n : Nat) (f : Nat → α) (w : Nat) : Option (List α × Nat) :=
  if Fits b lim n w then some (lst b f n w, w + 1 + n * W b w) else none

theorem hom_vec {α : Type} {b : Bytes} {p : Dec α} {n : Nat} {f : Nat → α} (h : Fix b p n f) (hn : 1 ≤ n)
    (lim w : Nat) (hw : 8 * w ≤ b.length) : Hom b (Dec.vec lim (8 * n) p) w (vecR b lim n f w) := by
  have g := hom_bnd (f := Dec.many p) (hom_count b lim n w hn hw) (fun x _ hx => fix_many h x.1 x.2 hx)
  unfold vecR Dec.vec
  by_cases c : Fits b lim n w
  · rw [ite_eq_left c] at g
    simp only [Option.bind_some] at g
    rw [ite_eq_left c.room] at g
    rwa [ite_eq_left c]
  · rw [ite_eq_right c] at g ⊢; exact g

/-- `n` things one after another, `R` the thing at a position. -/
def manyR {α : Type} (R : Nat → Option (α × Nat)) : Nat → Nat → Option (List α × Nat)
  | 0, w => some ([], w)
  | n + 1, w => (R w).bind fun x => (manyR R n x.2).bind fun l => some (x.1 :: l.1, l.2)

theorem hom_many {α : Type} {b : Bytes} {p : Dec α} {R : Nat → Option (α × Nat)}
    (h : ∀ w, 8 * w ≤ b.length → Hom b p w (R w)) :
    ∀ n w, 8 * w ≤ b.length → Hom b (Dec.many p n) w (manyR R n w)
  | 0, w, hw => hom_ret b [] w hw
  | n + 1, w, hw => hom_bnd (h w hw) fun x _ hx => hom_fmap (hom_many h n x.2 hx)

/-- The things of a list with lengths of their own, each at least `n` words, `R` the thing at a position. -/
def listR {α : Type} (b : Bytes) (lim n : Nat) (R : Nat → Option (α × Nat)) (w : Nat) : Option (List α × Nat) :=
  if Fits b lim n w then manyR R (W b w) (w + 1) else none

theorem hom_list {α : Type} {b : Bytes} {p : Dec α} {R : Nat → Option (α × Nat)}
    (h : ∀ w, 8 * w ≤ b.length → Hom b p w (R w)) (lim n w : Nat) (hn : 1 ≤ n) (hw : 8 * w ≤ b.length) :
    Hom b (Dec.vec lim (8 * n) p) w (listR b lim n R w) := by
  have g := hom_bnd (f := Dec.many p) (hom_count b lim n w hn hw) (fun x _ hx => hom_many h x.1 x.2 hx)
  unfold listR Dec.vec
  by_cases c : Fits b lim n w
  · rw [ite_eq_left c] at g ⊢; exact g
  · rw [ite_eq_right c] at g ⊢; exact g

/-! ## The proof by positions -/

/-- The opening at `w`, its digests `dw` words. -/
def openR (b : Bytes) (dw w : Nat) : Option (Opening × Nat) :=
  (vecR b (2 ^ 20) 1 (gfW b) w).bind fun x => (vecR b (2 ^ 20) 5 (extW b) x.2).bind fun y =>
    (vecR b (2 ^ 20) dw (sl b dw) y.2).bind fun z => some (⟨x.1, y.1, z.1⟩, z.2)

/-- The canopy at `w`. -/
def canR (b : Bytes) (dw w : Nat) : Option (List Bytes × Nat) :=
  if W b w = 0 then none else vecR b (2 ^ 20) dw (sl b dw) w

theorem hom_open (b : Bytes) (dw w : Nat) (hd : 1 ≤ dw) (hw : 8 * w ≤ b.length) :
    Hom b (Dec.opening (8 * dw)) w (openR b dw w) :=
  hom_bnd (hom_vec (fix_gf b) (by decide) _ w hw) fun x _ hx =>
    hom_bnd (hom_vec (fix_ext b) (by decide) _ x.2 hx) fun _ _ hy =>
      hom_fmap (hom_vec (fix_take b dw) hd _ _ hy)

theorem hom_can (b : Bytes) (dw w : Nat) (hd : 1 ≤ dw) (hw : 8 * w ≤ b.length) :
    Hom b (Dec.canopy (8 * dw)) w (canR b dw w) := by
  have g := hom_bnd (f := fun n => if n = 0 then fun _ => none else Dec.many (Dec.take (8 * dw)) n)
    (S := fun x => if x.1 = 0 then none else
      if 8 * (x.2 + dw * x.1) ≤ b.length then some (items (sl b dw) dw x.1 x.2, x.2 + dw * x.1) else none)
    (hom_count b (2 ^ 20) dw w hd hw) (fun x _ hx => by
      by_cases h0 : x.1 = 0
      · simp only [h0, ite_true]; exact ⟨rfl, fun _ h => by cases h⟩
      · simp only [h0, ite_false]; exact fix_many (fix_take b dw) x.1 x.2 hx)
  unfold canR vecR
  by_cases c : Fits b (2 ^ 20) dw w
  · rw [ite_eq_left c] at g
    simp only [Option.bind_some] at g
    by_cases h0 : W b w = 0
    · rw [ite_eq_left h0] at g ⊢; exact g
    · rw [ite_eq_right h0, ite_eq_left c.room] at g
      rw [ite_eq_right h0, ite_eq_left c]; exact g
  · rw [ite_eq_right c] at g ⊢
    split <;> exact g

/-- The nonce at `w`. -/
def nonceR (b : Bytes) (w : Nat) : Option (Nat × Nat) := if 8 * (w + 1) ≤ b.length then some (W b w, w + 1) else none

/-- The whole proof, from word `0`. -/
def proofR (b : Bytes) (dw : Nat) : Option (Proof × Nat) :=
  (vecR b 1024 320 (items (extW b) 5 64) 0).bind fun l =>
  (vecR b 64 10 (fun w => (extW b w, extW b (w + 5))) l.2).bind fun s =>
  (vecR b 64 10 (fun w => (extW b w, extW b (w + 5))) s.2).bind fun f =>
  (vecR b 64 dw (sl b dw) f.2).bind fun r =>
  (vecR b 4097 5 (extW b) r.2).bind fun c =>
  (listR b 64 3 (openR b dw) c.2).bind fun o =>
  (nonceR b o.2).bind fun n =>
  (listR b 64 (1 + dw) (canR b dw) n.2).bind fun k =>
  some (⟨l.1, s.1, f.1, r.1, c.1, o.1, n.1, k.1⟩, k.2)

/-- `decodeProof (8 dw)` before it asks that nothing is left. -/
def body (dw : Nat) : Dec Proof :=
  Dec.bnd (Dec.vec 1024 (8 * 320) (Dec.many Dec.ext 64)) fun lanes =>
  Dec.bnd (Dec.vec 64 (8 * 10) Dec.pair) fun sumcheck =>
  Dec.bnd (Dec.vec 64 (8 * 10) Dec.pair) fun terms =>
  Dec.bnd (Dec.vec 64 (8 * dw) (Dec.take (8 * dw))) fun roots =>
  Dec.bnd (Dec.vec 4097 (8 * 5) Dec.ext) fun final =>
  Dec.bnd (Dec.vec 64 (8 * 3) (Dec.opening (8 * dw))) fun openings =>
  Dec.bnd Dec.word fun nonce =>
  Dec.fmap (⟨lanes, sumcheck, terms, roots, final, openings, nonce, ·⟩) (Dec.vec 64 (8 * (1 + dw)) (Dec.canopy (8 * dw)))

theorem decodeProof_body (b : Bytes) (dw : Nat) :
    decodeProof (8 * dw) b = match body dw b with | some (pf, []) => some pf | _ => none := by
  unfold body
  rw [Nat.mul_add]
  rfl

theorem hom_body (b : Bytes) (dw : Nat) (hd : 1 ≤ dw) : Hom b (body dw) 0 (proofR b dw) :=
  hom_bnd (hom_vec (fix_many (fix_ext b) 64) (by decide) 1024 0 (Nat.zero_le _)) fun l _ hl =>
  hom_bnd (hom_vec (fix_pair b) (by decide) 64 _ hl) fun s _ hs =>
  hom_bnd (hom_vec (fix_pair b) (by decide) 64 _ hs) fun f _ hf =>
  hom_bnd (hom_vec (fix_take b dw) hd 64 _ hf) fun r _ hr =>
  hom_bnd (hom_vec (fix_ext b) (by decide) 4097 _ hr) fun c _ hc =>
  hom_bnd (hom_list (fun w hw => hom_open b dw w hd hw) 64 3 _ (by decide) hc) fun o _ ho =>
  hom_bnd (fix_word b _ ho) fun n _ hn =>
  hom_fmap (f := fun k => (⟨l.1, s.1, f.1, r.1, c.1, o.1, n.1, k⟩ : Proof))
    (hom_list (fun w hw => hom_can b dw w hd hw) 64 (1 + dw) _ (by omega) hn)

theorem decodeProof_eq (b : Bytes) (dw : Nat) (hd : 1 ≤ dw) :
    decodeProof (8 * dw) b = (proofR b dw).bind fun x => if 8 * x.2 = b.length then some x.1 else none := by
  obtain ⟨h1, h2⟩ := hom_body b dw hd
  rw [Nat.mul_zero, List.drop_zero] at h1
  rw [decodeProof_body, h1]
  cases e : proofR b dw with
  | none => rfl
  | some x =>
    have hx := h2 x e
    simp only [Option.map_some, Option.bind_some]
    by_cases c : 8 * x.2 = b.length
    · rw [ite_eq_left c, c, List.drop_length]
    · rw [ite_eq_right c]
      cases d : b.drop (8 * x.2) with
      | nil => exact absurd (List.drop_eq_nil_iff.1 d) (by omega)
      | cons _ _ => rfl

/-! ## The model -/

/-- The tokens of an evaluation on the bytes `b`: the table. -/
def Mt (_ : Bytes) : Type := UInt64 → UInt64

/-- **The model instance**: the bytes `b`, a table of a word a slot. -/
instance model (b : Bytes) : Ops (Mt b) where
  len := UInt64.ofNat b.length
  word w := UInt64.ofNat (W b w.toNat)
  out t s v := fun x => if x = s then v else t x
  tab t s := t s

theorem word_toNat (b : Bytes) (w : UInt64) : (Ops.word (Mt b) w).toNat = W b w.toNat :=
  UInt64.toNat_ofNat_of_lt' (W_lt b _)

/-- Slot `x` after a write to slot `s`. -/
theorem out_at {b : Bytes} (t : Mt b) (s v x : UInt64) :
    Ops.tab (Ops.out t s v) x = if x = s then v else Ops.tab t x := rfl

theorem bad_toNat : bad.toNat = 2 ^ 64 - 1 := rfl

section run

variable {b : Bytes} {N : Nat} (hN : b.length = 8 * N) (hb : b.length < 2 ^ 64)

/-- The words of `b`, as the code computes them. -/
local notation "L" => UInt64.ofNat N

include hN hb

theorem L_toNat : (L).toNat = N := UInt64.toNat_ofNat_of_lt' (show N < 2 ^ 64 by omega)

theorem fits_eq (lim n w : UInt64) :
    fits (Mt b) L lim n w = decide (Fits b lim.toNat n.toNat w.toNat) := by
  have hl := L_toNat hN hb
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold fits Fits
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, word_toNat, UInt64.toNat_div, hl]
  by_cases h : w.toNat < N
  · have h1 : (L - w).toNat = N - w.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hl]
    have h2 : (L - w - 1).toNat = N - w.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1]; simp; omega)), h1]; rfl
    have h3 : (b.length - 8 * (w.toNat + 1)) / (8 * n.toNat) = (N - w.toNat - 1) / n.toNat := by
      rw [show b.length - 8 * (w.toNat + 1) = 8 * (N - w.toNat - 1) by omega, Nat.mul_div_mul_left _ _ (by decide)]
    rw [h2, h3]
    constructor
    · rintro ⟨⟨-, g⟩, g'⟩; exact ⟨by omega, g, g'⟩
    · rintro ⟨-, g, g'⟩; exact ⟨⟨h, g⟩, g'⟩
  · constructor
    · rintro ⟨⟨g, -⟩, -⟩; exact absurd g h
    · rintro ⟨g, -⟩; exact absurd g (by omega)

theorem not_fits_bad (lim n : Nat) : ¬ Fits b lim n (bad).toNat := fun h => by
  have := h.1; rw [bad_toNat] at this; omega

/-- The position after a list that is taken. -/
theorem step_fits {lim n w : UInt64} (h : Fits b lim.toNat n.toNat w.toNat) :
    (step (Mt b) L lim n w).toNat = w.toNat + 1 + n.toNat * W b w.toNat ∧
      w.toNat + 1 + n.toNat * W b w.toNat ≤ N := by
  have hr := h.room
  refine ⟨?_, by omega⟩
  unfold step
  rw [fits_eq hN hb, ite_eq_left (by simpa using h), UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
    word_toNat, Nat.mul_comm (W b _)]
  have : (1 : UInt64).toNat = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (a := n.toNat * _) (by omega), Nat.mod_eq_of_lt (a := w.toNat + 1) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem step_not {lim n w : UInt64} (h : ¬ Fits b lim.toNat n.toNat w.toNat) :
    step (Mt b) L lim n w = bad := by
  unfold step
  rw [fits_eq hN hb, ite_eq_right (by simpa using h)]

theorem enter_fits {lim n w : UInt64} (h : Fits b lim.toNat n.toNat w.toNat) :
    (enter (Mt b) L lim n w).toNat = w.toNat + 1 ∧ count (Mt b) L lim n w = Ops.word (Mt b) w := by
  have hr := h.1
  unfold enter count
  rw [fits_eq hN hb, ite_eq_left (by simpa using h), ite_eq_left (by simpa using h), UInt64.toNat_add]
  exact ⟨Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega), rfl⟩

theorem enter_not {lim n w : UInt64} (h : ¬ Fits b lim.toNat n.toNat w.toNat) :
    enter (Mt b) L lim n w = bad ∧ count (Mt b) L lim n w = 0 := by
  unfold enter count
  rw [fits_eq hN hb, ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
  exact ⟨rfl, rfl⟩

theorem step_bad (lim n : UInt64) : step (Mt b) L lim n bad = bad :=
  step_not hN hb (not_fits_bad hN hb _ _)

/-- `u` is the position `o` says, and `bad` when it says none. -/
def Rp (N : Nat) (u : UInt64) : Option Nat → Prop
  | none => u = bad
  | some e => u.toNat = e ∧ e ≤ N

omit hN hb in
theorem Rp.next {α β : Type} {u : UInt64} {R : Option (α × Nat)} {S : α × Nat → Option (β × Nat)} (g : UInt64 → UInt64)
    (h : Rp N u (R.map Prod.snd)) (hbad : g bad = bad)
    (hs : ∀ x, u.toNat = x.2 → x.2 ≤ N → Rp N (g u) ((S x).map Prod.snd)) : Rp N (g u) ((R.bind S).map Prod.snd) := by
  cases R with
  | none => have hu : u = bad := h; subst hu; exact hbad
  | some x => exact hs x h.1 h.2

theorem step_rp {α : Type} {lim n w : UInt64} (f : Nat → α) :
    Rp N (step (Mt b) L lim n w) ((vecR b lim.toNat n.toNat f w.toNat).map Prod.snd) := by
  unfold vecR
  by_cases h : Fits b lim.toNat n.toNat w.toNat
  · rw [ite_eq_left h]; exact step_fits hN hb h
  · rw [ite_eq_right h]; exact step_not hN hb h

/-- The position after `n` openings from `w`. -/
def openPos (b : Bytes) (N : Nat) (dw : UInt64) : Nat → UInt64 → UInt64
  | 0, w => w
  | n + 1, w => openPos b N dw n (step (Mt b) (UInt64.ofNat N) 0x100000 dw
      (step (Mt b) (UInt64.ofNat N) 0x100000 5 (step (Mt b) (UInt64.ofNat N) 0x100000 1 w)))

/-- The position after `n` canopies from `w`. -/
def canPos (b : Bytes) (N : Nat) (dw : UInt64) : Nat → UInt64 → UInt64
  | 0, w => w
  | n + 1, w => canPos b N dw n (if Ops.word (Mt b) w = 0 then bad else step (Mt b) (UInt64.ofNat N) 0x100000 dw w)

variable {dw : UInt64}

theorem open_bad : ∀ n, openPos b N dw n bad = bad
  | 0 => rfl
  | n + 1 => by
    unfold openPos
    rw [step_bad hN hb, step_bad hN hb, step_bad hN hb]
    exact open_bad n

theorem can_bad : ∀ n, canPos b N dw n bad = bad
  | 0 => rfl
  | n + 1 => by
    unfold canPos
    rw [step_bad hN hb, ite_self]
    exact can_bad n

theorem open1_rp (w : UInt64) :
    Rp N (step (Mt b) L 0x100000 dw (step (Mt b) L 0x100000 5 (step (Mt b) L 0x100000 1 w)))
      ((openR b dw.toNat w.toNat).map Prod.snd) := by
  unfold openR
  refine Rp.next (fun x => step (Mt b) L 0x100000 dw (step (Mt b) L 0x100000 5 x))
    (step_rp hN hb _) ?_ fun x hx _ => ?_
  · show step (Mt b) L _ dw (step (Mt b) L _ 5 bad) = bad
    rw [step_bad hN hb, step_bad hN hb]
  refine Rp.next (fun y => step (Mt b) L 0x100000 dw y) (hx ▸ step_rp hN hb _) (step_bad hN hb _ _)
    fun y hy _ => ?_
  refine Rp.next id (hy ▸ step_rp hN hb _) rfl fun z hz hz' => ⟨hz, hz'⟩

theorem open_rp : ∀ (n : Nat) (w : UInt64), w.toNat ≤ N →
    Rp N (openPos b N dw n w) ((manyR (openR b dw.toNat) n w.toNat).map Prod.snd)
  | 0, w, hw => ⟨rfl, hw⟩
  | n + 1, w, _ => by
    unfold openPos manyR
    refine Rp.next (openPos b N dw n) (open1_rp hN hb w) (open_bad hN hb n) fun x hx hx' => ?_
    refine Rp.next id (hx ▸ open_rp n _ (by omega)) rfl fun z hz hz' => ⟨hz, hz'⟩

theorem can_rp : ∀ (n : Nat) (w : UInt64), w.toNat ≤ N →
    Rp N (canPos b N dw n w) ((manyR (canR b dw.toNat) n w.toNat).map Prod.snd)
  | 0, w, hw => ⟨rfl, hw⟩
  | n + 1, w, _ => by
    unfold canPos manyR
    refine Rp.next (canPos b N dw n) ?_ (can_bad hN hb n) fun x hx hx' => ?_
    · unfold canR
      have h0 : Ops.word (Mt b) w = 0 ↔ W b w.toNat = 0 := by
        rw [← UInt64.toNat_inj, word_toNat]; rfl
      by_cases h : W b w.toNat = 0
      · rw [ite_eq_left h, ite_eq_left (h0.2 h)]; rfl
      · rw [ite_eq_right h, ite_eq_right fun g => h (h0.1 g)]; exact step_rp hN hb _
    · refine Rp.next id (hx ▸ can_rp n _ (by omega)) rfl fun z hz hz' => ⟨hz, hz'⟩

omit hN hb in
theorem canopies_eq (L' : UInt64) (hL : L' = UInt64.ofNat N) :
    ∀ (k : Nat) (n w : UInt64), n.toNat = k → canopies (Mt b) L' dw n w = canPos b N dw k w := by
  subst hL
  intro k
  induction k with
  | zero =>
    intro n w hn
    unfold canopies canPos
    rw [dite_eq_left (UInt64.toNat_inj.1 hn)]
  | succ k ih =>
    intro n w hn
    have h0 : ¬ n = 0 := fun e => by subst e; cases hn
    unfold canopies canPos
    rw [dite_eq_right h0]
    exact ih _ _ (by have := sub_one_lt h0; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hn]; rfl)

/-- The list `l` is at `u`: `u` is the place of a count that is taken, and `l` its items. -/
def Lies {α : Type} (b : Bytes) (n : Nat) (f : Nat → α) (u : UInt64) (l : List α) : Prop :=
  8 * (u.toNat + 1 + n * W b u.toNat) ≤ b.length ∧ l = lst b f n u.toNat

omit hN hb in
theorem vecR_some {α : Type} {lim n : Nat} {f : Nat → α} {u : UInt64} {x : List α × Nat} (h : vecR b lim n f u.toNat = some x) :
    Fits b lim n u.toNat ∧ Lies b n f u x.1 := by
  unfold vecR at h
  split at h
  · rename_i g; cases h; exact ⟨g, g.room, rfl⟩
  · cases h

omit hN hb in
theorem manyR_length {α : Type} {R : Nat → Option (α × Nat)} :
    ∀ {n w : Nat} {x : List α × Nat}, manyR R n w = some x → x.1.length = n
  | 0, _, _, h => by cases h; rfl
  | n + 1, w, x, h => by
    unfold manyR at h
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    show z.1.length + 1 = n + 1
    rw [manyR_length hz]

omit hN hb in
theorem slot_ne {x y : UInt64} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (e ▸ rfl)

omit hN hb in
theorem slot_toNat {s : UInt64} (c : UInt64) (hs : s.toNat < 64) (hc : c.toNat ≤ 10) : (c + 3 * s).toNat = c.toNat + 3 * s.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  have : (3 : UInt64).toNat = 3 := rfl
  rw [this]; omega

/-- What `openings` writes: the position after the openings to slot `6`, nothing to a slot it does not
name, and, when the openings are there, each one's places. -/
theorem openings_spec : ∀ (k : Nat) (n s w : UInt64) (t : Mt b), n.toNat = k → s.toNat + k ≤ 64 →
    Ops.tab (openings L dw n s w t) 6 = openPos b N dw k w ∧
    (∀ x : UInt64, x.toNat < 8 + 3 * s.toNat → x.toNat ≠ 6 → Ops.tab (openings L dw n s w t) x = Ops.tab t x) ∧
    (∀ os, w.toNat ≤ N → manyR (openR b dw.toNat) k w.toNat = some os → ∀ j, j < k → ∃ o, os.1[j]? = some o ∧
      ∀ x : UInt64, (x.toNat = 8 + 3 * (s.toNat + j) → Lies b 1 (gfW b) (Ops.tab (openings L dw n s w t) x) o.base) ∧
        (x.toNat = 9 + 3 * (s.toNat + j) → Lies b 5 (extW b) (Ops.tab (openings L dw n s w t) x) o.ext) ∧
        (x.toNat = 10 + 3 * (s.toNat + j) → Lies b dw.toNat (sl b dw.toNat) (Ops.tab (openings L dw n s w t) x) o.sibs)) := by
  intro k
  induction k with
  | zero =>
    intro n s w t hn hs
    unfold openings
    rw [dite_eq_left (UInt64.toNat_inj.1 hn)]
    refine ⟨rfl, fun x _ h6 => ?_, fun _ _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [out_at, ite_eq_right (slot_ne h6)]
  | succ k ih =>
    intro n s w t hn hs
    have h0 : ¬ n = 0 := fun e => by subst e; cases hn
    have hn1 : (n - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hn]; rfl
    have hs1 : (s + 1).toNat = s.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; omega
    have e8 := slot_toNat (s := s) 8 (by omega) (by decide)
    have e9 := slot_toNat (s := s) 9 (by omega) (by decide)
    have e10 := slot_toNat (s := s) 10 (by omega) (by decide)
    simp only [UInt64.reduceToNat] at e8 e9 e10
    unfold openings
    rw [dite_eq_right h0]
    dsimp only
    generalize ht : (Ops.out (Ops.out (Ops.out t (8 + 3 * s) w) (9 + 3 * s) (step (Mt b) L 0x100000 1 w))
      (10 + 3 * s) (step (Mt b) L 0x100000 5 (step (Mt b) L 0x100000 1 w)) : Mt b) = t'
    have hx : ∀ x : UInt64, Ops.tab t' x = if x = 10 + 3 * s then step (Mt b) L 0x100000 5 (step (Mt b) L 0x100000 1 w)
        else if x = 9 + 3 * s then step (Mt b) L 0x100000 1 w else if x = 8 + 3 * s then w else Ops.tab t x := by
      intro x; rw [← ht]; rfl
    obtain ⟨i1, i2, i3⟩ := ih (n - 1) (s + 1) (step (Mt b) L 0x100000 dw
      (step (Mt b) L 0x100000 5 (step (Mt b) L 0x100000 1 w))) t' hn1 (by omega)
    refine ⟨i1, fun x h1 h6 => ?_, fun os hw hos j hj => ?_⟩
    · rw [i2 x (by omega) h6, hx, ite_eq_right (slot_ne (by omega)), ite_eq_right (slot_ne (by omega)),
        ite_eq_right (slot_ne (by omega))]
    · unfold manyR at hos
      obtain ⟨y, hy, hos⟩ := Option.bind_eq_some_iff.1 hos
      obtain ⟨z, hz, hos⟩ := Option.bind_eq_some_iff.1 hos
      cases hos
      have hp := open1_rp (dw := dw) hN hb w
      rw [hy] at hp
      obtain ⟨hp1, hp2⟩ : _ = y.2 ∧ y.2 ≤ N := hp
      cases j with
      | succ j =>
        obtain ⟨o, ho, hl⟩ := i3 z (by omega) (by rw [hp1]; exact hz) j (by omega)
        refine ⟨o, by simpa using ho, fun x => ?_⟩
        obtain ⟨a1, a2, a3⟩ := hl x
        rw [hs1] at a1 a2 a3
        exact ⟨fun h => a1 (by omega), fun h => a2 (by omega), fun h => a3 (by omega)⟩
      | zero =>
        unfold openR at hy
        obtain ⟨l1, g1, hy⟩ := Option.bind_eq_some_iff.1 hy
        obtain ⟨l2, g2, hy⟩ := Option.bind_eq_some_iff.1 hy
        obtain ⟨l3, g3, hy⟩ := Option.bind_eq_some_iff.1 hy
        cases hy
        have q1 := step_rp (lim := 0x100000) (n := 1) (w := w) hN hb (gfW b)
        rw [show vecR b (0x100000 : UInt64).toNat (1 : UInt64).toNat (gfW b) w.toNat = some l1 from g1] at q1
        have q1' : (step (Mt b) L 0x100000 1 w).toNat = l1.2 := q1.1
        rw [← q1'] at g2
        have q2 := step_rp (lim := 0x100000) (n := 5) (w := step (Mt b) L 0x100000 1 w) hN hb (extW b)
        rw [show vecR b (0x100000 : UInt64).toNat (5 : UInt64).toNat (extW b) (step (Mt b) L 0x100000 1 w).toNat = some l2 from g2] at q2
        have q2' : (step (Mt b) L 0x100000 5 (step (Mt b) L 0x100000 1 w)).toNat = l2.2 := q2.1
        rw [← q2'] at g3
        refine ⟨_, rfl, fun x => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
        all_goals rw [i2 x (by omega) (by omega), hx]
        · rw [ite_eq_right (slot_ne (by omega)), ite_eq_right (slot_ne (by omega)), ite_eq_left (UInt64.toNat_inj.1 (by omega))]
          exact (vecR_some g1).2
        · rw [ite_eq_right (slot_ne (by omega)), ite_eq_left (UInt64.toNat_inj.1 (by omega))]
          exact (vecR_some g2).2
        · rw [ite_eq_left (UInt64.toNat_inj.1 (by omega))]
          exact (vecR_some g3).2

/-! ## The whole parse -/

/-- The position after the openings whose count is at `o`. -/
def afterOpen (b : Bytes) (N : Nat) (dw o : UInt64) : UInt64 :=
  openPos b N dw (count (Mt b) (UInt64.ofNat N) 64 3 o).toNat (enter (Mt b) (UInt64.ofNat N) 64 3 o)

/-- The position after the nonce at `w`. -/
def afterNonce (N : Nat) (w : UInt64) : UInt64 := if w < UInt64.ofNat N then w + 1 else bad

/-- The position after the canopies whose count is at `q`. -/
def afterCan (b : Bytes) (N : Nat) (dw q : UInt64) : UInt64 :=
  canPos b N dw (count (Mt b) (UInt64.ofNat N) 64 (1 + dw) q).toNat (enter (Mt b) (UInt64.ofNat N) 64 (1 + dw) q)

theorem afterOpen_rp (o : UInt64) :
    Rp N (afterOpen b N dw o) ((listR b 64 3 (openR b dw.toNat) o.toNat).map Prod.snd) := by
  unfold afterOpen listR
  by_cases h : Fits b 64 3 o.toNat
  · obtain ⟨h1, h2⟩ := enter_fits (lim := 64) (n := 3) hN hb h
    have hr := h.1
    rw [ite_eq_left h, h2, word_toNat, ← h1]
    exact open_rp hN hb _ _ (by omega)
  · obtain ⟨h1, h2⟩ := enter_not (lim := 64) (n := 3) hN hb h
    rw [ite_eq_right h, h1, h2]
    exact open_bad hN hb _

theorem afterNonce_rp (w : UInt64) : Rp N (afterNonce N w) ((nonceR b w.toNat).map Prod.snd) := by
  have hl := L_toNat hN hb
  unfold afterNonce nonceR
  by_cases h : w.toNat < N
  · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by rw [hl]; exact h)), ite_eq_left (by omega)]
    refine ⟨?_, h⟩
    rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; omega
  · rw [ite_eq_right fun g => h (by have := UInt64.lt_iff_toNat_lt.1 g; rwa [hl] at this), ite_eq_right (by omega)]
    rfl

variable (hd' : dw.toNat < 2 ^ 32)
include hd'

omit hN hb in
theorem one_dw : (1 + dw).toNat = 1 + dw.toNat := by
  rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; omega

theorem afterCan_rp (q : UInt64) :
    Rp N (afterCan b N dw q) ((listR b 64 (1 + dw.toNat) (canR b dw.toNat) q.toNat).map Prod.snd) := by
  have e := one_dw hd'
  unfold afterCan listR
  rw [← e]
  by_cases h : Fits b 64 (1 + dw).toNat q.toNat
  · obtain ⟨h1, h2⟩ := enter_fits (lim := 64) hN hb h
    have hr := h.1
    rw [ite_eq_left h, h2, word_toNat, ← h1]
    exact can_rp hN hb _ _ (by omega)
  · obtain ⟨h1, h2⟩ := enter_not (lim := 64) hN hb h
    rw [ite_eq_right h, h1, h2]
    exact can_bad hN hb _

omit hd' in
theorem afterOpen_bad : afterOpen b N dw bad = bad := by
  obtain ⟨h1, h2⟩ := enter_not (lim := 64) (n := 3) hN hb (not_fits_bad hN hb _ _)
  unfold afterOpen; rw [h1]; exact open_bad hN hb _

omit hd' in
theorem afterNonce_bad : afterNonce N bad = bad :=
  ite_eq_right fun h => by
    have := UInt64.lt_iff_toNat_lt.1 h
    rw [L_toNat hN hb, bad_toNat] at this; omega

omit hd' in
theorem afterCan_bad : afterCan b N dw bad = bad := by
  obtain ⟨h1, h2⟩ := enter_not (lim := 64) (n := 1 + dw) hN hb (not_fits_bad hN hb _ _)
  unfold afterCan; rw [h1]; exact can_bad hN hb _

/-- The places the parser finds, one after another. -/
def p1 (b : Bytes) (N : Nat) : UInt64 := step (Mt b) (UInt64.ofNat N) 1024 320 0
def p2 (b : Bytes) (N : Nat) : UInt64 := step (Mt b) (UInt64.ofNat N) 64 10 (p1 b N)
def p3 (b : Bytes) (N : Nat) : UInt64 := step (Mt b) (UInt64.ofNat N) 64 10 (p2 b N)
def p4 (b : Bytes) (N : Nat) (dw : UInt64) : UInt64 := step (Mt b) (UInt64.ofNat N) 64 dw (p3 b N)
def p5 (b : Bytes) (N : Nat) (dw : UInt64) : UInt64 := step (Mt b) (UInt64.ofNat N) 4097 5 (p4 b N dw)
def p6 (b : Bytes) (N : Nat) (dw : UInt64) : UInt64 := afterOpen b N dw (p5 b N dw)
def pEnd (b : Bytes) (N : Nat) (dw : UInt64) : UInt64 := afterCan b N dw (afterNonce N (p6 b N dw))

theorem pEnd_rp : Rp N (pEnd b N dw) ((proofR b dw.toNat).map Prod.snd) := by
  have b2 := step_bad (b := b) hN hb 64 10
  have b4 := step_bad (b := b) hN hb 64 dw
  have b5 := step_bad (b := b) hN hb 4097 5
  have b6 := afterOpen_bad (b := b) (dw := dw) hN hb
  have b7 := afterNonce_bad (b := b) hN hb
  have b8 := afterCan_bad (b := b) (dw := dw) hN hb
  unfold pEnd p6 p5 p4 p3 p2 p1 proofR
  refine Rp.next (fun x => afterCan b N dw (afterNonce N (afterOpen b N dw (step (Mt b) L 4097 5 (step (Mt b) L 64 dw
    (step (Mt b) L 64 10 (step (Mt b) L 64 10 x))))))) (step_rp hN hb _) ?_ fun l hl _ => ?_
  · simp only [b2, b4, b5, b6, b7, b8]
  refine Rp.next (fun x => afterCan b N dw (afterNonce N (afterOpen b N dw (step (Mt b) L 4097 5 (step (Mt b) L 64 dw
    (step (Mt b) L 64 10 x)))))) (hl ▸ step_rp hN hb _) ?_ fun s hs _ => ?_
  · simp only [b2, b4, b5, b6, b7, b8]
  refine Rp.next (fun x => afterCan b N dw (afterNonce N (afterOpen b N dw (step (Mt b) L 4097 5 (step (Mt b) L 64 dw x)))))
    (hs ▸ step_rp hN hb _) ?_ fun f hf _ => ?_
  · simp only [b4, b5, b6, b7, b8]
  refine Rp.next (fun x => afterCan b N dw (afterNonce N (afterOpen b N dw (step (Mt b) L 4097 5 x))))
    (hf ▸ step_rp hN hb _) ?_ fun r hr _ => ?_
  · simp only [b5, b6, b7, b8]
  refine Rp.next (fun x => afterCan b N dw (afterNonce N (afterOpen b N dw x)))
    (hr ▸ step_rp hN hb _) ?_ fun c hc _ => ?_
  · simp only [b6, b7, b8]
  refine Rp.next (fun x => afterCan b N dw (afterNonce N x)) (hc ▸ afterOpen_rp hN hb _) ?_ fun o ho _ => ?_
  · simp only [b7, b8]
  refine Rp.next (fun x => afterCan b N dw x) (ho ▸ afterNonce_rp hN hb _) b8 fun n hn _ => ?_
  exact Rp.next id (hn ▸ afterCan_rp hN hb hd' _) rfl fun z hz hz' => ⟨hz, hz'⟩

/-- The table before the parser's verdict. -/
def pre (b : Bytes) (N : Nat) (dw : UInt64) (t : Mt b) : Mt b :=
  openings (UInt64.ofNat N) dw (count (Mt b) (UInt64.ofNat N) 64 3 (p5 b N dw)) 0
    (enter (Mt b) (UInt64.ofNat N) 64 3 (p5 b N dw))
    (Ops.out (Ops.out (Ops.out (Ops.out (Ops.out (Ops.out t 1 (p1 b N)) 2 (p2 b N)) 3 (p3 b N)) 4 (p4 b N dw)) 5
      (p5 b N dw)) 7 dw)

omit hd' in
theorem count_le (o : UInt64) : (count (Mt b) L 64 3 o).toNat ≤ 64 := by
  by_cases h : Fits b 64 3 o.toNat
  · rw [(enter_fits (lim := 64) (n := 3) hN hb h).2, word_toNat]; exact h.2.1
  · rw [(enter_not (lim := 64) (n := 3) hN hb h).2]; decide

omit hd' in
theorem parse_eq (t : Mt b) : parse dw t = Ops.out (pre b N dw t) 0 (if pEnd b N dw = L then 1 else 0) := by
  have hlen : (Ops.len (Mt b)).toNat = b.length := UInt64.toNat_ofNat_of_lt' hb
  have hL : Ops.len (Mt b) / 8 = L := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_div, hlen, L_toNat hN hb, show (8 : UInt64).toNat = 8 from rfl]; omega
  have h8 : Ops.len (Mt b) % 8 = 0 := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_mod, hlen, show (8 : UInt64).toNat = 8 from rfl, show (0 : UInt64).toNat = 0 from rfl]; omega
  have h6 : Ops.tab (pre b N dw t) 6 = p6 b N dw :=
    (openings_spec hN hb _ _ 0 (enter (Mt b) L 64 3 (p5 b N dw)) _ rfl
      (by have := count_le (b := b) hN hb (p5 b N dw); simpa using this)).1
  unfold parse
  rw [hL, h8]
  show Ops.out (pre b N dw t) 0 (if (0 : UInt64) = 0 then
    (if canopies (Mt b) L dw (count (Mt b) L 64 (1 + dw) (if Ops.tab (pre b N dw t) 6 < L then Ops.tab (pre b N dw t) 6 + 1 else bad))
      (enter (Mt b) L 64 (1 + dw) (if Ops.tab (pre b N dw t) 6 < L then Ops.tab (pre b N dw t) 6 + 1 else bad)) = L
      then 1 else 0) else 0) = _
  rw [ite_eq_left rfl, h6, canopies_eq L rfl _ _ _ rfl]
  rfl

/-- The parts of the decoded proof lie where the table says. -/
structure Table (b : Bytes) (dw : UInt64) (T : Mt b) (pf : Proof) : Prop where
  lanes : Lies b 320 (items (extW b) 5 64) 0 pf.lanes
  sumcheck : Lies b 10 (fun w => (extW b w, extW b (w + 5))) (Ops.tab T 1) pf.sumcheck
  terms : Lies b 10 (fun w => (extW b w, extW b (w + 5))) (Ops.tab T 2) pf.terms
  roots : Lies b dw.toNat (sl b dw.toNat) (Ops.tab T 3) pf.roots
  final : Lies b 5 (extW b) (Ops.tab T 4) pf.final
  nOpen : W b (Ops.tab T 5).toNat = pf.openings.length ∧ pf.openings.length ≤ 64
  nonce : W b (Ops.tab T 6).toNat = pf.nonce ∧ W b ((Ops.tab T 6).toNat + 1) = pf.canopies.length ∧
    8 * ((Ops.tab T 6).toNat + 2) ≤ b.length
  width : Ops.tab T 7 = dw
  opens : ∀ j, j < pf.openings.length → ∃ o, pf.openings[j]? = some o ∧ ∀ x : UInt64,
    (x.toNat = 8 + 3 * j → Lies b 1 (gfW b) (Ops.tab T x) o.base) ∧
    (x.toNat = 9 + 3 * j → Lies b 5 (extW b) (Ops.tab T x) o.ext) ∧
    (x.toNat = 10 + 3 * j → Lies b dw.toNat (sl b dw.toNat) (Ops.tab T x) o.sibs)

omit hN hb hd' in
theorem listR_some {α : Type} {lim n : Nat} {R : Nat → Option (α × Nat)} {w : Nat} {x : List α × Nat}
    (h : listR b lim n R w = some x) : Fits b lim n w ∧ manyR R (W b w) (w + 1) = some x ∧ x.1.length = W b w := by
  unfold listR at h
  split at h
  · rename_i g; exact ⟨g, h, manyR_length h⟩
  · cases h

omit hd' in
theorem parse_table (t : Mt b) (pf : Proof) (e : Nat) (h : proofR b dw.toNat = some (pf, e)) :
    Table b dw (parse dw t) pf := by
  unfold proofR at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have g1 := step_rp (lim := 1024) (n := 320) (w := 0) hN hb (items (extW b) 5 64)
  rw [show vecR b (1024 : UInt64).toNat (320 : UInt64).toNat (items (extW b) 5 64) (0 : UInt64).toNat = some l from hl] at g1
  have e1 : (p1 b N).toNat = l.2 := g1.1
  rw [← e1] at hs
  have g2 := step_rp (lim := 64) (n := 10) (w := p1 b N) hN hb (fun w => (extW b w, extW b (w + 5)))
  rw [show vecR b (64 : UInt64).toNat (10 : UInt64).toNat _ (p1 b N).toNat = some s from hs] at g2
  have e2 : (p2 b N).toNat = s.2 := g2.1
  rw [← e2] at hf
  have g3 := step_rp (lim := 64) (n := 10) (w := p2 b N) hN hb (fun w => (extW b w, extW b (w + 5)))
  rw [show vecR b (64 : UInt64).toNat (10 : UInt64).toNat _ (p2 b N).toNat = some f from hf] at g3
  have e3 : (p3 b N).toNat = f.2 := g3.1
  rw [← e3] at hr
  have g4 := step_rp (lim := 64) (n := dw) (w := p3 b N) hN hb (sl b dw.toNat)
  rw [show vecR b (64 : UInt64).toNat dw.toNat _ (p3 b N).toNat = some r from hr] at g4
  have e4 : (p4 b N dw).toNat = r.2 := g4.1
  rw [← e4] at hc
  have g5 := step_rp (lim := 4097) (n := 5) (w := p4 b N dw) hN hb (extW b)
  rw [show vecR b (4097 : UInt64).toNat (5 : UInt64).toNat _ (p4 b N dw).toNat = some c from hc] at g5
  have e5 : (p5 b N dw).toNat = c.2 := g5.1
  rw [← e5] at ho
  have g6 := afterOpen_rp (dw := dw) hN hb (p5 b N dw)
  rw [ho] at g6
  have e6 : (p6 b N dw).toNat = o.2 := g6.1
  rw [← e6] at hn
  obtain ⟨fo, mo, lo⟩ := listR_some ho
  obtain ⟨fk, -, lk⟩ := listR_some hk
  unfold nonceR at hn
  split at hn
  case isFalse => cases hn
  rename_i hn6
  cases hn
  obtain ⟨c1, c2⟩ := enter_fits (lim := 64) (n := 3) hN hb fo
  have hcount : (count (Mt b) L 64 3 (p5 b N dw)).toNat = W b (p5 b N dw).toNat := by rw [c2, word_toNat]
  obtain ⟨i1, i2, i3⟩ := openings_spec hN hb _ _ 0 (enter (Mt b) L 64 3 (p5 b N dw))
    (Ops.out (Ops.out (Ops.out (Ops.out (Ops.out (Ops.out t 1 (p1 b N)) 2 (p2 b N)) 3 (p3 b N)) 4 (p4 b N dw)) 5
      (p5 b N dw)) 7 dw) rfl (by have := count_le (b := b) hN hb (p5 b N dw); simpa using this)
  rw [parse_eq hN hb t]
  have keep : ∀ x : UInt64, x ≠ 0 → Ops.tab (Ops.out (pre b N dw t) 0 (if pEnd b N dw = L then 1 else 0)) x = Ops.tab (pre b N dw t) x :=
    fun x hx => by rw [out_at, ite_eq_right hx]
  have k1 : Ops.tab (pre b N dw t) 1 = p1 b N := i2 1 (by decide) (by decide)
  have k2 : Ops.tab (pre b N dw t) 2 = p2 b N := i2 2 (by decide) (by decide)
  have k3 : Ops.tab (pre b N dw t) 3 = p3 b N := i2 3 (by decide) (by decide)
  have k4 : Ops.tab (pre b N dw t) 4 = p4 b N dw := i2 4 (by decide) (by decide)
  have k5 : Ops.tab (pre b N dw t) 5 = p5 b N dw := i2 5 (by decide) (by decide)
  have k7 : Ops.tab (pre b N dw t) 7 = dw := i2 7 (by decide) (by decide)
  have k6 : Ops.tab (pre b N dw t) 6 = p6 b N dw := i1
  constructor
  · exact (vecR_some (u := 0) hl).2
  · rw [keep 1 (by decide), k1]; exact (vecR_some hs).2
  · rw [keep 2 (by decide), k2]; exact (vecR_some hf).2
  · rw [keep 3 (by decide), k3]; exact (vecR_some hr).2
  · rw [keep 4 (by decide), k4]; exact (vecR_some hc).2
  · rw [keep 5 (by decide), k5]; exact ⟨lo.symm, lo ▸ fo.2.1⟩
  · rw [keep 6 (by decide), k6]; exact ⟨rfl, lk.symm, by have := fk.1; omega⟩
  · rw [keep 7 (by decide), k7]
  · intro j hj
    rw [show (_ : Proof).openings = o.1 from rfl] at hj ⊢
    rw [hcount] at i3
    obtain ⟨op, hop, hpl⟩ := i3 o (by rw [c1]; have := fo.1; omega) (by rw [c1]; exact mo) j (by omega)
    refine ⟨op, hop, fun x => ?_⟩
    have hx0 : ∀ m, x.toNat = m + 8 + 3 * j → x ≠ 0 := fun m hm => slot_ne (by have : (0 : UInt64).toNat = 0 := rfl; omega)
    obtain ⟨a1, a2, a3⟩ := hpl x
    rw [show (0 : UInt64).toNat + j = j from Nat.zero_add j] at a1 a2 a3
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · rw [keep x (hx0 0 (by omega))]; exact a1 hx
    · rw [keep x (hx0 1 (by omega))]; exact a2 hx
    · rw [keep x (hx0 2 (by omega))]; exact a3 hx

end run

/-- **The parser accepts exactly the bytes that decode.** For every byte string `b` shorter than `2^64`
bytes, slot `0` is `1` after `parse` exactly when `decodeProof` returns a proof, and `0` otherwise. -/
theorem parse_iff (b : Bytes) (dw : UInt64) (hb : b.length < 2 ^ 64) (hd : 1 ≤ dw.toNat) (hd' : dw.toNat < 2 ^ 32)
    (t : Mt b) : Ops.tab (parse dw t) 0 = if (decodeProof (8 * dw.toNat) b).isSome then 1 else 0 := by
  rw [decodeProof_eq b _ hd]
  by_cases h8 : b.length % 8 = 0
  · obtain ⟨N, hN⟩ : ∃ N, b.length = 8 * N := ⟨b.length / 8, by omega⟩
    rw [parse_eq hN hb t, out_at, ite_eq_left rfl]
    have h := pEnd_rp hN hb hd'
    have hl := L_toNat hN hb
    cases e : proofR b dw.toNat with
    | none =>
      rw [e] at h
      have h : pEnd b N dw = bad := h
      rw [h, ite_eq_right fun g => by rw [← g, bad_toNat] at hl; omega]; rfl
    | some x =>
      rw [e] at h
      obtain ⟨h1, h2⟩ : _ = x.2 ∧ x.2 ≤ N := h
      simp only [Option.bind_some]
      by_cases c : x.2 = N
      · rw [ite_eq_left (UInt64.toNat_inj.1 (by omega))]; simp [show 8 * x.2 = b.length by omega]
      · rw [ite_eq_right fun g => c (by rw [← h1, g, hl])]; simp [show ¬ 8 * x.2 = b.length by omega]
  · have hlen : (Ops.len (Mt b)).toNat = b.length := UInt64.toNat_ofNat_of_lt' hb
    have hm : ¬ Ops.len (Mt b) % 8 = 0 := fun g => h8 (by
      have := congrArg UInt64.toNat g
      rwa [UInt64.toNat_mod, hlen] at this)
    unfold parse
    dsimp only
    rw [out_at, ite_eq_left rfl, ite_eq_right hm]
    cases proofR b dw.toNat with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      simp [show ¬ 8 * x.2 = b.length by omega]

/-! ## The readers -/

/-- The wire value before a missing field is replaced by zero. A lane is indexed twice,
so even an in-bounds lane number does not imply that its requested component exists. -/
def proofValue? (pf : Proof) (k i : UInt64) : Option E :=
  if k = 0 then (pf.lanes.getD (i.toNat / 64) [])[i.toNat % 64]?
  else if k = 1 then pf.sumcheck[i.toNat / 2]?.map fun p => if i.toNat % 2 = 0 then p.1 else p.2
  else if k = 2 then pf.terms[i.toNat / 2]?.map fun p => if i.toNat % 2 = 0 then p.1 else p.2
  else if k = 3 then pf.final[i.toNat]?
  else if k = 4 then (pf.openings.getD 0 default).base[i.toNat]?.map Dsig.Crypto.RingSwitchSubfield.ofLimb0
  else (pf.openings.getD (k.toNat - 4) default).ext[i.toNat]?

theorem proofValue?_getD (pf : Proof) (k i : UInt64) :
    (proofValue? pf k i).getD zero = BinPcsCModel.pextM pf k i := by
  unfold proofValue? BinPcsCModel.pextM
  split
  · rw [List.getD_eq_getElem?_getD (l := pf.lanes.getD _ _)]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases pf.sumcheck[i.toNat / 2]? <;> simp <;> split <;> rfl
  split
  · rw [List.getD_eq_getElem?_getD]
    cases pf.terms[i.toNat / 2]? <;> simp <;> split <;> rfl
  split
  · rw [List.getD_eq_getElem?_getD]
  split
  · rw [List.getD_eq_getElem?_getD (l := (pf.openings.getD _ _).base)]
    cases (pf.openings.getD 0 default).base[i.toNat]? <;> rfl
  · rw [List.getD_eq_getElem?_getD (l := (pf.openings.getD _ _).ext)]

/-- What the readers of the table `T` of the bytes `b` give is the proof `pf`: its words as
`BinPcsCModel.pwordM` reads them, and at every place a reader names, inside the bytes, the element,
symbol or digest `pf` has there; `bad` exactly past what `pf` holds. -/
structure Reads (b : Bytes) (dw : UInt64) (T : Mt b) (pf : Proof) : Prop where
  pword : ∀ k i, pwordAt T k i = BinPcsCModel.pwordM pf k i
  val : ∀ k i, k ≠ 4 → proofValue? pf k i = (if valAt T k i = bad then none else some (extW b (valAt T k i).toNat)) ∧
    (valAt T k i ≠ bad → 8 * ((valAt T k i).toNat + 5) ≤ b.length)
  symbol : ∀ i, BinPcsCModel.pextM pf 4 i = Dsig.Crypto.RingSwitchSubfield.ofLimb0
    (if valAt T 4 i = bad then zero else gfW b (valAt T 4 i).toNat)
  base : ∀ s i, (pf.openings.getD s.toNat default).base[i.toNat]? =
      (if baseAt T s i = bad then none else some (gfW b (baseAt T s i).toNat)) ∧
    (baseAt T s i ≠ bad → 8 * ((baseAt T s i).toNat + 1) ≤ b.length)
  root : ∀ i, pf.roots[i.toNat]? = (if rootAt T i = bad then none else some (sl b dw.toNat (rootAt T i).toNat)) ∧
    (rootAt T i ≠ bad → 8 * ((rootAt T i).toNat + dw.toNat) ≤ b.length)
  sib : ∀ s j, (pf.openings.getD s.toNat default).sibs[j.toNat]? =
      (if sibAt T s j = bad then none else some (sl b dw.toNat (sibAt T s j).toNat)) ∧
    (sibAt T s j ≠ bad → 8 * ((sibAt T s j).toNat + dw.toNat) ≤ b.length)

/-- The sentinel means absence, including for the embedded base symbols. -/
theorem Reads.bad_iff {b : Bytes} {dw : UInt64} {T : Mt b} {pf : Proof}
    (h : Reads b dw T pf) (k i : UInt64) : valAt T k i = bad ↔ proofValue? pf k i = none := by
  by_cases hk : k = 4
  · subst k
    change baseAt T 0 i = bad ↔ ((pf.openings.getD (0 : UInt64).toNat default).base[i.toNat]?.map
      Dsig.Crypto.RingSwitchSubfield.ofLimb0) = none
    rw [(h.base 0 i).1]
    split <;> simp_all only [Option.map_none, Option.map_some, reduceCtorEq, iff_self]
  · rw [(h.val k i hk).1]
    split <;> simp_all only [reduceCtorEq, iff_self]

/-- Recover agreement at the verifier's zero-defaulting interface. -/
theorem Reads.pext {b : Bytes} {dw : UInt64} {T : Mt b} {pf : Proof}
    (h : Reads b dw T pf) (k i : UInt64) (hk : k ≠ 4) :
    BinPcsCModel.pextM pf k i = if valAt T k i = bad then zero else extW b (valAt T k i).toNat := by
  rw [← proofValue?_getD, (h.val k i hk).1]
  split <;> rfl

theorem Lies.length {α : Type} {b : Bytes} {n : Nat} {f : Nat → α} {u : UInt64} {l : List α} (h : Lies b n f u l) :
    W b u.toNat = l.length := by rw [h.2]; exact (items_length _ _ _ _).symm

theorem cnt_toNat {b : Bytes} (T : Mt b) (s : UInt64) : (cnt T s).toNat = W b (Ops.tab T s).toNat := word_toNat b _

/-- A word of item `i` of a list that lies at slot `s`. -/
theorem item_spec {α : Type} {b : Bytes} (hb : b.length < 2 ^ 64) {n : UInt64} {f : Nat → α} {T : Mt b} {s : UInt64}
    {l : List α} (h : Lies b n.toNat f (Ops.tab T s) l) (i j : UInt64) (hj : j.toNat < n.toNat) :
    (i.toNat < l.length ∧ item T s n i j ≠ bad ∧
      (item T s n i j).toNat = (Ops.tab T s).toNat + 1 + n.toNat * i.toNat + j.toNat ∧
      l[i.toNat]? = some (f ((Ops.tab T s).toNat + 1 + n.toNat * i.toNat)) ∧
      8 * ((Ops.tab T s).toNat + 1 + n.toNat * i.toNat + n.toNat) ≤ b.length) ∨
    (¬ i.toNat < l.length ∧ item T s n i j = bad ∧ l[i.toNat]? = none) := by
  have hl := h.length
  have hr := h.1
  by_cases c : i.toNat < l.length
  · have hm : n.toNat * i.toNat + n.toNat ≤ n.toNat * W b (Ops.tab T s).toNat := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hu : (item T s n i j).toNat = (Ops.tab T s).toNat + 1 + n.toNat * i.toNat + j.toNat := by
      unfold item
      rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by rw [cnt_toNat, hl]; exact c)), UInt64.toNat_add, UInt64.toNat_add,
        UInt64.toNat_add, UInt64.toNat_mul, show (1 : UInt64).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (a := n.toNat * i.toNat) (by omega), Nat.mod_eq_of_lt (a := (Ops.tab T s).toNat + 1) (by omega),
        Nat.mod_eq_of_lt (a := (Ops.tab T s).toNat + 1 + n.toNat * i.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
    refine .inl ⟨c, fun e => ?_, hu, ?_, by omega⟩
    · rw [e, bad_toNat] at hu; omega
    · rw [h.2]; unfold lst; rw [items_get?, ite_eq_left (by omega)]
  · refine .inr ⟨c, ?_, List.getElem?_eq_none (by omega)⟩
    unfold item
    exact ite_eq_right fun g => c (by have := UInt64.lt_iff_toNat_lt.1 g; rwa [cnt_toNat, hl] at this)

/-- An item read whole. -/
theorem item_whole {α : Type} {b : Bytes} (hb : b.length < 2 ^ 64) {n : UInt64} {f : Nat → α} {T : Mt b} {s : UInt64}
    {l : List α} (hn : 1 ≤ n.toNat) (h : Lies b n.toNat f (Ops.tab T s) l) (i : UInt64) :
    l[i.toNat]? = (if item T s n i 0 = bad then none else some (f (item T s n i 0).toNat)) ∧
      (item T s n i 0 ≠ bad → 8 * ((item T s n i 0).toNat + n.toNat) ≤ b.length) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rcases item_spec hb h i 0 (by rw [h0]; omega) with ⟨-, h1, h2, h3, h4⟩ | ⟨-, h1, h2⟩
  · rw [ite_eq_right h1, h3, h2]; exact ⟨rfl, fun _ => h4⟩
  · rw [ite_eq_left h1, h2]; exact ⟨rfl, fun g => absurd h1 g⟩

theorem getD_whole {α : Type} {l : List α} {i : Nat} {c : Prop} [Decidable c] {x z : α}
    (h : l[i]? = if c then none else some x) : l.getD i z = if c then z else x := by
  rw [List.getD_eq_getElem?_getD, h]; split <;> rfl

/-- Element `i mod 2` of pair `i / 2` of a list of pairs. -/
theorem pair_spec {b : Bytes} (hb : b.length < 2 ^ 64) {T : Mt b} {s : UInt64} {l : List (E × E)}
    (h : Lies b 10 (fun w => (extW b w, extW b (w + 5))) (Ops.tab T s) l) (i : UInt64) :
    (l[i.toNat / 2]?.map fun p => if i.toNat % 2 = 0 then p.1 else p.2) =
      (if item T s 10 (i / 2) (5 * (i % 2)) = bad then none else some (extW b (item T s 10 (i / 2) (5 * (i % 2))).toNat)) ∧
    (item T s 10 (i / 2) (5 * (i % 2)) ≠ bad → 8 * ((item T s 10 (i / 2) (5 * (i % 2))).toNat + 5) ≤ b.length) := by
  have d2 : (i / 2).toNat = i.toNat / 2 := by rw [UInt64.toNat_div]; rfl
  have m2 : (5 * (i % 2)).toNat = 5 * (i.toNat % 2) := by
    rw [UInt64.toNat_mul, UInt64.toNat_mod, show (5 : UInt64).toNat = 5 from rfl, show (2 : UInt64).toNat = 2 from rfl]; omega
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have hc := item_spec (n := 10) hb h (i / 2) (5 * (i % 2)) (by rw [m2, h10]; omega)
  rw [d2, m2, h10] at hc
  rcases hc with ⟨-, h1, h2, h3, h4⟩ | ⟨-, h1, h2⟩
  · rw [ite_eq_right h1, h3, h2, Option.map_some]
    refine ⟨?_, fun _ => by omega⟩
    by_cases p : i.toNat % 2 = 0
    · rw [ite_eq_left p, p]; rfl
    · rw [ite_eq_right p, show i.toNat % 2 = 1 by omega]
  · rw [ite_eq_left h1, h2]
    exact ⟨rfl, fun g => absurd h1 g⟩

/-- `leNat` of word `j` of the digest at `p`. -/
theorem digest_word (b : Bytes) (d p j : Nat) (hj : j < d) : leNat (((sl b d p).drop (8 * j)).take 8) = W b (p + j) := by
  unfold W sl
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.mul_add, Nat.min_eq_left (by omega)]

theorem digest_past (b : Bytes) (d p j : Nat) (hj : ¬ j < d) : leNat (((sl b d p).drop (8 * j)).take 8) = 0 := by
  have : (sl b d p).drop (8 * j) = [] := by
    apply List.drop_eq_nil_iff.2; unfold sl; rw [List.length_take]; omega
  rw [this]; rfl

theorem table_reads {b : Bytes} (hb : b.length < 2 ^ 64) {dw : UInt64} (hd : 1 ≤ dw.toNat) {T : Mt b} {pf : Proof}
    (h : Table b dw T pf) : Reads b dw T pf := by
  have h5 := h.nOpen
  have c5 : (cnt T 5).toNat = pf.openings.length := by rw [cnt_toNat]; exact h5.1
  have lt5 : ∀ s : UInt64, s < cnt T 5 ↔ s.toNat < pf.openings.length := fun s => by rw [UInt64.lt_iff_toNat_lt, c5]
  have e8 : ∀ s : UInt64, s.toNat < pf.openings.length → (8 + 3 * s).toNat = 8 + 3 * s.toNat := fun s hs =>
    slot_toNat 8 (by omega) (by decide)
  have e9 : ∀ s : UInt64, s.toNat < pf.openings.length → (9 + 3 * s).toNat = 9 + 3 * s.toNat := fun s hs =>
    slot_toNat 9 (by omega) (by decide)
  have e10 : ∀ s : UInt64, s.toNat < pf.openings.length → (10 + 3 * s).toNat = 10 + 3 * s.toNat := fun s hs =>
    slot_toNat 10 (by omega) (by decide)
  have past : ∀ s : Nat, ¬ s < pf.openings.length → pf.openings.getD s default = ⟨[], [], []⟩ := fun s hs => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have op : ∀ s : UInt64, s.toNat < pf.openings.length →
      Lies b 1 (gfW b) (Ops.tab T (8 + 3 * s)) (pf.openings.getD s.toNat default).base ∧
      Lies b 5 (extW b) (Ops.tab T (9 + 3 * s)) (pf.openings.getD s.toNat default).ext ∧
      Lies b dw.toNat (sl b dw.toNat) (Ops.tab T (10 + 3 * s)) (pf.openings.getD s.toNat default).sibs := fun s hs => by
    obtain ⟨o, ho, hx⟩ := h.opens s.toNat hs
    rw [List.getD_eq_getElem?_getD, ho, Option.getD_some]
    exact ⟨(hx _).1 (e8 s hs), (hx _).2.1 (e9 s hs), (hx _).2.2 (e10 s hs)⟩
  have hbase : ∀ s i, (pf.openings.getD s.toNat default).base[i.toNat]? =
      (if baseAt T s i = bad then none else some (gfW b (baseAt T s i).toNat)) ∧
      (baseAt T s i ≠ bad → 8 * ((baseAt T s i).toNat + 1) ≤ b.length) := fun s i => by
    unfold baseAt
    by_cases hs : s.toNat < pf.openings.length
    · rw [ite_eq_left ((lt5 s).2 hs)]; exact item_whole (n := 1) hb (by decide) (op s hs).1 i
    · rw [ite_eq_right fun g => hs ((lt5 s).1 g), past _ hs]; exact ⟨by simp, fun g => absurd rfl g⟩
  constructor
  case base => exact hbase
  case symbol =>
    intro i
    have h4 : valAt T 4 i = baseAt T 0 i := rfl
    rw [h4]
    show Dsig.Crypto.RingSwitchSubfield.ofLimb0 ((pf.openings.getD (0 : UInt64).toNat default).base.getD i.toNat zero) = _
    rw [getD_whole (hbase 0 i).1]
  case root =>
    intro i
    unfold rootAt
    rw [h.width]
    exact item_whole hb hd h.roots i
  case sib =>
    intro s j
    unfold sibAt
    by_cases hs : s.toNat < pf.openings.length
    · rw [ite_eq_left ((lt5 s).2 hs), h.width]; exact item_whole hb hd (op s hs).2.2 j
    · rw [ite_eq_right fun g => hs ((lt5 s).1 g), past _ hs]; exact ⟨by simp, fun g => absurd rfl g⟩
  case val =>
    intro k i hk4
    unfold valAt proofValue?
    by_cases h0 : k = 0
    · simp only [ite_eq_left h0]
      have hl := h.lanes.length
      have hr := h.lanes.1
      rw [show (0 : UInt64).toNat = 0 from rfl] at hl hr
      have hw : (i / 64).toNat = i.toNat / 64 := by rw [UInt64.toNat_div]; rfl
      by_cases c : i.toNat / 64 < pf.lanes.length
      · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by rw [hw, word_toNat]; exact hl ▸ c))]
        have hu : (1 + 5 * i).toNat = 1 + 5 * i.toNat := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, show (1 : UInt64).toNat = 1 from rfl, show (5 : UInt64).toNat = 5 from rfl]
          omega
        rw [ite_eq_right fun g => by rw [g, bad_toNat] at hu; omega, hu]
        refine ⟨?_, fun _ => by omega⟩
        rw [h.lanes.2]
        have q1 : (lst b (items (extW b) 5 64) 320 (0 : UInt64).toNat).getD (i.toNat / 64) [] =
            items (extW b) 5 64 (1 + 320 * (i.toNat / 64)) := by
          rw [List.getD_eq_getElem?_getD]; unfold lst
          rw [items_get?, show (0 : UInt64).toNat = 0 from rfl, ite_eq_left (by omega), Option.getD_some]
        rw [q1, items_get?, ite_eq_left (Nat.mod_lt _ (by decide))]
        congr 2; omega
      · have hv : (if i / 64 < Ops.word (Mt b) 0 then 1 + 5 * i else bad) = bad :=
          ite_eq_right fun g => c (by have := UInt64.lt_iff_toNat_lt.1 g; rw [hw, word_toNat] at this; exact hl ▸ this)
        rw [hv, ite_eq_left rfl, List.getD_eq_getElem?_getD (l := pf.lanes), List.getElem?_eq_none (l := pf.lanes) (by omega)]
        exact ⟨rfl, fun g => absurd rfl g⟩
    simp only [ite_eq_right h0]
    by_cases h1 : k = 1
    · simp only [ite_eq_left h1]; exact pair_spec hb h.sumcheck i
    simp only [ite_eq_right h1]
    by_cases h2 : k = 2
    · simp only [ite_eq_left h2]; exact pair_spec hb h.terms i
    simp only [ite_eq_right h2]
    by_cases h3 : k = 3
    · simp only [ite_eq_left h3]
      have := item_whole (n := 5) hb (by decide) h.final i
      exact this
    simp only [ite_eq_right h3, ite_eq_right hk4]
    have hk : (k - 4).toNat = k.toNat - 4 := by
      have : ∀ m : UInt64, k ≠ m → k.toNat ≠ m.toNat := fun m hm e => hm (UInt64.toNat_inj.1 e)
      have q0 := this 0 h0; have q1 := this 1 h1; have q2 := this 2 h2; have q3 := this 3 h3
      simp only [UInt64.reduceToNat] at q0 q1 q2 q3
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [show (4 : UInt64).toNat = 4 from rfl]; omega))]; rfl
    by_cases hs : (k - 4).toNat < pf.openings.length
    · rw [ite_eq_left ((lt5 _).2 hs), ← hk]
      have := item_whole (n := 5) hb (by decide) (op _ hs).2.1 i
      exact this
    · rw [ite_eq_right fun g => hs ((lt5 _).1 g), ← hk, past _ hs]
      exact ⟨by simp, fun g => absurd rfl g⟩
  case pword =>
    intro k i
    have ofN : ∀ (u : UInt64) (n : Nat), u.toNat = n → u = UInt64.ofNat n := fun u n e => by rw [← e, UInt64.ofNat_toNat]
    unfold pwordAt BinPcsCModel.pwordM
    by_cases h0 : k = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      apply ofN
      by_cases i0 : i = 0
      · rw [ite_eq_left i0, i0, word_toNat]; exact h.lanes.length
      rw [ite_eq_right i0]
      by_cases i5 : i ≤ 5
      · rw [ite_eq_left i5, cnt_toNat]
        have hi : i.toNat ≤ 5 := UInt64.le_iff_toNat_le.1 i5
        have hi0 : i.toNat ≠ 0 := fun e => i0 (UInt64.toNat_inj.1 e)
        have hc : i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by omega
        rcases hc with e | e | e | e | e <;> rw [e]
        · rw [show i = 1 from UInt64.toNat_inj.1 e]; exact h.sumcheck.length
        · rw [show i = 2 from UInt64.toNat_inj.1 e]; exact h.terms.length
        · rw [show i = 3 from UInt64.toNat_inj.1 e]; exact h.roots.length
        · rw [show i = 4 from UInt64.toNat_inj.1 e]; exact h.final.length
        · rw [show i = 5 from UInt64.toNat_inj.1 e]; exact h5.1
      rw [ite_eq_right i5]
      by_cases i6 : i = 6
      · have hr := h.nonce.2.2
        rw [ite_eq_left i6, i6, word_toNat, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact h.nonce.2.1
      · rw [ite_eq_right i6]
        have hi : ¬ i.toNat ≤ 5 := fun g => i5 (UInt64.le_iff_toNat_le.2 g)
        have hi6 : i.toNat ≠ 6 := fun e => i6 (UInt64.toNat_inj.1 e)
        obtain ⟨m, hm⟩ : ∃ m, i.toNat = m + 7 := ⟨i.toNat - 7, by omega⟩
        rw [hm]; rfl
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k = 1
    · rw [ite_eq_left h1, ite_eq_left h1]; exact ofN _ _ (by rw [cnt_toNat]; exact h.nonce.1)
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : k = 2
    · rw [ite_eq_left h2, ite_eq_left h2, h.width]
      have hm : (i % 8).toNat = i.toNat % 8 := by rw [UInt64.toNat_mod]; rfl
      have hdv : (i / 8).toNat = i.toNat / 8 := by rw [UInt64.toNat_div]; rfl
      by_cases c : i.toNat % 8 < dw.toNat
      · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by rw [hm]; exact c))]
        dsimp only
        rcases item_spec hb h.roots (i / 8) (i % 8) (by rw [hm]; exact c) with ⟨-, g1, g2, g3, -⟩ | ⟨-, g1, g2⟩
        · rw [ite_eq_right g1]
          apply ofN
          rw [hdv] at g3
          rw [word_toNat, g2, hdv, hm, List.getD_eq_getElem?_getD, g3, Option.getD_some, digest_word _ _ _ _ c]
        · rw [ite_eq_left g1]
          rw [hdv] at g2
          rw [List.getD_eq_getElem?_getD, g2]; simp [leNat]
      · rw [ite_eq_right fun g => c (by have := UInt64.lt_iff_toNat_lt.1 g; rwa [hm] at this)]
        rw [List.getD_eq_getElem?_getD]
        cases g : pf.roots[i.toNat / 8]? with
        | none => simp [leNat]
        | some r =>
          rw [h.roots.2] at g
          unfold lst at g
          rw [items_get?] at g
          split at g
          · cases g; rw [Option.getD_some, digest_past _ _ _ _ c]; rfl
          · cases g
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases hs : i.toNat < pf.openings.length
    · rw [ite_eq_left ((lt5 i).2 hs)]
      obtain ⟨o1, o2, o3⟩ := op i hs
      by_cases h3 : k = 3
      · rw [ite_eq_left h3, ite_eq_left h3]; exact ofN _ _ (by rw [cnt_toNat]; exact o3.length)
      rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h4 : k = 4
      · rw [ite_eq_left h4, ite_eq_left h4]; exact ofN _ _ (by rw [cnt_toNat]; exact o1.length)
      rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h5 : k = 5
      · rw [ite_eq_left h5, ite_eq_left h5]; exact ofN _ _ (by rw [cnt_toNat]; exact o2.length)
      rw [ite_eq_right h5, ite_eq_right h5]
    · rw [ite_eq_right fun g => hs ((lt5 i).1 g), past _ hs]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl

/-- **At bytes that decode, the readers give the decoded proof.** -/
theorem parse_reads (b : Bytes) (dw : UInt64) (hb : b.length < 2 ^ 64) (hd : 1 ≤ dw.toNat) (t : Mt b) (pf : Proof)
    (h : decodeProof (8 * dw.toNat) b = some pf) : Reads b dw (parse dw t) pf := by
  rw [decodeProof_eq b _ hd] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i g
    cases h
    exact table_reads hb hd (parse_table (N := x.2) g.symm hb t x.1 x.2 hx)
  · cases h

/-! ## One proof, one byte string -/

/-- Bytes that `p` reads as the same value are the same bytes. -/
def Inj {α : Type} (p : Dec α) : Prop :=
  ∀ s s' a r r', p s = some (a, r) → p s' = some (a, r') → ∃ c, s = c ++ r ∧ s' = c ++ r'

/-- Every value `p` reads has `P`. -/
def Always {α : Type} (P : α → Prop) (p : Dec α) : Prop := ∀ s a r, p s = some (a, r) → P a

theorem bnd_some {α β : Type} {p : Dec α} {f : α → Dec β} {s : Bytes} {x : β × Bytes} (h : Dec.bnd p f s = some x) :
    ∃ a s', p s = some (a, s') ∧ f a s' = some x := by
  unfold Dec.bnd at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

theorem always_bnd {α β : Type} {P : β → Prop} {p : Dec α} {f : α → Dec β} (h : ∀ a, Always P (f a)) :
    Always P (Dec.bnd p f) := fun s x r e => by
  obtain ⟨a, s', -, e⟩ := bnd_some e
  exact h a s' x r e

theorem always_fmap {α β : Type} {P : β → Prop} {p : Dec α} {f : α → β} (h : ∀ a, P (f a)) : Always P (Dec.fmap f p) :=
  always_bnd fun a s x r e => by cases e; exact h a

/-- `g` reads the first value off the whole. -/
theorem inj_bnd {α β : Type} {p : Dec α} {f : α → Dec β} (g : β → α) (hp : Inj p) (hg : ∀ a, Always (fun x => g x = a) (f a))
    (hf : ∀ a, Inj (f a)) : Inj (Dec.bnd p f) := fun s s' x r r' h h' => by
  obtain ⟨a, t, e, h⟩ := bnd_some h
  obtain ⟨a', t', e', h'⟩ := bnd_some h'
  have : a = a' := (hg a _ _ _ h).symm.trans (hg a' _ _ _ h')
  subst this
  obtain ⟨c, h1, h2⟩ := hp _ _ _ _ _ e e'
  obtain ⟨d, h3, h4⟩ := hf a _ _ _ _ _ h h'
  exact ⟨c ++ d, by rw [h1, h3, List.append_assoc], by rw [h2, h4, List.append_assoc]⟩

theorem inj_ret {α : Type} (a : α) : Inj (Dec.ret a) := fun _ _ _ _ _ h h' => by cases h; cases h'; exact ⟨[], rfl, rfl⟩

theorem inj_fmap {α β : Type} {p : Dec α} {f : α → β} (g : β → α) (hp : Inj p) (hg : ∀ a, g (f a) = a) : Inj (Dec.fmap f p) :=
  inj_bnd g hp (fun a _ _ _ e => by cases e; exact hg a) fun _ => inj_ret _

theorem take_some {n : Nat} {s c r : Bytes} (h : Dec.take n s = some (c, r)) : s = c ++ r ∧ c.length = n := by
  unfold Dec.take at h
  dsimp only at h
  split at h
  · rename_i g; cases h; exact ⟨(List.take_append_drop n s).symm, g⟩
  · cases h

theorem inj_take (n : Nat) : Inj (Dec.take n) := fun _ _ a _ _ h h' => ⟨a, (take_some h).1, (take_some h').1⟩

theorem leNat_inj : ∀ {a b : Bytes}, a.length = b.length → leNat a = leNat b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    have h : x.toNat + 256 * leNat a = y.toNat + 256 * leNat b := h
    have hx := x.toNat_lt; have hy := y.toNat_lt
    rw [UInt8.toNat_inj.1 (show x.toNat = y.toNat by omega), leNat_inj (a := a) (b := b) (by simpa using hl) (by omega)]

/-- A value read off `n` bytes one to one. -/
theorem inj_take_fmap {α : Type} (n : Nat) (f : Bytes → α)
    (hf : ∀ a b : Bytes, a.length = n → b.length = n → f a = f b → a = b) : Inj (Dec.fmap f (Dec.take n)) :=
  fun s s' x r r' h h' => by
    obtain ⟨a, t, e, h⟩ := bnd_some h
    obtain ⟨a', t', e', h'⟩ := bnd_some h'
    obtain ⟨h1, h2⟩ := take_some e
    obtain ⟨h3, h4⟩ := take_some e'
    have g : f a = x ∧ t = r := by cases h; exact ⟨rfl, rfl⟩
    have g' : f a' = x ∧ t' = r' := by cases h'; exact ⟨rfl, rfl⟩
    have := hf a a' h2 h4 (g.1.trans g'.1.symm)
    exact ⟨a, by rw [h1, g.2], by rw [h3, g'.2, this]⟩

theorem gfOf_inj {a b : Bytes} (ha : a.length = 8) (hb : b.length = 8) (h : gfOf a = gfOf b) : a = b := by
  have h : leNat a % 2 ^ 64 = leNat b % 2 ^ 64 := congrArg GF2_64.val h
  have h1 := leNat_lt a; have h2 := leNat_lt b
  rw [ha] at h1; rw [hb] at h2
  exact leNat_inj (by omega) (by omega)

theorem inj_word : Inj Dec.word := inj_take_fmap 8 leNat fun _ _ ha hb => leNat_inj (ha.trans hb.symm)
theorem inj_gf : Inj Dec.gf := inj_take_fmap 8 gfOf fun _ _ => gfOf_inj

theorem inj_ext : Inj Dec.ext := inj_take_fmap 40 extOf fun a b ha hb h => by
  have h : [gfOf (a.take 8), gfOf ((a.drop 8).take 8), gfOf ((a.drop 16).take 8), gfOf ((a.drop 24).take 8), gfOf ((a.drop 32).take 8)] =
      [gfOf (b.take 8), gfOf ((b.drop 8).take 8), gfOf ((b.drop 16).take 8), gfOf ((b.drop 24).take 8), gfOf ((b.drop 32).take 8)] :=
    congrArg Subtype.val h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have cut : ∀ l : Bytes, l.length = 40 →
      l = l.take 8 ++ ((l.drop 8).take 8 ++ ((l.drop 16).take 8 ++ ((l.drop 24).take 8 ++ (l.drop 32).take 8))) := fun l hl => by
    have t4 : (l.drop 32).take 8 = l.drop 32 := List.take_of_length_le (by rw [List.length_drop]; omega)
    have st : ∀ k, (l.drop k).take 8 ++ l.drop (k + 8) = l.drop k := fun k => by
      rw [← List.drop_drop]; exact List.take_append_drop 8 _
    rw [t4, st 24, st 16, st 8]; exact (List.take_append_drop 8 l).symm
  rw [cut a ha, cut b hb, gfOf_inj (by simp; omega) (by simp; omega) h0, gfOf_inj (by simp; omega) (by simp; omega) h1,
    gfOf_inj (by simp; omega) (by simp; omega) h2, gfOf_inj (by simp; omega) (by simp; omega) h3,
    gfOf_inj (by simp; omega) (by simp; omega) h4]

theorem inj_pair : Inj Dec.pair :=
  inj_bnd Prod.fst inj_ext (fun _ => always_fmap fun _ => rfl) fun _ => inj_fmap Prod.snd inj_ext fun _ => rfl

theorem inj_many {α : Type} {p : Dec α} (hp : Inj p) : ∀ n, Inj (Dec.many p n)
  | 0 => inj_ret _
  | n + 1 => fun s s' x r r' h h' => by
    obtain ⟨a, t, e, h⟩ := bnd_some h
    obtain ⟨a', t', e', h'⟩ := bnd_some h'
    obtain ⟨l, u, g, h⟩ := bnd_some h
    obtain ⟨l', u', g', h'⟩ := bnd_some h'
    cases h; cases h'
    obtain ⟨c, h1, h2⟩ := hp _ _ _ _ _ e e'
    obtain ⟨d, h3, h4⟩ := inj_many hp n _ _ _ _ _ g g'
    exact ⟨c ++ d, by rw [h1, h3, List.append_assoc], by rw [h2, h4, List.append_assoc]⟩

theorem many_length {α : Type} {p : Dec α} : ∀ n, Always (fun l => l.length = n) (Dec.many p n)
  | 0 => fun _ _ _ h => by cases h; rfl
  | n + 1 => fun s x r h => by
    obtain ⟨a, t, -, h⟩ := bnd_some h
    obtain ⟨l, u, g, h⟩ := bnd_some h
    cases h
    show l.length + 1 = n + 1
    rw [many_length n _ _ _ g]

theorem inj_count (lim item : Nat) : Inj (Dec.count lim item) := fun s s' x r r' h h' => by
  unfold Dec.count at h h'
  split at h
  case h_2 => cases h
  rename_i c t e
  split at h'
  case h_2 => cases h'
  rename_i c' t' e'
  dsimp only at h h'
  split at h
  case isFalse => cases h
  split at h'
  case isFalse => cases h'
  obtain ⟨h1, h2⟩ := take_some e
  obtain ⟨h3, h4⟩ := take_some e'
  have g : leNat c = x ∧ t = r := by cases h; exact ⟨rfl, rfl⟩
  have g' : leNat c' = x ∧ t' = r' := by cases h'; exact ⟨rfl, rfl⟩
  have := leNat_inj (h2.trans h4.symm) (g.1.trans g'.1.symm)
  exact ⟨c, by rw [h1, g.2], by rw [h3, g'.2, this]⟩

theorem inj_vec {α : Type} {p : Dec α} (hp : Inj p) (lim item : Nat) : Inj (Dec.vec lim item p) :=
  inj_bnd List.length (inj_count lim item) (fun n => many_length n) fun n => inj_many hp n

theorem inj_opening (db : Nat) : Inj (Dec.opening db) :=
  inj_bnd OpeningAt.base (inj_vec inj_gf _ _) (fun _ => always_bnd fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_bnd OpeningAt.ext (inj_vec inj_ext _ _) (fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_fmap OpeningAt.sibs (inj_vec (inj_take db) _ _) fun _ => rfl

theorem inj_canopy (db : Nat) : Inj (Dec.canopy db) :=
  inj_bnd List.length (inj_count _ _)
    (fun n => by
      by_cases h : n = 0
      · simp only [h, ite_true]; exact fun _ _ _ e => by cases e
      · simp only [h, ite_false]; exact many_length n)
    fun n => by
      by_cases h : n = 0
      · simp only [h, ite_true]; exact fun _ _ _ _ _ e => by cases e
      · simp only [h, ite_false]; exact inj_many (inj_take db) n

theorem inj_body (dw : Nat) : Inj (body dw) :=
  inj_bnd ProofAt.lanes (inj_vec (inj_many inj_ext 64) _ _)
    (fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ =>
      always_bnd fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_bnd ProofAt.sumcheck (inj_vec inj_pair _ _)
    (fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ =>
      always_fmap fun _ => rfl) fun _ =>
  inj_bnd ProofAt.terms (inj_vec inj_pair _ _)
    (fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_bnd ProofAt.roots (inj_vec (inj_take _) _ _)
    (fun _ => always_bnd fun _ => always_bnd fun _ => always_bnd fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_bnd ProofAt.final (inj_vec inj_ext _ _) (fun _ => always_bnd fun _ => always_bnd fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_bnd ProofAt.openings (inj_vec (inj_opening _) _ _) (fun _ => always_bnd fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_bnd ProofAt.nonce inj_word (fun _ => always_fmap fun _ => rfl) fun _ =>
  inj_fmap ProofAt.canopies (inj_vec (inj_canopy _) _ _) fun _ => rfl

/-- **An opening has one encoding**: two byte strings that decode to the same proof are the same. -/
theorem decodeProof_inj (dw : Nat) (a b : Bytes) (pf : Proof) (ha : decodeProof (8 * dw) a = some pf)
    (hb : decodeProof (8 * dw) b = some pf) : a = b := by
  have whole : ∀ s, decodeProof (8 * dw) s = some pf → body dw s = some (pf, []) := fun s h => by
    rw [decodeProof_body] at h
    split at h
    · rename_i e; cases h; exact e
    · cases h
  obtain ⟨c, h1, h2⟩ := inj_body dw _ _ _ _ _ (whole a ha) (whole b hb)
  rw [h1, h2]

/-! ## Bytes that are not an opening -/

/-- The words `ws` as bytes. -/
def ofWords (ws : List Nat) : Bytes := ws.flatMap le64

/-- The parser's verdict on `b`, digests of `32` bytes, from an empty table. -/
def verdict (b : Bytes) : UInt64 := Ops.tab (parse 4 (show Mt b from fun _ => 0)) 0

theorem verdict_eq (b : Bytes) (h : b.length < 2 ^ 64) : verdict b = if (decodeProof 32 b).isSome then 1 else 0 :=
  parse_iff b 4 h (by decide) (by decide) _

/-- One inner root, no other list, an opening with one base symbol and one sibling, nonce `9`. -/
def small : List Nat := [0, 0, 0, 1, 1, 2, 3, 4, 0, 1, 1, 7, 0, 1, 5, 6, 7, 8, 9, 0]

/-- The small proof is accepted. -/
#tooth small_ok : verdict (ofWords small) = 1 := (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)
/-- A word after the proof is refused. -/
#tooth trailing_word : verdict (ofWords (small ++ [0])) = 0 := (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)
/-- A byte after the proof is refused. -/
#tooth trailing_byte : verdict (ofWords small ++ [0]) = 0 := (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)
/-- The proof cut short after any of its words is refused: the root's, the opening's symbol, its sibling,
the nonce and the canopies' count each missing. -/
#tooth truncated : ∀ k, k < 20 → verdict (ofWords (small.take k)) = 0 := fun k hk =>
  (verdict_eq _ ((show ∀ k, k < 20 → (ofWords (small.take k)).length < 2 ^ 64 by decide +kernel) k hk)).trans
    ((show ∀ k, k < 20 → (if (decodeProof 32 (ofWords (small.take k))).isSome then (1 : UInt64) else 0) = 0 by
      decide +kernel) k hk)
/-- A count of siblings, `2^62`, whose words, `2^64`, are `0` modulo `2^64`, is refused. -/
#tooth wrapping_count : verdict (ofWords ((small.take 13) ++ [2 ^ 62, 9, 0])) = 0 :=
  (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)
/-- A count that would wrap the position back into the bytes is refused. -/
#tooth wrapping_position : verdict (ofWords (small.set 13 (2 ^ 64 - 1))) = 0 :=
  (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)
/-- Two canopies of a digest each are accepted. -/
#tooth canopies_ok : verdict (ofWords (small.take 19 ++ [2, 1, 1, 2, 3, 4, 1, 1, 2, 3, 4])) = 1 :=
  (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)
/-- An empty canopy before one of two digests is refused. -/
#tooth empty_canopy : verdict (ofWords (small.take 19 ++ [2, 0, 2, 1, 2, 3, 4, 1, 2, 3, 4])) = 0 :=
  (verdict_eq _ (by decide +kernel)).trans (by decide +kernel)

/-- Replacing the first lane by the empty list cannot be hidden by zero defaults. -/
#tooth short_lane_refused : ∀ (b : Bytes) (dw : UInt64) (T : Mt b) (pf : Proof),
    valAt T 0 0 ≠ bad → ¬ Reads b dw T {pf with lanes := [] :: pf.lanes.drop 1} :=
  fun _ _ _ _ live h => live ((h.bad_iff 0 0).2 rfl)

#assert_std_axioms decodeProof_eq parse_iff parse_reads decodeProof_inj proofValue?_getD Reads.bad_iff
  Reads.pext short_lane_refused

end Dsig.Verifier.BinPcsBytesCSound

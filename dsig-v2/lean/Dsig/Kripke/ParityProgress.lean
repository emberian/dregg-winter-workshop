
/-!
# `Dsig.Kripke.ParityProgress` — Jurdziński small progress measures as a flat certificate

A parity game is `G = (V, owner, prio : V → Fin d, succ)`. The convention is **max-parity**:
Player `even` wins a play when the highest priority seen infinitely often is even.

A progress value is either `⊤` (`none`) or a tuple with one component per *odd* priority below
`d`. There are `d / 2` of them; component `k` stands for odd priority `2 * k + 1` and is bounded
by `n k` (the number of vertices of that priority, in Jurdziński's small measures). Truncating at
priority `p` keeps the components `k ≥ p / 2`, i.e. the odd priorities `≥ p`; the highest index is
the most significant.

Contents.
1. `lexLt` / `lexEq`: truncated lexicographic comparison, and the mixed-radix packing `packR`
   which turns it into one integer comparison (`lexLt_iff_pack`, `lexEq_iff_pack`,
   `packR_lt_radixProd`).
2. `Prog`, `Valid`: the progress relation `ρ v ▷_p ρ u` and validity of a measure.
3. `progressMeasure_winning`: a valid measure yields a memoryless strategy `strat G ρ` for `even`
   that is legal on the region `ρ ≠ ⊤`, keeps every consistent play inside that region, and wins
   there. Winning is stated three ways: no odd priority is the limsup of a consistent infinite
   play (`no_odd_limsup`), the number of occurrences of an odd `p` on a segment whose priorities
   stay `≤ p` is below `∏ (n k + 1)` over the odd priorities `≥ p` (`segment_bound`,
   `occ_lt_radixProd`), and every consistent cycle has even maximum priority
   (`cycle_odd_dominated`, `cycle_max_even`).
   `no_odd_limsup` is in negative form: that *some* priority is the limsup of an arbitrary
   sequence in `Fin d` is not constructively provable, while "no odd priority is" is.
4. `packing_single_inequality`, `prog_iff_word`: in base `B = 1 + max n k` with
   `B ^ ⌈d/2⌉ < 2 ^ W` the whole tuple is one `W`-bit word per vertex and `▷_p` is a single
   comparison of two words shifted by `B ^ (p / 2)`.
5. `evenLoop_valid`: the even self-loop carries a valid measure below `⊤`.
6. `falsifier_nonstrict_odd_admits_losing_self_loop`: with a non-strict comparison at odd priorities
   the one-vertex odd self-loop is certified although `even` loses it.
-/

namespace Dsig.Kripke.ParityProgress

set_option autoImplicit false

/-! ## 1. Truncated lexicographic order and mixed-radix packing -/

/-- `a <_lex b` on the index range `[t, e)`, highest index most significant. -/
def lexLt (a b : Nat → Nat) (t e : Nat) : Prop :=
  ∃ i, i < e ∧ (t ≤ i ∧ a i < b i ∧ ∀ j, j < e → i < j → a j = b j)

/-- `a` and `b` agree on the index range `[t, e)`. -/
def lexEq (a b : Nat → Nat) (t e : Nat) : Prop :=
  ∀ j, j < e → t ≤ j → a j = b j

instance (a b : Nat → Nat) (t e : Nat) : Decidable (lexLt a b t e) :=
  inferInstanceAs (Decidable (∃ i, i < e ∧ (t ≤ i ∧ a i < b i ∧ ∀ j, j < e → i < j → a j = b j)))

instance (a b : Nat → Nat) (t e : Nat) : Decidable (lexEq a b t e) :=
  inferInstanceAs (Decidable (∀ j, j < e → t ≤ j → a j = b j))

theorem lexLt_irrefl (a : Nat → Nat) (t e : Nat) : ¬ lexLt a a t e :=
  fun ⟨_, _, _, h, _⟩ => Nat.lt_irrefl _ h

/-- Truncating higher is coarser. -/
theorem lexLe_mono {a b : Nat → Nat} {t t' e : Nat} (htt : t ≤ t')
    (h : lexLt a b t e ∨ lexEq a b t e) : lexLt a b t' e ∨ lexEq a b t' e := by
  rcases h with ⟨i, hi, _, hlt, heq⟩ | h
  · rcases Nat.lt_or_ge i t' with h1 | h1
    · exact Or.inr (fun j hj htj => heq j hj (Nat.lt_of_lt_of_le h1 htj))
    · exact Or.inl ⟨i, hi, h1, hlt, heq⟩
  · exact Or.inr (fun j hj htj => h j hj (Nat.le_trans htt htj))

theorem lex_trichotomy (a b : Nat → Nat) :
    ∀ (len t e : Nat), e = t + len → lexLt a b t e ∨ lexEq a b t e ∨ lexLt b a t e := by
  intro len
  induction len with
  | zero =>
    intro t e he
    exact Or.inr (Or.inl (fun j hj htj => by omega))
  | succ len ih =>
    intro t e he
    rcases ih (t + 1) e (by omega) with ⟨i, hi, hti, hlt, heq⟩ | h | ⟨i, hi, hti, hlt, heq⟩
    · exact Or.inl ⟨i, hi, by omega, hlt, heq⟩
    · rcases Nat.lt_trichotomy (a t) (b t) with h1 | h1 | h1
      · exact Or.inl ⟨t, by omega, Nat.le_refl _, h1, fun j hj hij => h j hj hij⟩
      · refine Or.inr (Or.inl (fun j hj htj => ?_))
        rcases Nat.eq_or_lt_of_le htj with h2 | h2
        · rw [← h2]; exact h1
        · exact h j hj h2
      · exact Or.inr (Or.inr ⟨t, by omega, Nat.le_refl _, h1, fun j hj hij => (h j hj hij).symm⟩)
    · exact Or.inr (Or.inr ⟨i, hi, by omega, hlt, heq⟩)

/-- Mixed-radix value of the digits `a t, …, a (t + len - 1)`; digit `k` has radix `r k` and
`a t` is the least significant. -/
def packR (r a : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | t, len + 1 => a t + r t * packR r a (t + 1) len

/-- `∏_{k ∈ [t, t + len)} r k`. -/
def radixProd (r : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | t, len + 1 => r t * radixProd r (t + 1) len

private theorem ifPos {c : Prop} [inst : Decidable c] {α : Sort _} {t e : α} (hc : c) :
    (if c then t else e) = t :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

private theorem ifNeg {c : Prop} [inst : Decidable c] {α : Sort _} {t e : α} (hc : ¬ c) :
    (if c then t else e) = e :=
  match inst with
  | isTrue h => absurd h hc
  | isFalse _ => rfl

private theorem step_lt {x y R P Q : Nat} (hx : x < R) (h : P < Q) : x + R * P < y + R * Q := by
  have h1 : R * (P + 1) ≤ R * Q := Nat.mul_le_mul_left R h
  rw [Nat.mul_succ] at h1
  omega

theorem packR_lt_radixProd (r a : Nat → Nat) :
    ∀ (len t : Nat), (∀ k, t ≤ k → k < t + len → a k < r k) →
      packR r a t len < radixProd r t len := by
  intro len
  induction len with
  | zero => intro t _; exact Nat.zero_lt_one
  | succ len ih =>
    intro t ha
    have h0 := ha t (Nat.le_refl _) (by omega)
    have h1 := ih (t + 1) (fun k h1 h2 => ha k (by omega) (by omega))
    have h2 : r t * (packR r a (t + 1) len + 1) ≤ r t * radixProd r (t + 1) len :=
      Nat.mul_le_mul_left _ h1
    rw [Nat.mul_succ] at h2
    simp only [packR, radixProd]
    omega

theorem packR_eq_of_lexEq (r : Nat → Nat) {a b : Nat → Nat} :
    ∀ (len t e : Nat), e = t + len → lexEq a b t e → packR r a t len = packR r b t len := by
  intro len
  induction len with
  | zero => intro t e _ _; rfl
  | succ len ih =>
    intro t e he h
    simp only [packR]
    rw [h t (by omega) (Nat.le_refl _), ih (t + 1) e (by omega) (fun j hj htj => h j hj (by omega))]

theorem packR_lt_of_lexLt (r : Nat → Nat) {a b : Nat → Nat} :
    ∀ (len t e : Nat), e = t + len → (∀ k, t ≤ k → k < e → a k < r k) →
      lexLt a b t e → packR r a t len < packR r b t len := by
  intro len
  induction len with
  | zero =>
    intro t e he _ h
    obtain ⟨i, hi, hti, _⟩ := h
    omega
  | succ len ih =>
    intro t e he ha h
    obtain ⟨i, hi, hti, hlt, heq⟩ := h
    simp only [packR]
    rcases Nat.eq_or_lt_of_le hti with h0 | h0
    · subst h0
      rw [packR_eq_of_lexEq r len (t + 1) e (by omega) (fun j hj htj => heq j hj htj)]
      omega
    · have I := ih (t + 1) e (by omega) (fun k h1 h2 => ha k (by omega) h2) ⟨i, hi, h0, hlt, heq⟩
      exact step_lt (ha t (Nat.le_refl _) (by omega)) I

/-- Truncated strict lexicographic comparison is one integer comparison of packed values. -/
theorem lexLt_iff_pack (r : Nat → Nat) {a b : Nat → Nat} {t e len : Nat} (he : e = t + len)
    (ha : ∀ k, t ≤ k → k < e → a k < r k) (hb : ∀ k, t ≤ k → k < e → b k < r k) :
    lexLt a b t e ↔ packR r a t len < packR r b t len := by
  refine ⟨packR_lt_of_lexLt r len t e he ha, fun h => ?_⟩
  rcases lex_trichotomy a b len t e he with h1 | h1 | h1
  · exact h1
  · rw [packR_eq_of_lexEq r len t e he h1] at h
    exact absurd h (Nat.lt_irrefl _)
  · have := packR_lt_of_lexLt r len t e he hb h1
    omega

/-- Agreement on the truncated range is equality of packed values. -/
theorem lexEq_iff_pack (r : Nat → Nat) {a b : Nat → Nat} {t e len : Nat} (he : e = t + len)
    (ha : ∀ k, t ≤ k → k < e → a k < r k) (hb : ∀ k, t ≤ k → k < e → b k < r k) :
    lexEq a b t e ↔ packR r a t len = packR r b t len := by
  refine ⟨packR_eq_of_lexEq r len t e he, fun h => ?_⟩
  rcases lex_trichotomy a b len t e he with h1 | h1 | h1
  · have := packR_lt_of_lexLt r len t e he ha h1
    omega
  · exact h1
  · have := packR_lt_of_lexLt r len t e he hb h1
    omega

/-! ## 2. Parity games, progress values and valid measures -/

inductive Player where
  | even
  | odd
  deriving DecidableEq

structure ParityGame (V : Type) (d : Nat) where
  owner : V → Player
  prio : V → Fin d
  succ : V → List V

/-- A non-`⊤` progress value: component `k < h` belongs to odd priority `2 * k + 1` and is at
most `n k`. -/
structure Tuple (h : Nat) (n : Nat → Nat) where
  val : Nat → Nat
  bound : ∀ k, k < h → val k ≤ n k

/-- Progress values; `none` is `⊤`. -/
abbrev ProgressVal (h : Nat) (n : Nat → Nat) := Option (Tuple h n)

/-- `Prog p x y` is `x ▷_p y`: `x ≥_p y`, strictly when `p` is odd; `⊤ ▷_p y` always holds and
nothing below `⊤` dominates `⊤`. -/
def Prog {h : Nat} {n : Nat → Nat} (p : Nat) : ProgressVal h n → ProgressVal h n → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b =>
    if p % 2 = 1 then lexLt b.val a.val (p / 2) h
    else lexLt b.val a.val (p / 2) h ∨ lexEq b.val a.val (p / 2) h

instance {h : Nat} {n : Nat → Nat} (p : Nat) (x y : ProgressVal h n) : Decidable (Prog p x y) :=
  match x, y with
  | none, _ => isTrue trivial
  | some _, none => isFalse (fun f => f)
  | some a, some b =>
    inferInstanceAs (Decidable (if p % 2 = 1 then lexLt b.val a.val (p / 2) h
      else lexLt b.val a.val (p / 2) h ∨ lexEq b.val a.val (p / 2) h))

/-- `ρ` is a progress measure: `even` has one progressing successor, every successor of an `odd`
vertex progresses. -/
def Valid {V : Type} {d : Nat} {n : Nat → Nat} (G : ParityGame V d)
    (ρ : V → ProgressVal (d / 2) n) : Prop :=
  (∀ v, G.owner v = Player.even → ∃ u, u ∈ G.succ v ∧ Prog (G.prio v).val (ρ v) (ρ u)) ∧
  (∀ v, G.owner v = Player.odd → ∀ u, u ∈ G.succ v → Prog (G.prio v).val (ρ v) (ρ u))

/-- The memoryless strategy read off a measure: the first progressing successor. -/
def strat {V : Type} {d : Nat} {n : Nat → Nat} (G : ParityGame V d)
    (ρ : V → ProgressVal (d / 2) n) (v : V) : V :=
  ((G.succ v).find? (fun u => decide (Prog (G.prio v).val (ρ v) (ρ u)))).getD v

/-- `u` is a move from `v` consistent with `σ`: `even` follows `σ`, `odd` moves freely. -/
def Step {V : Type} {d : Nat} (G : ParityGame V d) (σ : V → V) (v u : V) : Prop :=
  (G.owner v = Player.even → u = σ v) ∧ (G.owner v = Player.odd → u ∈ G.succ v)

/-- Radix of component `k` in Jurdziński's bound. -/
def rad (n : Nat → Nat) : Nat → Nat := fun k => n k + 1

/-- Packed truncation at priority `p` (`0` for `⊤`, which never occurs inside the region). -/
def packP {h : Nat} {n : Nat → Nat} (p : Nat) : ProgressVal h n → Nat
  | none => 0
  | some a => packR (rad n) a.val (p / 2) (h - p / 2)

section Measure

variable {h : Nat} {n : Nat → Nat}

theorem prog_some_odd {p : Nat} {a b : Tuple h n} (hp : p % 2 = 1)
    (hP : Prog p (some a) (some b)) : lexLt b.val a.val (p / 2) h := by
  have hP' : (if p % 2 = 1 then lexLt b.val a.val (p / 2) h
      else lexLt b.val a.val (p / 2) h ∨ lexEq b.val a.val (p / 2) h) := hP
  rw [ifPos hp] at hP'
  exact hP'

theorem prog_some_le {p : Nat} {a b : Tuple h n} (hP : Prog p (some a) (some b)) :
    lexLt b.val a.val (p / 2) h ∨ lexEq b.val a.val (p / 2) h := by
  have hP' : (if p % 2 = 1 then lexLt b.val a.val (p / 2) h
      else lexLt b.val a.val (p / 2) h ∨ lexEq b.val a.val (p / 2) h) := hP
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [ifNeg (by omega)] at hP'
    exact hP'
  · rw [ifPos hp] at hP'
    exact Or.inl hP'

private theorem tuple_lt_rad (a : Tuple h n) (t : Nat) :
    ∀ k, t ≤ k → k < h → a.val k < rad n k :=
  fun k _ hk => Nat.lt_succ_of_le (a.bound k hk)

theorem packP_lt_radixProd (p : Nat) (a : Tuple h n) :
    packP p (some a) < radixProd (rad n) (p / 2) (h - p / 2) :=
  packR_lt_radixProd (rad n) a.val _ _
    (fun k h1 h2 => tuple_lt_rad a (p / 2) k h1 (by omega))

/-- Progress at a priority `q ≤ p` never raises the packed truncation at `p`, and never leaves
the region below `⊤`. -/
theorem prog_pack_le {q p : Nat} (hqp : q ≤ p) {x y : ProgressVal h n} (hx : x ≠ none)
    (hP : Prog q x y) : y ≠ none ∧ packP p y ≤ packP p x := by
  cases x with
  | none => exact absurd rfl hx
  | some a =>
    cases y with
    | none => exact False.elim hP
    | some b =>
      refine ⟨fun hn => (by cases hn), ?_⟩
      have hle := lexLe_mono (show q / 2 ≤ p / 2 by omega) (prog_some_le hP)
      rcases Nat.lt_or_ge h (p / 2) with hh | hh
      · have e : h - p / 2 = 0 := by omega
        simp only [packP, e, packR]
        exact Nat.le_refl _
      · have he : h = p / 2 + (h - p / 2) := by omega
        rcases hle with h1 | h1
        · exact Nat.le_of_lt (packR_lt_of_lexLt (rad n) _ _ _ he (tuple_lt_rad b _) h1)
        · exact Nat.le_of_eq (packR_eq_of_lexEq (rad n) _ _ _ he h1)

/-- Progress at an odd priority strictly lowers the packed truncation at that priority. -/
theorem prog_pack_lt {p : Nat} (hp : p % 2 = 1) {x y : ProgressVal h n} (hx : x ≠ none)
    (hP : Prog p x y) : packP p y < packP p x := by
  cases x with
  | none => exact absurd rfl hx
  | some a =>
    cases y with
    | none => exact False.elim hP
    | some b =>
      have hlt := prog_some_odd hp hP
      have hh : p / 2 ≤ h := by
        obtain ⟨i, hi, hti, _⟩ := hlt
        omega
      exact packR_lt_of_lexLt (rad n) _ _ _ (show h = p / 2 + (h - p / 2) by omega)
        (tuple_lt_rad b _) hlt

end Measure

/-! ## 3. Soundness: a valid measure is a winning certificate for `even` -/

section Soundness

variable {V : Type} {d : Nat} {n : Nat → Nat}

theorem strat_spec {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n} (hV : Valid G ρ)
    {v : V} (ho : G.owner v = Player.even) :
    strat G ρ v ∈ G.succ v ∧ Prog (G.prio v).val (ρ v) (ρ (strat G ρ v)) := by
  obtain ⟨u, hu, hP⟩ := hV.1 v ho
  cases hf : (G.succ v).find? (fun u => decide (Prog (G.prio v).val (ρ v) (ρ u))) with
  | none =>
    have := List.find?_eq_none.mp hf u hu
    exact absurd (decide_eq_true hP) this
  | some w =>
    have e : strat G ρ v = w := by unfold strat; rw [hf]; rfl
    rw [e]
    have hw : (fun u => decide (Prog (G.prio v).val (ρ v) (ρ u))) w = true :=
      List.find?_some (p := fun u => decide (Prog (G.prio v).val (ρ v) (ρ u))) hf
    exact ⟨List.mem_of_find?_eq_some hf, of_decide_eq_true hw⟩

theorem step_prog {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n} (hV : Valid G ρ)
    {v u : V} (hs : Step G (strat G ρ) v u) : Prog (G.prio v).val (ρ v) (ρ u) := by
  cases ho : G.owner v with
  | even =>
    rw [hs.1 ho]
    exact (strat_spec hV ho).2
  | odd => exact hV.2 v ho u (hs.2 ho)

/-- The region `ρ ≠ ⊤` is closed under consistent moves. -/
theorem region_closed {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n} (hV : Valid G ρ)
    {v u : V} (hv : ρ v ≠ none) (hs : Step G (strat G ρ) v u) : ρ u ≠ none :=
  (prog_pack_le (Nat.le_refl _) hv (step_prog hV hs)).1

/-- Number of positions `k ∈ [N, N + L)` of the play `π` with priority exactly `p`. -/
def occ (G : ParityGame V d) (π : Nat → V) (p N : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => occ G π p N L + (if (G.prio (π (N + L))).val = p then 1 else 0)

/-- Quantitative core: on a consistent segment that starts in the region and whose priorities
stay `≤ p` (`p` odd), every occurrence of `p` costs one unit of the packed truncation. -/
theorem segment_bound {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n} (hV : Valid G ρ)
    (π : Nat → V) (p : Nat) (hp : p % 2 = 1) (N : Nat) :
    ∀ L : Nat, ρ (π N) ≠ none →
      (∀ k, N ≤ k → k < N + L → Step G (strat G ρ) (π k) (π (k + 1))) →
      (∀ k, N ≤ k → k < N + L → (G.prio (π k)).val ≤ p) →
      ρ (π (N + L)) ≠ none ∧ occ G π p N L + packP p (ρ (π (N + L))) ≤ packP p (ρ (π N)) := by
  intro L
  induction L with
  | zero =>
    intro hreg _ _
    exact ⟨hreg, Nat.le_of_eq (Nat.zero_add _)⟩
  | succ L ih =>
    intro hreg hstep hle
    obtain ⟨h1, h2⟩ := ih hreg (fun k a b => hstep k a (by omega)) (fun k a b => hle k a (by omega))
    have P := step_prog hV (hstep (N + L) (by omega) (by omega))
    have ⟨h3, h4⟩ := prog_pack_le (p := p) (hle (N + L) (by omega) (by omega)) h1 P
    refine ⟨h3, ?_⟩
    show occ G π p N L + (if (G.prio (π (N + L))).val = p then 1 else 0)
        + packP p (ρ (π (N + L + 1))) ≤ packP p (ρ (π N))
    by_cases heq : (G.prio (π (N + L))).val = p
    · rw [ifPos heq]
      rw [heq] at P
      have := prog_pack_lt hp h1 P
      omega
    · rw [ifNeg heq]
      omega

/-- Jurdziński's bound: fewer than `∏ (n k + 1)` occurrences, the product ranging over the odd
priorities `≥ p`. -/
theorem occ_lt_radixProd {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n} (hV : Valid G ρ)
    (π : Nat → V) (p : Nat) (hp : p % 2 = 1) (N L : Nat) (hreg : ρ (π N) ≠ none)
    (hstep : ∀ k, N ≤ k → k < N + L → Step G (strat G ρ) (π k) (π (k + 1)))
    (hle : ∀ k, N ≤ k → k < N + L → (G.prio (π k)).val ≤ p) :
    occ G π p N L < radixProd (rad n) (p / 2) (d / 2 - p / 2) := by
  have h1 := (segment_bound hV π p hp N L hreg hstep hle).2
  cases hx : ρ (π N) with
  | none => exact absurd hx hreg
  | some a =>
    rw [hx] at h1
    have := packP_lt_radixProd p a
    omega

/-- No odd priority is the highest priority occurring infinitely often on a consistent play that
starts in the region. -/
theorem no_odd_limsup {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n} (hV : Valid G ρ)
    (π : Nat → V) (h0 : ρ (π 0) ≠ none)
    (hstep : ∀ k, Step G (strat G ρ) (π k) (π (k + 1))) (p : Nat) (hp : p % 2 = 1) :
    ¬ ((∀ N, ∃ k, N ≤ k ∧ (G.prio (π k)).val = p) ∧
        ∃ N, ∀ k, N ≤ k → (G.prio (π k)).val ≤ p) := by
  intro ⟨hinf, N, hN⟩
  have hreg : ∀ k, ρ (π k) ≠ none := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact region_closed hV ih (hstep k)
  have descend : ∀ k, N ≤ k →
      ∃ k2, N ≤ k2 ∧ packP p (ρ (π k2)) < packP p (ρ (π k)) := by
    intro k hk
    obtain ⟨k', hkk', hpk⟩ := hinf k
    have S := (segment_bound hV π p hp k (k' - k + 1) (hreg k) (fun j _ _ => hstep j)
      (fun j hj _ => hN j (by omega))).2
    have e : k + (k' - k) = k' := by omega
    have hocc : occ G π p k (k' - k + 1)
        = occ G π p k (k' - k) + (if (G.prio (π (k + (k' - k)))).val = p then 1 else 0) := rfl
    rw [e, ifPos hpk] at hocc
    exact ⟨k + (k' - k + 1), by omega, by omega⟩
  have key : ∀ c k, N ≤ k → packP p (ρ (π k)) ≤ c → False := by
    intro c
    induction c with
    | zero =>
      intro k hk hc
      obtain ⟨k2, _, h2⟩ := descend k hk
      omega
    | succ c ih =>
      intro k hk hc
      obtain ⟨k2, hk2, h2⟩ := descend k hk
      exact ih k2 hk2 (by omega)
  exact key _ N (Nat.le_refl _) (Nat.le_refl _)

private theorem idx_congr {α : Type} (c : List α) {i j : Nat} (hi : i < c.length)
    (hj : j < c.length) (h : i = j) : c[i] = c[j] := by
  subst h
  rfl

/-- On every consistent cycle through the region, each odd priority is strictly dominated by
another priority on the cycle. -/
theorem cycle_odd_dominated {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n}
    (hV : Valid G ρ) (c : List V) (hpos : 0 < c.length) (h0 : ρ c[0] ≠ none)
    (hstep : ∀ (i : Nat) (hi : i < c.length),
      Step G (strat G ρ) c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ hpos)))
    (i : Nat) (hi : i < c.length) (hodd : (G.prio c[i]).val % 2 = 1) :
    ∃ j : Fin c.length, (G.prio c[i]).val < (G.prio c[j.val]).val := by
  apply Decidable.byContradiction
  intro hno
  have hle : ∀ (j : Nat) (hj : j < c.length), (G.prio c[j]).val ≤ (G.prio c[i]).val :=
    fun j hj => Nat.le_of_not_lt (fun hlt => hno ⟨⟨j, hj⟩, hlt⟩)
  let π : Nat → V := fun k => c[k % c.length]'(Nat.mod_lt _ hpos)
  refine no_odd_limsup hV π ?_ ?_ _ hodd ⟨?_, 0, fun k _ => hle _ _⟩
  · have E : π 0 = c[0] := idx_congr c _ _ (Nat.zero_mod _)
    rw [E]
    exact h0
  · intro k
    have E : π (k + 1) = c[(k % c.length + 1) % c.length]'(Nat.mod_lt _ hpos) :=
      idx_congr c _ _ (Nat.mod_add_mod k c.length 1).symm
    rw [E]
    exact hstep (k % c.length) (Nat.mod_lt _ hpos)
  · intro N
    refine ⟨i + c.length * N, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_left N hpos
      omega
    · have E : π (i + c.length * N) = c[i] :=
        idx_congr c _ _ (by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hi)
      rw [E]

/-- Maximum priority on a list of vertices (`0` for the empty list). -/
def maxPrio (G : ParityGame V d) (c : List V) : Nat :=
  c.foldr (fun v m => max (G.prio v).val m) 0

theorem le_maxPrio (G : ParityGame V d) :
    ∀ (c : List V) (v : V), v ∈ c → (G.prio v).val ≤ maxPrio G c := by
  intro c
  induction c with
  | nil => intro v hv; exact absurd hv List.not_mem_nil
  | cons w tl ih =>
    intro v hv
    show (G.prio v).val ≤ max (G.prio w).val (maxPrio G tl)
    rcases List.mem_cons.mp hv with h1 | h1
    · rw [h1]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih v h1) (Nat.le_max_right _ _)

theorem maxPrio_attained (G : ParityGame V d) :
    ∀ (c : List V), c ≠ [] → ∃ v, v ∈ c ∧ maxPrio G c = (G.prio v).val := by
  intro c
  induction c with
  | nil => intro h; exact absurd rfl h
  | cons w tl ih =>
    intro _
    show ∃ v, v ∈ w :: tl ∧ max (G.prio w).val (maxPrio G tl) = (G.prio v).val
    cases tl with
    | nil => exact ⟨w, List.mem_cons_self, Nat.max_eq_left (Nat.zero_le _)⟩
    | cons x tl' =>
      obtain ⟨v, hv, e⟩ := ih (List.cons_ne_nil _ _)
      rcases Nat.le_total (maxPrio G (x :: tl')) (G.prio w).val with h1 | h1
      · exact ⟨w, List.mem_cons_self, Nat.max_eq_left h1⟩
      · exact ⟨v, List.mem_cons_of_mem _ hv, by rw [Nat.max_eq_right h1]; exact e⟩

/-- Every consistent cycle through the region has even maximum priority. -/
theorem cycle_max_even {G : ParityGame V d} {ρ : V → ProgressVal (d / 2) n}
    (hV : Valid G ρ) (c : List V) (hpos : 0 < c.length) (h0 : ρ c[0] ≠ none)
    (hstep : ∀ (i : Nat) (hi : i < c.length),
      Step G (strat G ρ) c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ hpos))) :
    maxPrio G c % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (maxPrio G c) with h | h
  · exact h
  · obtain ⟨v, hv, e⟩ := maxPrio_attained G c (List.ne_nil_of_length_pos hpos)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨j, hj⟩ := cycle_odd_dominated hV c hpos h0 hstep i hi (e ▸ h)
    have := le_maxPrio G c c[j.val] (List.getElem_mem j.isLt)
    omega

/-- **Soundness of progress measures.** A valid measure gives `even` the memoryless strategy
`strat G ρ`, which from every vertex with `ρ ≠ ⊤` (1) only uses edges of the game, (2) keeps
every consistent play inside the region, (3) lets no odd priority be the limsup of a consistent
infinite play, (4) bounds the occurrences of an odd `p` on a segment with priorities `≤ p` by
the packed measure, hence by `∏ (n k + 1)` over the odd priorities `≥ p`, and (5) makes every
consistent cycle have even maximum priority. -/
theorem progressMeasure_winning (G : ParityGame V d) (ρ : V → ProgressVal (d / 2) n)
    (hV : Valid G ρ) :
    ∃ σ : V → V,
      (∀ v, G.owner v = Player.even → ρ v ≠ none → σ v ∈ G.succ v) ∧
      (∀ v u, ρ v ≠ none → Step G σ v u → ρ u ≠ none) ∧
      (∀ π : Nat → V, ρ (π 0) ≠ none → (∀ k, Step G σ (π k) (π (k + 1))) →
        ∀ p, p % 2 = 1 →
          ¬ ((∀ N, ∃ k, N ≤ k ∧ (G.prio (π k)).val = p) ∧
              ∃ N, ∀ k, N ≤ k → (G.prio (π k)).val ≤ p)) ∧
      (∀ (π : Nat → V) (p : Nat), p % 2 = 1 → ∀ N L : Nat, ρ (π N) ≠ none →
        (∀ k, N ≤ k → k < N + L → Step G σ (π k) (π (k + 1))) →
        (∀ k, N ≤ k → k < N + L → (G.prio (π k)).val ≤ p) →
          occ G π p N L + packP p (ρ (π (N + L))) ≤ packP p (ρ (π N)) ∧
          occ G π p N L < radixProd (rad n) (p / 2) (d / 2 - p / 2)) ∧
      (∀ (c : List V) (hpos : 0 < c.length), ρ c[0] ≠ none →
        (∀ (i : Nat) (hi : i < c.length),
          Step G σ c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ hpos))) →
          (∀ (i : Nat) (hi : i < c.length), (G.prio c[i]).val % 2 = 1 →
            ∃ j : Fin c.length, (G.prio c[i]).val < (G.prio c[j.val]).val) ∧
          maxPrio G c % 2 = 0) :=
  ⟨strat G ρ,
    fun _ ho _ => (strat_spec hV ho).1,
    fun _ _ hv hs => region_closed hV hv hs,
    fun π h0 hstep p hp => no_odd_limsup hV π h0 hstep p hp,
    fun π p hp N L hreg hstep hle =>
      ⟨(segment_bound hV π p hp N L hreg hstep hle).2,
        occ_lt_radixProd hV π p hp N L hreg hstep hle⟩,
    fun c hpos h0 hstep =>
      ⟨fun i hi hodd => cycle_odd_dominated hV c hpos h0 hstep i hi hodd,
        cycle_max_even hV c hpos h0 hstep⟩⟩

/-- info: 'Dsig.Kripke.ParityProgress.progressMeasure_winning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms progressMeasure_winning

end Soundness

/-! ## 4. Base-`B` packing: one word per vertex, one comparison per edge -/

theorem radixProd_const (B : Nat) : ∀ (len t : Nat), radixProd (fun _ => B) t len = B ^ len := by
  intro len
  induction len with
  | zero => intro _; rfl
  | succ len ih =>
    intro t
    simp only [radixProd]
    rw [ih, Nat.pow_succ, Nat.mul_comm]

/-- The low `m` digits and the remaining digits of a base-`B` word. -/
theorem packR_split (B : Nat) (a : Nat → Nat) :
    ∀ (m s len : Nat), packR (fun _ => B) a s (m + len)
      = packR (fun _ => B) a s m + B ^ m * packR (fun _ => B) a (s + m) len := by
  intro m
  induction m with
  | zero =>
    intro s len
    simp only [Nat.zero_add, packR, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  | succ m ih =>
    intro s len
    have e : m + 1 + len = (m + len) + 1 := by omega
    have e2 : s + 1 + m = s + (m + 1) := by omega
    rw [e]
    simp only [packR]
    rw [ih (s + 1) len, e2, Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm B (B ^ m)]
    omega

/-- The base-`B` word of a tuple with `d / 2` components. -/
def word (B d : Nat) (a : Nat → Nat) : Nat := packR (fun _ => B) a 0 (d / 2)

theorem word_lt_pow {B d : Nat} {a : Nat → Nat} (ha : ∀ k, k < d / 2 → a k < B) :
    word B d a < B ^ (d / 2) := by
  have := packR_lt_radixProd (fun _ => B) a (d / 2) 0 (fun k _ hk => ha k (by omega))
  rw [radixProd_const] at this
  exact this

/-- Dropping the low `t` digits of the word is the packed truncation from index `t`. -/
theorem word_div {B d : Nat} {a : Nat → Nat} (ha : ∀ k, k < d / 2 → a k < B) {t : Nat}
    (ht : t ≤ d / 2) : word B d a / B ^ t = packR (fun _ => B) a t (d / 2 - t) := by
  have lo := packR_lt_radixProd (fun _ => B) a t 0 (fun k _ hk => ha k (by omega))
  rw [radixProd_const] at lo
  have hpos : 0 < B ^ t := Nat.lt_of_le_of_lt (Nat.zero_le _) lo
  have e : word B d a
      = packR (fun _ => B) a 0 t + B ^ t * packR (fun _ => B) a (0 + t) (d / 2 - t) := by
    rw [← packR_split]
    unfold word
    rw [show t + (d / 2 - t) = d / 2 from by omega]
  rw [e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt lo, Nat.zero_add, Nat.zero_add]

/-- **Base-`B` packing lemma.** With all components below `B` and `B ^ ⌈d/2⌉ < 2 ^ W`, a tuple
is one `W`-bit word, and the truncated comparisons `>_p` and `≥_p` are each a single integer
inequality between the two words divided by `B ^ (p / 2)`. -/
theorem packing_single_inequality {B W d : Nat} (hB : 0 < B) (hW : B ^ ((d + 1) / 2) < 2 ^ W)
    (a b : Nat → Nat) (ha : ∀ k, k < d / 2 → a k < B) (hb : ∀ k, k < d / 2 → b k < B)
    (p : Nat) (hp : p ≤ d) :
    word B d a < 2 ^ W ∧ word B d b < 2 ^ W ∧
    (lexLt b a (p / 2) (d / 2) ↔ word B d b / B ^ (p / 2) < word B d a / B ^ (p / 2)) ∧
    (lexLt b a (p / 2) (d / 2) ∨ lexEq b a (p / 2) (d / 2)
      ↔ word B d b / B ^ (p / 2) ≤ word B d a / B ^ (p / 2)) := by
  have hpow : B ^ (d / 2) ≤ B ^ ((d + 1) / 2) := Nat.pow_le_pow_right hB (by omega)
  have ht : p / 2 ≤ d / 2 := by omega
  have he : d / 2 = p / 2 + (d / 2 - p / 2) := by omega
  have ha' : ∀ k, p / 2 ≤ k → k < d / 2 → a k < (fun _ : Nat => B) k := fun k _ hk => ha k hk
  have hb' : ∀ k, p / 2 ≤ k → k < d / 2 → b k < (fun _ : Nat => B) k := fun k _ hk => hb k hk
  have hlt := lexLt_iff_pack (fun _ => B) he hb' ha'
  have heq := lexEq_iff_pack (fun _ => B) he hb' ha'
  rw [word_div ha ht, word_div hb ht]
  refine ⟨Nat.lt_of_lt_of_le (word_lt_pow ha) (Nat.le_trans hpow (Nat.le_of_lt hW)),
    Nat.lt_of_lt_of_le (word_lt_pow hb) (Nat.le_trans hpow (Nat.le_of_lt hW)), hlt, ?_⟩
  constructor
  · rintro (h1 | h1)
    · exact Nat.le_of_lt (hlt.mp h1)
    · exact Nat.le_of_eq (heq.mp h1)
  · intro h1
    rcases Nat.lt_or_eq_of_le h1 with h2 | h2
    · exact Or.inl (hlt.mpr h2)
    · exact Or.inr (heq.mpr h2)

/-- info: 'Dsig.Kripke.ParityProgress.packing_single_inequality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms packing_single_inequality

/-- The progress relation on measures bounded by `m`, in base `B = m + 1`: one comparison of two
`W`-bit words, strict exactly when the priority is odd. -/
theorem prog_iff_word {d m W : Nat} {n : Nat → Nat} (hn : ∀ k, k < d / 2 → n k ≤ m)
    (hW : (m + 1) ^ ((d + 1) / 2) < 2 ^ W) (a b : Tuple (d / 2) n) (p : Nat) (hp : p ≤ d) :
    word (m + 1) d a.val < 2 ^ W ∧ word (m + 1) d b.val < 2 ^ W ∧
    (Prog p (some a) (some b) ↔
      if p % 2 = 1 then
        word (m + 1) d b.val / (m + 1) ^ (p / 2) < word (m + 1) d a.val / (m + 1) ^ (p / 2)
      else
        word (m + 1) d b.val / (m + 1) ^ (p / 2) ≤ word (m + 1) d a.val / (m + 1) ^ (p / 2)) := by
  have ha : ∀ k, k < d / 2 → a.val k < m + 1 :=
    fun k hk => Nat.lt_succ_of_le (Nat.le_trans (a.bound k hk) (hn k hk))
  have hb : ∀ k, k < d / 2 → b.val k < m + 1 :=
    fun k hk => Nat.lt_succ_of_le (Nat.le_trans (b.bound k hk) (hn k hk))
  obtain ⟨h1, h2, h3, h4⟩ :=
    packing_single_inequality (Nat.succ_pos m) hW a.val b.val ha hb p hp
  refine ⟨h1, h2, ?_⟩
  show (if p % 2 = 1 then lexLt b.val a.val (p / 2) (d / 2)
      else lexLt b.val a.val (p / 2) (d / 2) ∨ lexEq b.val a.val (p / 2) (d / 2)) ↔ _
  by_cases hodd : p % 2 = 1
  · rw [ifPos hodd, ifPos hodd]
    exact h3
  · rw [ifNeg hodd, ifNeg hodd]
    exact h4

/-- info: 'Dsig.Kripke.ParityProgress.prog_iff_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms prog_iff_word

/-! ## 5. A valid measure -/

/-- One vertex of priority `0` with a self-loop, which `even` wins. -/
def evenLoop : ParityGame Unit 2 where
  owner := fun _ => Player.even
  prio := fun _ => ⟨0, by decide⟩
  succ := fun _ => [()]

/-- The all-zero measure is valid and below `⊤` on the even self-loop. -/
theorem evenLoop_valid :
    ∃ ρ : Unit → ProgressVal (2 / 2) (fun _ => 1), Valid evenLoop ρ ∧ ρ () ≠ none := by
  refine ⟨fun _ => some ⟨fun _ => 0, fun _ _ => Nat.zero_le _⟩, ⟨?_, ?_⟩, ?_⟩
  · intro _ _
    exact ⟨(), List.mem_cons_self, Or.inr (fun _ _ _ => rfl)⟩
  · intro _ h
    exact Player.noConfusion h
  · intro hn
    cases hn

/-! ## 6. Falsifier: the comparison at an odd priority must be strict -/

/-- `Prog` with the strictness at odd priorities dropped. -/
def WeakProg {h : Nat} {n : Nat → Nat} (p : Nat) : ProgressVal h n → ProgressVal h n → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => lexLt b.val a.val (p / 2) h ∨ lexEq b.val a.val (p / 2) h

/-- `Valid` with `WeakProg` in place of `Prog`. -/
def WeakValid {V : Type} {d : Nat} {n : Nat → Nat} (G : ParityGame V d)
    (ρ : V → ProgressVal (d / 2) n) : Prop :=
  (∀ v, G.owner v = Player.even → ∃ u, u ∈ G.succ v ∧ WeakProg (G.prio v).val (ρ v) (ρ u)) ∧
  (∀ v, G.owner v = Player.odd → ∀ u, u ∈ G.succ v → WeakProg (G.prio v).val (ρ v) (ρ u))

/-- One vertex of priority `1` with a self-loop: the only play is the odd loop, `even` loses. -/
def oddLoop : ParityGame Unit 2 where
  owner := fun _ => Player.even
  prio := fun _ => ⟨1, by decide⟩
  succ := fun _ => [()]

/-- With a non-strict comparison at odd priorities the all-zero measure certifies the odd
self-loop (first conjunct) although every strategy of `even` runs the loop, whose maximum
priority is `1` (second and third conjunct). The strict relation certifies nothing there: every
valid measure is `⊤` on the vertex (fourth conjunct). -/
theorem falsifier_nonstrict_odd_admits_losing_self_loop :
    (∃ ρ : Unit → ProgressVal (2 / 2) (fun _ => 1), WeakValid oddLoop ρ ∧ ρ () ≠ none) ∧
    (∀ σ : Unit → Unit, Step oddLoop σ () ()) ∧
    maxPrio oddLoop [()] = 1 ∧
    (∀ ρ : Unit → ProgressVal (2 / 2) (fun _ => 1), Valid oddLoop ρ → ρ () = none) := by
  refine ⟨⟨fun _ => some ⟨fun _ => 0, fun _ _ => Nat.zero_le _⟩, ⟨?_, ?_⟩, ?_⟩, ?_, rfl, ?_⟩
  · intro _ _
    exact ⟨(), List.mem_cons_self, Or.inr (fun _ _ _ => rfl)⟩
  · intro _ _ _ _
    exact Or.inr (fun _ _ _ => rfl)
  · intro hn
    cases hn
  · intro σ
    exact ⟨fun _ => rfl, fun _ => List.mem_cons_self⟩
  · intro ρ hV
    obtain ⟨u, _, hP⟩ := hV.1 () rfl
    cases u
    cases hρ : ρ () with
    | none => rfl
    | some a =>
      rw [hρ] at hP
      exact absurd (prog_some_odd (by decide) hP) (lexLt_irrefl _ _ _)

/-- info: 'Dsig.Kripke.ParityProgress.falsifier_nonstrict_odd_admits_losing_self_loop' does not depend on any axioms -/
#guard_msgs in #print axioms falsifier_nonstrict_odd_admits_losing_self_loop

end Dsig.Kripke.ParityProgress

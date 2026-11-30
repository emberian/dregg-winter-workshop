import PanZk.Zkvm.Sha256XorAnd

/-! # `PanZk.Zkvm.VoleQs` — soundness of the VOLE-in-the-head + Quicksilver check

The verifier of `crates/panzk-voleith` holds, for every committed wire `i`, a key `q i` in a
field `F` of characteristic 2 (Rust: `E = GF(2^320)`), and accepts when one batched equation holds
at its key `Δ`. This file states what an accepting run means for the circuit, over any
`Lean.Grind.Field F` with `Lean.Grind.IsCharP F 2`.

**The VOLE hypothesis.** The prover's commitment determines, before `Δ` is drawn, bits `w0`
and tags `v0` such that for every `Δ` the verifier's keys are `q0 Δ i = v0 i + w0 i · Δ` on
every wire that is not derived (committed or fixed); and the Quicksilver mask key is
`qstar Δ = vstar + ustar · Δ`. This is the hypothesis `hcorr`/`hstar` of `voleqs_sound`. It is
what the GGM commitments give in the random-oracle model (the extractor reads `w0, v0` from the
oracle queries) once the consistency check has passed, and it is not proved here. `VoleQsRbr`
proves the consistency check's part (`kos_line`, `kos_round`: the passing openings lie on one
line except for a `2^-B` fraction of hash keys) and names what remains: the ROM extraction,
the PRG, the hash family's universality, and the step from that line to bit-valued `w0`.

**What is proved.**

* `keys_corr` / `bits_holds`: the verifier's derived keys (rows whose `A` or `B` reads no wire,
  computed by linearity in row order, Rust `View::wire_keys`) are correlated with the extended
  assignment `bits`, and every derived row holds on it, for rows in the order `Ordered` states
  (Rust `Circuit::parse` refuses any other).
* `Cons.key_eq`: a constraint's verifier value `q_A q_B + Δ q_C` is `a0 + a1 Δ + d Δ²` with `d`
  the constraint's defect bit.
* `quadratic_three_roots`: a polynomial `c0 + c1 X + c2 X²` with `c2 ≠ 0` has no three distinct
  roots, so `accepting_keys_le_two`: of the keys in any duplicate-free list, at most two accept
  a run whose batched defect is nonzero.
* `batch_change_one`: two batching vectors that differ in exactly the coordinate of a failing
  constraint do not both send the batched defect to zero, so for uniform `χ` the batched defect
  is zero with probability at most `1/|F|` (fix the other coordinates).
* `vole_binding`: a key opens to at most one bit at two distinct `Δ`.
* `voleqs_sound`: an accepting run at three distinct keys, with a batching vector that does not
  cancel the defects, gives an assignment satisfying every row and every claim.
* `voleqs_sha256`: for `shaCircuit` with `H_in` fixed and the 256 output forms claimed equal to
  `digest`, the same gives `digest = sha256Compress hin m` for the block `m` the prover
  committed (`blockOf` of the extracted assignment), by `sha256_xorand_sound`. Its `hord` is
  discharged by `ShaOrder.shaCircuit_ordered`, which the round theorems of `VoleQsRbr` use.

Read with the probabilities of the protocol: the prover's messages up to `A~, B~` are fixed
before `Δ`; if the extracted assignment fails a row or claim, then except with probability
`1/|F|` over `χ` the batched defect is nonzero, and then at most 2 of the `2^{n_Δ}` keys accept.
`VoleQsRbr` states these as counts over each round's challenges, from the parameter set.
-/

namespace PanZk.Zkvm.VoleQs

open PanZk.Zkvm.XorAnd PanZk.Zkvm.Sha256XorAnd
open Dsig.Emit.RealCrypto (sha256Compress)

set_option autoImplicit false

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

set_option linter.unusedSectionVars false

/-- The bit `b` in `F`. -/
def bit (b : Bool) : F := if b then 1 else 0

theorem bit_xor (a b : Bool) : (bit (a ^^ b) : F) = bit a + bit b := by
  cases a <;> cases b <;> simp [bit] <;> grind

theorem bit_and (a b : Bool) : (bit (a && b) : F) = bit a * bit b := by
  cases a <;> cases b <;> simp [bit] <;> grind

theorem bit_true_ne_zero : (bit true : F) ≠ 0 := by
  simp only [bit, ite_true]; grind

/-- The verifier's key of a form: the keys of its wires plus `c · Δ`. -/
def keyL (q : Nat → F) (Δ : F) (l : Lin) : F := l.ws.foldr (fun i acc => q i + acc) (bit l.c * Δ)

/-- The prover's tag of a form: the tags of its wires. -/
def tagL (v : Nat → F) (l : Lin) : F := l.ws.foldr (fun i acc => v i + acc) 0

/-- The VOLE correlation at wire `i`: key `=` tag `+` bit `· Δ`. -/
def Corr (q v : Nat → F) (w : Nat → Bool) (Δ : F) (i : Nat) : Prop := q i = v i + bit (w i) * Δ

theorem keyL_eq {q v : Nat → F} {w : Nat → Bool} {Δ : F} (l : Lin) (h : ∀ i ∈ l.ws, Corr q v w Δ i) :
    keyL q Δ l = tagL v l + bit (l.val w) * Δ := by
  obtain ⟨c, ws⟩ := l
  simp only [keyL, tagL, Lin.val] at *
  induction ws with
  | nil => simp only [List.foldr_nil]; grind
  | cons i ws ih =>
    simp only [List.foldr_cons, bit_xor]
    have hi := h i (by simp)
    rw [ih (fun j hj => h j (by simp [hj])), hi]
    unfold Corr at hi
    grind

theorem tagL_congr {v v' : Nat → F} (l : Lin) (h : ∀ i ∈ l.ws, v i = v' i) : tagL v l = tagL v' l := by
  obtain ⟨c, ws⟩ := l
  simp only [tagL] at *
  induction ws with
  | nil => rfl
  | cons i ws ih => simp only [List.foldr_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem keyL_congr {q q' : Nat → F} {Δ : F} (l : Lin) (h : ∀ i ∈ l.ws, q i = q' i) : keyL q Δ l = keyL q' Δ l := by
  obtain ⟨c, ws⟩ := l
  simp only [keyL] at *
  induction ws with
  | nil => rfl
  | cons i ws ih => simp only [List.foldr_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem val_congr {w w' : Nat → Bool} (l : Lin) (h : ∀ i ∈ l.ws, w i = w' i) : l.val w = l.val w' := by
  obtain ⟨c, ws⟩ := l
  simp only [Lin.val] at *
  induction ws with
  | nil => rfl
  | cons i ws ih => simp only [List.foldr_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem val_of_nil {w : Nat → Bool} (l : Lin) (h : l.ws.isEmpty = true) : l.val w = l.c := by
  obtain ⟨c, ws⟩ := l
  cases ws with
  | nil => rfl
  | cons _ _ => simp at h

/-! ## Derived wires -/

/-- A row whose `A` or `B` reads no wire: its output is a form of the wires below it. -/
def linear (r : Row) : Bool := r.a.ws.isEmpty || r.b.ws.isEmpty

/-- The wires a row reads. -/
def reads (r : Row) : List Nat := r.a.ws ++ r.b.ws ++ r.c.ws

/-- The rows' order, as `Circuit::parse` enforces it: no output is an input wire, every row
reads only wires below its output, and outputs increase strictly along the list. -/
def Ordered (inputs : Nat) : List Row → Prop
  | [] => True
  | r :: rs => inputs ≤ r.out ∧ (∀ i ∈ reads r, i < r.out) ∧ (∀ r' ∈ rs, r.out < r'.out) ∧ Ordered inputs rs

/-- The order as a Bool checker: one pass, every output at least `lo` (then above the
previous one), every read below the row's output. -/
def orderedFrom : Nat → List Row → Bool
  | _, [] => true
  | lo, r :: rs => decide (lo ≤ r.out) && (reads r).all (fun i => decide (i < r.out)) && orderedFrom (r.out + 1) rs

theorem orderedFrom_sound (inputs : Nat) :
    ∀ (rs : List Row) (lo : Nat), inputs ≤ lo → orderedFrom lo rs = true → (∀ r ∈ rs, lo ≤ r.out) ∧ Ordered inputs rs := by
  intro rs
  induction rs with
  | nil => intro _ _ _; exact ⟨fun _ h => by simp at h, trivial⟩
  | cons r rs ih =>
    intro lo hlo h
    simp only [orderedFrom, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hr, hreads⟩, hrest⟩ := h
    obtain ⟨hge, hord⟩ := ih (r.out + 1) (by omega) hrest
    refine ⟨fun r' hr' => ?_, by omega, hreads, fun r' hr' => by have := hge r' hr'; omega, hord⟩
    rcases List.mem_cons.mp hr' with e | hr'
    · exact e ▸ hr
    · have := hge r' hr'; omega

/-- The outputs of the linear rows: the derived wires. -/
def derivedOuts (rs : List Row) : List Nat := (rs.filter linear).map Row.out

def upd {α : Type} (f : Nat → α) (j : Nat) (x : α) : Nat → α := fun i => if i = j then x else f i

/-- The verifier's key of a derived output (Rust `View::wire_keys`). -/
def dKey (k : Nat → F) (Δ : F) (r : Row) : F :=
  if r.a.ws.isEmpty then bit r.a.c * keyL k Δ r.b + keyL k Δ r.c else bit r.b.c * keyL k Δ r.a + keyL k Δ r.c

/-- The prover's tag of a derived output (Rust `ProverState::wire_tags`). -/
def dTag (v : Nat → F) (r : Row) : F :=
  if r.a.ws.isEmpty then bit r.a.c * tagL v r.b + tagL v r.c else bit r.b.c * tagL v r.a + tagL v r.c

/-- The value a row gives its output. -/
def rowVal (w : Nat → Bool) (r : Row) : Bool := (r.a.val w && r.b.val w) ^^ r.c.val w

/-- Keys after the derived rows, in order, from the keys `k` of the other wires. -/
def keys (Δ : F) : List Row → (Nat → F) → Nat → F
  | [], k => k
  | r :: rs, k => keys Δ rs (if linear r then upd k r.out (dKey k Δ r) else k)

/-- Tags after the derived rows. -/
def tags : List Row → (Nat → F) → Nat → F
  | [], v => v
  | r :: rs, v => tags rs (if linear r then upd v r.out (dTag v r) else v)

/-- The extended assignment: the derived rows evaluated in order. -/
def bits : List Row → (Nat → Bool) → Nat → Bool
  | [], w => w
  | r :: rs, w => bits rs (if linear r then upd w r.out (rowVal w r) else w)

theorem dKey_corr {k v : Nat → F} {w : Nat → Bool} {Δ : F} (r : Row) (hlin : linear r = true)
    (h : ∀ i ∈ reads r, Corr k v w Δ i) : dKey k Δ r = dTag v r + bit (rowVal w r) * Δ := by
  have ha := keyL_eq (Δ := Δ) r.a (fun i hi => h i (by simp [reads, hi]))
  have hb := keyL_eq (Δ := Δ) r.b (fun i hi => h i (by simp [reads, hi]))
  have hc := keyL_eq (Δ := Δ) r.c (fun i hi => h i (by simp [reads, hi]))
  unfold dKey dTag rowVal
  rw [bit_xor, bit_and]
  by_cases hA : r.a.ws.isEmpty = true
  · have hav : r.a.val w = r.a.c := val_of_nil r.a hA
    simp only [hA, ite_true, hb, hc, hav]
    grind
  · have hB : r.b.ws.isEmpty = true := by simp_all [linear]
    have hbv : r.b.val w = r.b.c := val_of_nil r.b hB
    simp only [hA, ite_false, ha, hc, hbv, Bool.false_eq_true]
    grind

theorem frame {α : Type} (step : (Nat → α) → Row → α) (f : Nat → α) (j : Nat) :
    ∀ rs : List Row, j ∉ derivedOuts rs →
      (List.foldl (fun g r => if linear r then upd g r.out (step g r) else g) f rs) j = f j := by
  intro rs
  induction rs generalizing f with
  | nil => intro; rfl
  | cons r rs ih =>
    intro hj
    simp only [List.foldl_cons]
    rw [ih]
    · by_cases hl : linear r = true
      · have : j ≠ r.out := by
          intro e; apply hj; simp [derivedOuts, hl, e]
        simp [hl, upd, this]
      · simp [hl]
    · intro h; apply hj
      simp only [derivedOuts, List.filter_cons] at h ⊢
      split <;> simp_all

theorem keys_eq_foldl (Δ : F) (rs : List Row) (k : Nat → F) :
    keys Δ rs k = List.foldl (fun g r => if linear r then upd g r.out (dKey g Δ r) else g) k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [keys, List.foldl_cons, ih]

theorem tags_eq_foldl (rs : List Row) (v : Nat → F) :
    tags rs v = List.foldl (fun g r => if linear r then upd g r.out (dTag g r) else g) v rs := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => simp only [tags, List.foldl_cons, ih]

theorem bits_eq_foldl (rs : List Row) (w : Nat → Bool) :
    bits rs w = List.foldl (fun g r => if linear r then upd g r.out (rowVal g r) else g) w rs := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih => simp only [bits, List.foldl_cons, ih]

/-- A wire the later rows do not derive keeps its bit. -/
theorem bits_frame (rs : List Row) (w : Nat → Bool) (j : Nat) (hj : j ∉ derivedOuts rs) : bits rs w j = w j := by
  rw [bits_eq_foldl]; exact frame _ w j rs hj

theorem not_mem_derivedOuts_of_lt {rs : List Row} {j : Nat} (h : ∀ r' ∈ rs, j < r'.out) : j ∉ derivedOuts rs := by
  intro hm
  simp only [derivedOuts, List.mem_map, List.mem_filter] at hm
  obtain ⟨r', ⟨hr', _⟩, e⟩ := hm
  have := h r' hr'
  omega

/-- The derived keys are correlated with the extended assignment and tags, given the
correlation on every wire that is not derived. -/
theorem keys_corr (inputs : Nat) (Δ : F) :
    ∀ (rs : List Row) (k v : Nat → F) (w : Nat → Bool), Ordered inputs rs →
      (∀ j, j ∉ derivedOuts rs → Corr k v w Δ j) → ∀ j, Corr (keys Δ rs k) (tags rs v) (bits rs w) Δ j := by
  intro rs
  induction rs with
  | nil => intro k v w _ h j; exact h j (by simp [derivedOuts])
  | cons r rs ih =>
    intro k v w hord h
    obtain ⟨_, hreads, hlater, hord'⟩ := hord
    apply ih _ _ _ hord'
    intro j hj
    by_cases hl : linear r = true
    · simp only [hl, ite_true]
      by_cases e : j = r.out
      · subst e
        unfold Corr upd
        simp only [ite_true]
        apply dKey_corr r hl
        intro i hi
        apply h
        have hlt := hreads i hi
        simp only [derivedOuts, List.filter_cons, hl, ite_true, List.map_cons, List.mem_cons]
        intro hm
        rcases hm with e | hm
        · omega
        · exact not_mem_derivedOuts_of_lt (fun r' hr' => Nat.lt_trans hlt (hlater r' hr')) hm
      · unfold Corr upd
        simp only [e, ite_false]
        apply h
        simp only [derivedOuts, List.filter_cons, hl, ite_true, List.map_cons, List.mem_cons]
        intro hm
        rcases hm with e' | hm
        · exact e e'
        · exact hj hm
    · simp only [hl, Bool.false_eq_true, ite_false]
      apply h
      simpa [derivedOuts, List.filter_cons, hl] using hj

/-- Every derived row holds on the extended assignment. -/
theorem bits_holds (inputs : Nat) :
    ∀ (rs : List Row) (w : Nat → Bool), Ordered inputs rs → ∀ r ∈ rs, linear r = true → r.Holds (bits rs w) := by
  intro rs
  induction rs with
  | nil => intro _ _ r hr; simp at hr
  | cons r rs ih =>
    intro w hord r' hr' hl'
    obtain ⟨_, hreads, hlater, hord'⟩ := hord
    rcases List.mem_cons.mp hr' with e | hr'
    · subst e
      simp only [bits, hl', ite_true]
      have hout : r'.out ∉ derivedOuts rs := not_mem_derivedOuts_of_lt hlater
      have hbelow : ∀ i ∈ reads r', i ∉ derivedOuts rs := fun i hi =>
        not_mem_derivedOuts_of_lt (fun r'' hr'' => Nat.lt_trans (hreads i hi) (hlater r'' hr''))
      let w' := upd w r'.out (rowVal w r')
      have hrd : ∀ i ∈ reads r', bits rs w' i = w i := by
        intro i hi
        rw [bits_frame rs w' i (hbelow i hi)]
        have : i ≠ r'.out := Nat.ne_of_lt (hreads i hi)
        simp [w', upd, this]
      unfold Row.Holds
      rw [bits_frame rs w' r'.out hout]
      have e1 : w' r'.out = rowVal w r' := by simp [w', upd]
      rw [e1]
      show rowVal w r' = rowVal (bits rs w') r'
      unfold rowVal
      rw [val_congr (w := bits rs w') (w' := w) r'.a (fun i hi => hrd i (by simp [reads, hi])),
        val_congr (w := bits rs w') (w' := w) r'.b (fun i hi => hrd i (by simp [reads, hi])),
        val_congr (w := bits rs w') (w' := w) r'.c (fun i hi => hrd i (by simp [reads, hi]))]
    · exact ih _ hord' r' hr' hl'

/-! ## Constraints -/

/-- A Quicksilver constraint `A · B + C = 0` over `GF(2)`. -/
structure Cons where
  a : Lin
  b : Lin
  c : Lin

/-- A nonlinear row as a constraint: `C' = C + wire(out)`. -/
def consRow (r : Row) : Cons := ⟨r.a, r.b, r.c.add (Lin.wire r.out)⟩

/-- A claim `L(w) = b` as a constraint: `A = B = 0`, `C' = L + b`. -/
def consClaim (cl : Lin × Bool) : Cons := ⟨Lin.const false, Lin.const false, cl.1.add (Lin.const cl.2)⟩

def Cons.defect (w : Nat → Bool) (k : Cons) : Bool := (k.a.val w && k.b.val w) ^^ k.c.val w

/-- The verifier's value of a constraint at `Δ`: `q_A q_B + Δ q_C`. -/
def Cons.key (q : Nat → F) (Δ : F) (k : Cons) : F := keyL q Δ k.a * keyL q Δ k.b + Δ * keyL q Δ k.c

/-- The constant coefficient the prover knows: `v_A v_B`. -/
def Cons.a0 (v : Nat → F) (k : Cons) : F := tagL v k.a * tagL v k.b

/-- The linear coefficient the prover knows: `a v_B + b v_A + v_C`. -/
def Cons.a1 (v : Nat → F) (w : Nat → Bool) (k : Cons) : F :=
  bit (k.a.val w) * tagL v k.b + bit (k.b.val w) * tagL v k.a + tagL v k.c

theorem Cons.key_eq {q v : Nat → F} {w : Nat → Bool} {Δ : F} (k : Cons) (h : ∀ i, Corr q v w Δ i) :
    k.key q Δ = k.a0 v + k.a1 v w * Δ + bit (k.defect w) * (Δ * Δ) := by
  unfold Cons.key Cons.a0 Cons.a1 Cons.defect
  rw [keyL_eq k.a (fun i _ => h i), keyL_eq k.b (fun i _ => h i), keyL_eq k.c (fun i _ => h i), bit_xor, bit_and]
  grind

theorem consRow_defect (w : Nat → Bool) (r : Row) : (consRow r).defect w = false ↔ r.Holds w := by
  unfold consRow Cons.defect Row.Holds
  simp only [Lin.val_add, Lin.val_wire]
  cases (r.a.val w && r.b.val w) <;> cases r.c.val w <;> cases w r.out <;> simp

theorem consClaim_defect (w : Nat → Bool) (cl : Lin × Bool) : (consClaim cl).defect w = false ↔ cl.1.val w = cl.2 := by
  unfold consClaim Cons.defect
  simp only [Lin.val_add, Lin.val_const, Bool.false_and, Bool.false_xor]
  cases cl.1.val w <;> cases cl.2 <;> simp

/-! ## The batched check -/

/-- `sum_n χ (n0 + n) · f (ks[n])`. -/
def bsum (χ : Nat → F) (f : Cons → F) : Nat → List Cons → F
  | _, [] => 0
  | n, k :: ks => χ n * f k + bsum χ f (n + 1) ks

theorem bsum_expand {q v : Nat → F} {w : Nat → Bool} {Δ : F} (χ : Nat → F) (h : ∀ i, Corr q v w Δ i) :
    ∀ (ks : List Cons) (n : Nat), bsum χ (Cons.key q Δ) n ks =
      bsum χ (Cons.a0 v) n ks + bsum χ (Cons.a1 v w) n ks * Δ + bsum χ (fun k => bit (k.defect w)) n ks * (Δ * Δ) := by
  intro ks
  induction ks with
  | nil => intro n; simp only [bsum]; grind
  | cons k ks ih =>
    intro n
    simp only [bsum, ih (n + 1), Cons.key_eq k h]
    grind

/-- The verifier's decision at `Δ`: `sum χ (q_A q_B + Δ q_C) + q* = B~ + A~ Δ`. -/
def Accepts (q : Nat → F) (qstar : F) (Δ : F) (χ : Nat → F) (ks : List Cons) (at' bt : F) : Prop :=
  bsum χ (Cons.key q Δ) 0 ks + qstar = bt + at' * Δ

/-- No three distinct roots of `c0 + c1 X + c2 X²` with `c2 ≠ 0`. -/
theorem quadratic_three_roots (c0 c1 c2 x y z : F) (hc : c2 ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : c0 + c1 * x + c2 * (x * x) = 0) (hy : c0 + c1 * y + c2 * (y * y) = 0)
    (hz : c0 + c1 * z + c2 * (z * z) = 0) : False := by
  have h1 : c1 + c2 * (x + y) = 0 := by grind
  have h2 : c1 + c2 * (x + z) = 0 := by grind
  grind

/-- If the prover's run is correlated (keys `v + w Δ` at every `Δ`, mask `vstar + ustar Δ`),
three distinct accepting keys force the batched defect to zero. -/
theorem batch_zero_of_three (q : F → Nat → F) (v : Nat → F) (w : Nat → Bool) (qstar : F → F) (vstar ustar : F)
    (hcorr : ∀ Δ i, Corr (q Δ) v w Δ i) (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (χ : Nat → F) (ks : List Cons) (at' bt : F) (x y z : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : Accepts (q x) (qstar x) x χ ks at' bt) (hy : Accepts (q y) (qstar y) y χ ks at' bt)
    (hz : Accepts (q z) (qstar z) z χ ks at' bt) :
    bsum χ (fun k => bit (k.defect w)) 0 ks = 0 := by
  apply Classical.byContradiction
  intro hd
  unfold Accepts at hx hy hz
  rw [bsum_expand χ (hcorr x), hstar] at hx
  rw [bsum_expand χ (hcorr y), hstar] at hy
  rw [bsum_expand χ (hcorr z), hstar] at hz
  exact quadratic_three_roots (bsum χ (Cons.a0 v) 0 ks + vstar + bt) (bsum χ (Cons.a1 v w) 0 ks + ustar + at')
    _ x y z hd hxy hxz hyz (by grind) (by grind) (by grind)

/-- Counting form: of the keys in a duplicate-free list, at most two accept a correlated run
whose batched defect is nonzero. -/
theorem accepting_keys_le_two (q : F → Nat → F) (v : Nat → F) (w : Nat → Bool) (qstar : F → F) (vstar ustar : F)
    (hcorr : ∀ Δ i, Corr (q Δ) v w Δ i) (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (χ : Nat → F) (ks : List Cons) (at' bt : F) (hd : bsum χ (fun k => bit (k.defect w)) 0 ks ≠ 0)
    (keys : List F) (hnd : keys.Nodup) [∀ Δ, Decidable (Accepts (q Δ) (qstar Δ) Δ χ ks at' bt)] :
    (keys.filter fun Δ => decide (Accepts (q Δ) (qstar Δ) Δ χ ks at' bt)).length ≤ 2 := by
  generalize hl : keys.filter (fun Δ => decide (Accepts (q Δ) (qstar Δ) Δ χ ks at' bt)) = l
  have hnd' : l.Nodup := hl ▸ hnd.filter _
  have hmem : ∀ Δ ∈ l, Accepts (q Δ) (qstar Δ) Δ χ ks at' bt := by
    intro Δ hΔ; rw [← hl] at hΔ; simpa using (List.mem_filter.mp hΔ).2
  match l, hnd', hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: _, hnd', hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    exact hd (batch_zero_of_three q v w qstar vstar ustar hcorr hstar χ ks at' bt x y z hnd'.1.1 hnd'.1.2.1
      hnd'.2.1.1 (hmem x (by simp)) (hmem y (by simp)) (hmem z (by simp)))

theorem bsum_zero (f : Cons → F) (δ : Nat → F) :
    ∀ (ks : List Cons) (n : Nat), (∀ i, n ≤ i → δ i = 0) → bsum δ f n ks = 0 := by
  intro ks
  induction ks with
  | nil => intro n _; rfl
  | cons k ks ih =>
    intro n hδ
    simp only [bsum, hδ n (Nat.le_refl n), ih (n + 1) (fun i hi => hδ i (by omega))]
    grind

theorem bsum_single (f : Cons → F) :
    ∀ (ks : List Cons) (j n : Nat) (δ : Nat → F), (∀ i, i ≠ n + j → δ i = 0) → (hj : j < ks.length) →
      bsum δ f n ks = δ (n + j) * f (ks[j]) := by
  intro ks
  induction ks with
  | nil => intro _ _ _ _ hj; simp at hj
  | cons k ks ih =>
    intro j n δ hδ hj
    cases j with
    | zero =>
      simp only [bsum, Nat.add_zero, List.getElem_cons_zero,
        bsum_zero f δ ks (n + 1) (fun i hi => hδ i (by omega))]
      grind
    | succ j =>
      simp only [bsum, List.getElem_cons_succ]
      rw [hδ n (by omega), ih j (n + 1) δ (fun i hi => hδ i (by omega)) (by simp at hj; omega),
        show n + 1 + j = n + (j + 1) by omega]
      grind

theorem bsum_add (f : Cons → F) (χ χ' : Nat → F) :
    ∀ (ks : List Cons) (n : Nat), bsum χ f n ks + bsum χ' f n ks = bsum (fun i => χ i + χ' i) f n ks := by
  intro ks
  induction ks with
  | nil => intro n; simp only [bsum]; grind
  | cons k ks ih => intro n; simp only [bsum, ← ih (n + 1)]; grind

/-- Two batching vectors that differ exactly at a failing constraint `j` do not both cancel
the defects: for uniform `χ`, at most one value of `χ j` (the others fixed) cancels them. -/
theorem batch_change_one (w : Nat → Bool) (ks : List Cons) (j : Nat) (hj : j < ks.length)
    (hfail : ks[j].defect w = true) (χ χ' : Nat → F) (hsame : ∀ i, i ≠ j → χ i = χ' i) (hne : χ j ≠ χ' j) :
    ¬ (bsum χ (fun k => bit (k.defect w)) 0 ks = 0 ∧ bsum χ' (fun k => bit (k.defect w)) 0 ks = 0) := by
  intro ⟨h, h'⟩
  have hs := bsum_add (fun k => bit (k.defect w)) χ χ' ks 0
  rw [h, h', bsum_single _ ks j 0 _ (fun i hi => by rw [hsame i (by omega)]; grind) hj] at hs
  simp only [Nat.zero_add, hfail] at hs
  have : χ j + χ' j ≠ 0 := fun e => hne (by grind)
  have hb : (bit true : F) = 1 := by simp [bit]
  rw [hb] at hs
  grind

/-- Binding: a key that opens to `(v, b)` and to `(v', b')` at two distinct `Δ` has `b = b'`. -/
theorem vole_binding (v v' : F) (b b' : Bool) (x y : F) (hxy : x ≠ y)
    (hx : v + bit b * x = v' + bit b' * x) (hy : v + bit b * y = v' + bit b' * y) : b = b' ∧ v = v' := by
  cases b <;> cases b' <;> simp only [bit, ite_true, Bool.false_eq_true, ite_false] at hx hy ⊢ <;> grind

/-! ## Soundness of an accepting run -/

/-- The constraints of an instance, in the order Rust batches them: the nonlinear rows, then
the claims. -/
def constraints (C : Circuit) (claims : List (Lin × Bool)) : List Cons :=
  (C.rows.filter fun r => !linear r).map consRow ++ claims.map consClaim

/-- An assignment whose every constraint has a zero defect satisfies every row (derived rows by
`bits_holds`) and every claim. -/
theorem sat_of_defects (C : Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool)) (w0 : Nat → Bool)
    (hall : ∀ k ∈ constraints C claims, k.defect (bits C.rows w0) = false) :
    Sat C (bits C.rows w0) ∧ ∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2 := by
  refine ⟨fun r hr => ?_, fun cl hcl => ?_⟩
  · by_cases hl : linear r = true
    · exact bits_holds C.inputs C.rows w0 hord r hr hl
    · apply (consRow_defect _ r).mp
      apply hall
      simp only [constraints, List.mem_append, List.mem_map, List.mem_filter]
      exact Or.inl ⟨r, ⟨hr, by simp [hl]⟩, rfl⟩
  · apply (consClaim_defect _ cl).mp
    apply hall
    simp only [constraints, List.mem_append, List.mem_map]
    exact Or.inr ⟨cl, hcl, rfl⟩

/-- An accepting run at three distinct keys, correlated on every wire that is not derived, with
a batching vector that does not cancel a nonzero defect, gives an extended assignment that
satisfies every row and every claim. -/
theorem voleqs_sound (C : Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : F → Nat → F) (v0 : Nat → F) (w0 : Nat → Bool) (qstar : F → F) (vstar ustar : F)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j) (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (χ : Nat → F) (at' bt : F) (x y z : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hacc : ∀ Δ ∈ [x, y, z], Accepts (keys Δ C.rows (q0 Δ)) (qstar Δ) Δ χ (constraints C claims) at' bt)
    (hχ : (∀ k ∈ constraints C claims, k.defect (bits C.rows w0) = false) ∨
      bsum χ (fun k => bit (k.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0) :
    Sat C (bits C.rows w0) ∧ ∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2 := by
  apply sat_of_defects C hord claims w0
  rcases hχ with h | h
  · exact h
  · exact absurd (batch_zero_of_three (fun Δ => keys Δ C.rows (q0 Δ)) (tags C.rows v0) (bits C.rows w0) qstar vstar
      ustar (fun Δ => keys_corr C.inputs Δ C.rows (q0 Δ) v0 w0 hord (hcorr Δ)) hstar χ _ at' bt x y z hxy hxz hyz
      (hacc x (by simp)) (hacc y (by simp)) (hacc z (by simp))) h

/-! ## SHA-256 -/

/-- The block a satisfying assignment holds on wires `256 .. 767`. -/
def blockOf (w : Nat → Bool) : Vector UInt32 16 :=
  Vector.ofFn fun i => UInt32.ofBitVec ((BitVec.ofBoolListLE ((List.range 32).map fun j => w (256 + 32 * i.val + j))).cast
    (by simp))

theorem blockOf_bit (w : Nat → Bool) (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 32) :
    w (256 + 32 * i + j) = (blockOf w)[i].toBitVec.getLsbD j := by
  simp only [blockOf, Vector.getElem_ofFn, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_cast,
    BitVec.getLsbD_ofBoolListLE]
  simp [hj]

/-- The fixed `H_in` wires: keys `bit · Δ` at two distinct `Δ`, correlated with the extracted
assignment, give that assignment's bits there (`vole_binding`). -/
theorem fixed_bits (hord : Ordered shaCircuit.inputs shaCircuit.rows) (hin : Vector UInt32 8)
    (q0 : F → Nat → F) (v0 : Nat → F) (w0 : Nat → Bool)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j) (x y : F) (hxy : x ≠ y) :
    ∀ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), bits shaCircuit.rows w0 (32 * i + j) = hin[i].toBitVec.getLsbD j := by
  -- The fixed wires are inputs, so not derived.
  have hinput : ∀ j, j < shaCircuit.inputs → j ∉ derivedOuts shaCircuit.rows := by
    intro j hj hm
    simp only [derivedOuts, List.mem_map, List.mem_filter] at hm
    obtain ⟨r, ⟨hr, _⟩, e⟩ := hm
    have key : ∀ (rs : List Row), Ordered shaCircuit.inputs rs → ∀ r ∈ rs, shaCircuit.inputs ≤ r.out := by
      intro rs
      induction rs with
      | nil => intro _ r hr; simp at hr
      | cons r rs ih =>
        intro ho r' hr'
        rcases List.mem_cons.mp hr' with e | hr'
        · exact e ▸ ho.1
        · exact ih ho.2.2.2 r' hr'
    have := key _ hord r hr
    omega
  intro i hi j hj
  have hnd := hinput (32 * i + j) (by simp [shaCircuit, circuit]; omega)
  have hb := vole_binding (v0 (32 * i + j)) 0 (w0 (32 * i + j)) (hin[i].toBitVec.getLsbD j) x y hxy
    (by have := hcorr x _ hnd; unfold Corr at this; rw [← this, hfix x i hi j hj]; grind)
    (by have := hcorr y _ hnd; unfold Corr at this; rw [← this, hfix y i hi j hj]; grind)
  rw [show bits shaCircuit.rows w0 (32 * i + j) = w0 (32 * i + j) from bits_frame _ _ _ hnd]
  exact hb.1

/-- A satisfying assignment of `shaCircuit` with `H_in` on its first 256 wires and every output
form equal to the claimed bit of `digest`: `digest` is the compression of `hin` and the block on
wires `256 .. 767` (`sha256_xorand_sound`). -/
theorem sha256_of_sat (hin digest : Vector UInt32 8) (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (w : Nat → Bool) (hsat : Sat shaCircuit w) (hcl : ∀ cl ∈ claims, cl.1.val w = cl.2)
    (hH : ∀ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), w (32 * i + j) = hin[i].toBitVec.getLsbD j) :
    digest = sha256Compress hin (blockOf w) := by
  have hsha := sha256_xorand_sound w hsat hin (blockOf w) hH (fun i hi j hj => blockOf_bit w i hi j hj)
  apply Vector.ext
  intro i hi
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← hsha i hi j hj]
  exact (hcl _ (hclaims i hi j hj)).symm

/-- **The VOLE-in-the-head + Quicksilver proof of one SHA-256 compression.** The instance:
`shaCircuit` with the `H_in` wires `32 i + j` fixed to `hin` (the verifier's keys there are
`bit · Δ`) and the claims containing, for every output form, the corresponding bit of
`digest`. An accepting run at three distinct keys, correlated on the non-derived wires, with a
batching vector that does not cancel a nonzero defect, means `digest` is the compression of
`hin` and the block the commitment holds: the bits of the extracted assignment on wires
`256 .. 767`. -/
theorem voleqs_sha256 (hord : Ordered shaCircuit.inputs shaCircuit.rows) (hin digest : Vector UInt32 8)
    (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (q0 : F → Nat → F) (v0 : Nat → F) (w0 : Nat → Bool) (qstar : F → F) (vstar ustar : F)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (χ : Nat → F) (at' bt : F) (x y z : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hacc : ∀ Δ ∈ [x, y, z], Accepts (keys Δ shaCircuit.rows (q0 Δ)) (qstar Δ) Δ χ (constraints shaCircuit claims) at' bt)
    (hχ : (∀ k ∈ constraints shaCircuit claims, k.defect (bits shaCircuit.rows w0) = false) ∨
      bsum χ (fun k => bit (k.defect (bits shaCircuit.rows w0))) 0 (constraints shaCircuit claims) ≠ 0) :
    digest = sha256Compress hin (blockOf (bits shaCircuit.rows w0)) := by
  obtain ⟨hsat, hcl⟩ := voleqs_sound shaCircuit hord claims q0 v0 w0 qstar vstar ustar hcorr hstar χ at' bt x y z
    hxy hxz hyz hacc hχ
  exact sha256_of_sat hin digest claims hclaims _ hsat hcl (fixed_bits hord hin q0 v0 w0 hfix hcorr x y hxy)

end PanZk.Zkvm.VoleQs

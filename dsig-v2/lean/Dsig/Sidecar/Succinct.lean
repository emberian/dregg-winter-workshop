/-!
# `Dsig.Sidecar.Succinct` — the sidecar verifier's work, independent of the batch size

The sidecar prover (`dsig-v2/crates/dsig-sidecar`) proves `n` copies of one circuit
(`Dsig.Sidecar.QuadCircuit.stack`: copy `c`'s index `w` at a height with blocks of `2^a` sits at
`w + 2^a c`) with one layered GKR and one BaseFold opening of a linear claim. Two verifier
computations would grow with `n` if done on whole tables; this module proves the closed forms the
verifier evaluates instead. Everything is over a commutative ring `F` (`Lean.Grind.CommRing`):
the scalars of either profile.

## Tables

`prodAt ps i` is entry `i` of the product table of per-bit pairs `ps` (bit `0` first, as
`domain::eq_table` lays out its table): `Π_t (bit t of i ? ps_t.2 : ps_t.1)`, and `0` past the
cube. `eqIdx x i` is entry `i` of `eq_table(x)`; `prodAt_append` splits an index into its low and
high bits (`eqIdx_append`).

## The wiring of a stack of copies (`template.rs`, `LayerView::eval_wiring`)

A GKR layer is a list of entries `(out, left, right, coeff)`; the verifier needs its multilinear
extension `wiringMle es g u v = Σ coeff · eq(g, out) eq(u, left) eq(v, right)` at three points.
For `n` copies of a layer with `2^a` outputs and `2^b` inputs per copy (`stackEntries`),
`wiringMle_stack`: the extension at points split into their low (per-copy) and high (copy) parts is
the one copy's extension at the low parts times `Σ_{c < n} eq(g_hi, c) eq(u_hi, c) eq(v_hi, c)`.
That sum is `prefixSum (eq3Pairs g_hi u_hi v_hi) n`, which `prefixPair` computes in one pass over
the copy bits (`prefixPair_eq`). So the verifier's cost is the one copy's entries plus
`O(log n)`.

## The BaseFold weights (`linear_form.rs`, `LinearForm::fold_eval`)

The opening proves `⟨V_D, w⟩ = claim` and its verifier needs `w` folded by every sum-check
challenge (`foldAll`, one pairwise fold `w'(i) = w(2i) + r (w(2i+1) - w(2i))` per challenge, as
`basefold::verify` did on the whole vector). `foldAll_eq`: folding by `rs` is the multilinear
extension in the low `|rs|` bits. The weights are a sum of `Term`s (`termVal`): a sparse table on the
low `m` bits times a product table on the bits above. `foldAll_term_le` and `foldAll_term_gt`
give the folded term in closed form, the two cases of `fold_eval`: a weighted sum over the sparse
entries and a product over the remaining bits, never a table of `2^log_deg` entries.

## The committed input (`sidecar.rs`, `InputLayout`)

Copy `c`'s input slot `s` is virtual index `s + 2^B c` of the GKR's input layer. Only the `n`
copies are committed, not `2^k` blocks. The committed vector holds them in aligned regions
(`regions`), one per binary digit `2^e` of the input size times binary digit `2^m` of `n`: slots
`lo .. lo + 2^e` of copies `c0 .. c0 + 2^m` (`lo`, `c0` the sums of the larger digits), copy
`c0 + c`'s slot `lo + u` at `base + u + 2^e c`. The regions are placed larger first, stacked down
from the top, so each base is a multiple of its region's `2^(e+m)` slots (`regions_ok`), and they
hold every copy's slots once (`regions_cover`).

Every claim on the committed input is a sum of region terms `regionVal W ps` (`region_term`): a
weight `W` on the region's slots, a product table of copy pairs `ps` whose bits at and above `m`
are fixed at `c0` (one factor, `prodAt_group`) and whose bits below `m` stay in the table, and the
region's index. `dense_sum`: against `V_D` they read `Σ_{c<n} prodAt ps c Σ_s W s Vin(c, s)`, with
no term for the blocks past `n`. The input claim (`input_term`, `input_claim`) is the case
`W = eq(u_lo, ·)`, `ps = eq(u_hi, ·)`: the verifier adds the blocks past `n`, which hold the
constant block `padBlock`, as `(1 - Σ_groups) padBlock~(u_lo)` (`groups_sum`, `stack_eval_split`,
`padBlock_eval`), which is what `SidecarInput::add_eval` returns. The pins (`pin_term`) are the
cases of a sparse `W`: slot `0` under `eq(ρ, ·)` (`pin_one`), the chain under `σ^c`
(`chain_terms`, `chain_claim_dense`), the last copy under its indicator (`last_pin`).
-/

namespace Dsig.Sidecar.Succinct

open Lean.Grind

set_option autoImplicit false

variable {F : Type} [CommRing F]

/-! ## Sums -/

/-- `Σ_{t ∈ ts} f t`. -/
def lsum {α : Type} (ts : List α) (f : α → F) : F := ts.foldr (fun t acc => f t + acc) 0

@[simp] theorem lsum_nil {α : Type} (f : α → F) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons {α : Type} (t : α) (ts : List α) (f : α → F) :
    lsum (t :: ts) f = f t + lsum ts f := rfl

theorem mul_assoc' (A B C : F) : A * (B * C) = A * B * C := by grind

theorem lsum_append {α : Type} (f : α → F) : ∀ (a b : List α), lsum (a ++ b) f = lsum a f + lsum b f
  | [], b => by simp only [List.nil_append, lsum_nil]; grind
  | t :: a, b => by simp only [List.cons_append, lsum_cons, lsum_append f a b]; grind

theorem lsum_congr {α : Type} (f g : α → F) : ∀ (ts : List α), (∀ t ∈ ts, f t = g t) → lsum ts f = lsum ts g
  | [], _ => rfl
  | t :: ts, h => by
    simp only [lsum_cons, h t (List.mem_cons_self ..),
      lsum_congr f g ts fun t' h' => h t' (List.mem_cons_of_mem _ h')]

theorem lsum_mul_left {α : Type} (c : F) (f : α → F) :
    ∀ ts : List α, c * lsum ts f = lsum ts fun t => c * f t
  | [] => by simp only [lsum_nil]; grind
  | t :: ts => by simp only [lsum_cons, ← lsum_mul_left c f ts]; grind

theorem lsum_mul_right {α : Type} (c : F) (f : α → F) (ts : List α) :
    lsum ts f * c = lsum ts fun t => f t * c := by
  rw [show lsum ts f * c = c * lsum ts f by grind, lsum_mul_left]
  exact lsum_congr _ _ ts fun _ _ => by grind

theorem lsum_add {α : Type} (f g : α → F) :
    ∀ ts : List α, lsum ts (fun t => f t + g t) = lsum ts f + lsum ts g
  | [] => by simp only [lsum_nil]; grind
  | t :: ts => by simp only [lsum_cons, lsum_add f g ts]; grind

theorem lsum_zero {α : Type} : ∀ ts : List α, lsum ts (fun _ => (0 : F)) = 0
  | [] => rfl
  | _ :: ts => by simp only [lsum_cons, lsum_zero ts]; grind

theorem lsum_flatMap {α β : Type} (f : β → F) (g : α → List β) :
    ∀ ts : List α, lsum (ts.flatMap g) f = lsum ts fun t => lsum (g t) f
  | [] => rfl
  | t :: ts => by simp only [List.flatMap_cons, lsum_append, lsum_cons, lsum_flatMap f g ts]

theorem lsum_map {α β : Type} (f : β → F) (g : α → β) :
    ∀ ts : List α, lsum (ts.map g) f = lsum ts fun t => f (g t)
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, lsum_cons, lsum_map f g ts]

theorem lsum_range_succ (f : Nat → F) (n : Nat) :
    lsum (List.range (n + 1)) f = lsum (List.range n) f + f n := by
  rw [List.range_succ, lsum_append]; simp only [lsum_cons, lsum_nil]; grind

/-- Sums over `x < 2 N` by pairs. -/
theorem lsum_range_double (f : Nat → F) :
    ∀ N : Nat, lsum (List.range (2 * N)) f = lsum (List.range N) fun x => f (2 * x) + f (2 * x + 1)
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, lsum_range_succ, lsum_range_succ,
      lsum_range_double f N, lsum_range_succ]
    grind

/-- The only nonzero summand. -/
theorem lsum_range_ite (g : Nat → F) (N s : Nat) :
    lsum (List.range N) (fun x => if x = s then g x else 0) = if s < N then g s else 0 := by
  induction N with
  | zero => simp only [List.range_zero, lsum_nil, Nat.not_lt_zero, ↓reduceIte]
  | succ N ih =>
    rw [lsum_range_succ, ih]
    by_cases h1 : s < N
    · have : N ≠ s := by omega
      simp only [h1, ↓reduceIte, this, show s < N + 1 by omega]; grind
    · by_cases h2 : s = N
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self]; grind
      · simp only [h1, ↓reduceIte, Ne.symm h2, show ¬ s < N + 1 by omega]; grind

theorem lsum_comm {α β : Type} (f : α → β → F) (ys : List β) :
    ∀ xs : List α, lsum xs (fun x => lsum ys (f x)) = lsum ys fun y => lsum xs fun x => f x y
  | [] => by simp only [lsum_nil]; exact (lsum_zero ys).symm
  | x :: xs => by rw [lsum_cons, lsum_comm f ys xs, ← lsum_add]; rfl

theorem lsum_range_add (f : Nat → F) (a : Nat) : ∀ b : Nat,
    lsum (List.range (a + b)) f = lsum (List.range a) f + lsum (List.range b) fun i => f (a + i)
  | 0 => by simp only [Nat.add_zero, List.range_zero, lsum_nil]; grind
  | b + 1 => by
    rw [← Nat.add_assoc, lsum_range_succ, lsum_range_add f a b, lsum_range_succ]
    grind

/-- Indices `j + a q` for `q < b`, `j < a`. -/
theorem lsum_range_mul (f : Nat → F) (a : Nat) : ∀ b : Nat,
    lsum (List.range (a * b)) f = lsum (List.range b) fun q => lsum (List.range a) fun j => f (j + a * q)
  | 0 => by simp only [Nat.mul_zero, List.range_zero, lsum_nil]
  | b + 1 => by
    rw [Nat.mul_succ, lsum_range_add, lsum_range_mul f a b, lsum_range_succ]
    congr 1
    exact lsum_congr _ _ _ fun j _ => by rw [Nat.add_comm]

theorem lsum_range_lt (g : Nat → F) (n N : Nat) (h : n ≤ N) :
    lsum (List.range N) (fun c => if c < n then g c else 0) = lsum (List.range n) g := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  rw [lsum_range_add, lsum_congr (fun c => if c < n then g c else 0) g _ fun c hc => by
      simp only [List.mem_range.1 hc, ↓reduceIte],
    lsum_congr (fun i => if n + i < n then g (n + i) else 0) (fun _ => (0 : F)) _ fun c _ => by
      simp only [show ¬ (n + c < n) by omega, ↓reduceIte],
    lsum_zero]
  grind

theorem lsum_sub {α : Type} (f g : α → F) :
    ∀ ts : List α, lsum ts (fun t => f t - g t) = lsum ts f - lsum ts g
  | [] => by simp only [lsum_nil]; grind
  | t :: ts => by simp only [lsum_cons, lsum_sub f g ts]; grind

theorem lsum_reverse {α : Type} (f : α → F) : ∀ ts : List α, lsum ts.reverse f = lsum ts f
  | [] => rfl
  | t :: ts => by
    rw [List.reverse_cons, lsum_append, lsum_reverse f ts, lsum_cons, lsum_cons, lsum_nil]
    grind

theorem lsum_filter {α : Type} (P : α → Bool) (f : α → F) :
    ∀ ts : List α, lsum (ts.filter P) f = lsum ts fun t => if P t then f t else 0
  | [] => rfl
  | t :: ts => by
    rw [List.filter_cons, lsum_cons]
    cases P t <;> simp only [↓reduceIte, Bool.false_eq_true, lsum_cons, lsum_filter P f ts] <;> grind

/-- A sum does not depend on the order of its terms. -/
theorem lsum_perm {α : Type} (f : α → F) {xs ys : List α} (h : xs.Perm ys) : lsum xs f = lsum ys f := by
  unfold lsum
  exact h.foldr_eq' (fun _ _ _ _ _ => by grind) 0

/-- **The digits of `N < 2^m` cover `0 .. N` once**: digit `e`'s block of `2^e` slots from
`N / 2^(e+1) · 2^(e+1)`, for every set digit. -/
theorem digits_cover (f : Nat → F) : ∀ (m N a : Nat), N < 2 ^ m →
    lsum (List.range m) (fun e => if N.testBit e then
        lsum (List.range (2 ^ e)) (fun u => f (a + N / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) else 0) =
      lsum (List.range N) fun s => f (a + s)
  | 0, N, a, h => by
    have : N = 0 := by simpa using h
    subst this
    simp only [List.range_zero, lsum_nil]
  | m + 1, N, a, h => by
    rw [lsum_range_succ]
    by_cases hN : N < 2 ^ m
    · rw [digits_cover f m N a hN, Nat.testBit_lt_two_pow hN]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind
    · obtain ⟨N', rfl⟩ : ∃ N', N = 2 ^ m + N' := ⟨N - 2 ^ m, by omega⟩
      have hN' : N' < 2 ^ m := by rw [Nat.pow_succ] at h; omega
      have htop : (2 ^ m + N').testBit m = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hN']; rfl
      have htd : (2 ^ m + N') / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega)
      have hlow : ∀ e, e < m →
          (if (2 ^ m + N').testBit e then
            lsum (List.range (2 ^ e)) (fun u => f (a + (2 ^ m + N') / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) else 0) =
          (if N'.testBit e then
            lsum (List.range (2 ^ e)) (fun u => f ((a + 2 ^ m) + N' / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) else 0) := by
        intro e he
        rw [Nat.testBit_two_pow_add_gt he N']
        have hsplit : 2 ^ m = 2 ^ (e + 1) * 2 ^ (m - (e + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' he]
        have hd : (2 ^ m + N') / 2 ^ (e + 1) * 2 ^ (e + 1) = 2 ^ m + N' / 2 ^ (e + 1) * 2 ^ (e + 1) := by
          rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos _), Nat.add_mul, Nat.mul_comm (2 ^ (m - (e + 1)))]
        rw [hd]
        cases N'.testBit e
        · rfl
        · simp only [↓reduceIte]
          exact lsum_congr _ _ _ fun u _ => by congr 1; omega
      rw [lsum_congr _ _ _ fun e he => hlow e (List.mem_range.1 he), digits_cover f m N' (a + 2 ^ m) hN',
        lsum_range_add, htop, htd]
      simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [lsum_congr (fun s => f (a + 2 ^ m + s)) (fun i => f (a + (2 ^ m + i))) _ fun s _ => by
        rw [Nat.add_assoc]]
      grind

/-! ## Product tables -/

/-- Entry `i` of the product table of per-bit pairs `ps` (bit `0` first):
`Π_t (bit t of i ? ps_t.2 : ps_t.1)`, and `0` past the cube. -/
def prodAt : List (F × F) → Nat → F
  | [], i => if i = 0 then 1 else 0
  | p :: ps, i => (if i % 2 = 1 then p.2 else p.1) * prodAt ps (i / 2)

/-- The pairs of `eq(x, ·)`. -/
def eqPairs (x : List F) : List (F × F) := x.map fun a => (1 - a, a)

/-- Entry `i` of `eq_table(x)`. -/
def eqIdx (x : List F) (i : Nat) : F := prodAt (eqPairs x) i

@[simp] theorem eqPairs_length (x : List F) : (eqPairs x).length = x.length := by simp [eqPairs]

theorem eqPairs_append (x y : List F) : eqPairs (x ++ y) = eqPairs x ++ eqPairs y := by
  simp [eqPairs]

/-- **Low and high bits.** -/
theorem prodAt_append : ∀ (ps qs : List (F × F)) (i j : Nat), i < 2 ^ ps.length →
    prodAt (ps ++ qs) (i + 2 ^ ps.length * j) = prodAt ps i * prodAt qs j
  | [], qs, i, j, hi => by
    have : i = 0 := by simpa using hi
    subst this; simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add,
      prodAt, ↓reduceIte]; grind
  | p :: ps, qs, i, j, hi => by
    simp only [List.cons_append, prodAt, List.length_cons]
    have h2 : 2 ^ (ps.length + 1) * j = 2 * (2 ^ ps.length * j) := by rw [Nat.pow_succ]; grind
    have hmod : (i + 2 ^ (ps.length + 1) * j) % 2 = i % 2 := by rw [h2, Nat.add_mul_mod_self_left]
    have hdiv : (i + 2 ^ (ps.length + 1) * j) / 2 = i / 2 + 2 ^ ps.length * j := by
      rw [h2, Nat.add_mul_div_left _ _ (by decide)]
    have hi' : i / 2 < 2 ^ ps.length := by
      simp only [List.length_cons, Nat.pow_succ] at hi; omega
    rw [hmod, hdiv, prodAt_append ps qs (i / 2) j hi']
    grind

theorem prodAt_ge : ∀ (ps : List (F × F)) (i : Nat), 2 ^ ps.length ≤ i → prodAt ps i = 0
  | [], i, h => by
    have : i ≠ 0 := by simp at h; omega
    simp [prodAt, this]
  | p :: ps, i, h => by
    simp only [prodAt]
    rw [prodAt_ge ps (i / 2) (by simp only [List.length_cons, Nat.pow_succ] at h; omega)]
    grind

theorem eqIdx_append' (x y : List F) (k i j : Nat) (hk : x.length = k) (hi : i < 2 ^ k) :
    eqIdx (x ++ y) (i + 2 ^ k * j) = eqIdx x i * eqIdx y j := by
  subst hk
  unfold eqIdx
  rw [eqPairs_append]
  have := prodAt_append (eqPairs x) (eqPairs y) i j (by simpa using hi)
  simpa using this

theorem eqIdx_append (x y : List F) (i j : Nat) (hi : i < 2 ^ x.length) :
    eqIdx (x ++ y) (i + 2 ^ x.length * j) = eqIdx x i * eqIdx y j := by
  unfold eqIdx
  rw [eqPairs_append]
  have := prodAt_append (eqPairs x) (eqPairs y) i j (by simpa using hi)
  simpa using this

/-- Pairs of the indicator of index `s` on `k` bits. -/
def bitPairs : Nat → Nat → List (F × F)
  | 0, _ => []
  | k + 1, s => (if s % 2 = 1 then ((0 : F), (1 : F)) else ((1 : F), (0 : F))) :: bitPairs k (s / 2)

@[simp] theorem bitPairs_length : ∀ (k s : Nat), (bitPairs (F := F) k s).length = k
  | 0, _ => rfl
  | k + 1, s => by simp [bitPairs, bitPairs_length k]

theorem prodAt_bitPairs : ∀ (k s j : Nat), s < 2 ^ k →
    prodAt (bitPairs (F := F) k s) j = if j = s then 1 else 0
  | 0, s, j, hs => by
    have : s = 0 := by simpa using hs
    subst this; simp only [bitPairs, prodAt]
  | k + 1, s, j, hs => by
    simp only [bitPairs, prodAt]
    have hs' : s / 2 < 2 ^ k := by rw [Nat.pow_succ] at hs; omega
    rw [prodAt_bitPairs k (s / 2) (j / 2) hs']
    by_cases hj : j = s
    · subst hj; split <;> simp only [↓reduceIte] <;> grind
    · have : ¬ (j % 2 = s % 2 ∧ j / 2 = s / 2) := fun ⟨a, b⟩ => hj (by omega)
      by_cases hm : j % 2 = s % 2
      · have hd : j / 2 ≠ s / 2 := fun h => this ⟨hm, h⟩
        simp only [hd, ↓reduceIte, hj]; grind
      · have hj2 : j % 2 = 1 ↔ ¬ s % 2 = 1 := by omega
        by_cases hs1 : s % 2 = 1
        · have : ¬ j % 2 = 1 := by omega
          simp only [hs1, this, ↓reduceIte, hj]; split <;> grind
        · have : j % 2 = 1 := by omega
          simp only [hs1, this, ↓reduceIte, hj]; split <;> grind

/-! ## Prefix sums over copies -/

/-- `Σ_{c < n} prodAt ps c`. -/
def prefixSum (ps : List (F × F)) (n : Nat) : F := lsum (List.range n) (prodAt ps)

theorem prefixSum_nil (n : Nat) : prefixSum ([] : List (F × F)) n = if 1 ≤ n then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prefixSum at *
    rw [lsum_range_succ, ih]
    cases n <;> simp [prodAt] <;> grind

theorem prefixSum_succ (ps : List (F × F)) (n : Nat) :
    prefixSum ps (n + 1) = prefixSum ps n + prodAt ps n := lsum_range_succ _ _

/-- **One bit of the copy index.** -/
theorem prefixSum_cons (p : F × F) (ps : List (F × F)) : ∀ n : Nat,
    prefixSum (p :: ps) n = p.1 * prefixSum ps ((n + 1) / 2) + p.2 * prefixSum ps (n / 2)
  | 0 => by
    rw [show (0 + 1) / 2 = 0 by decide]
    simp only [prefixSum, List.range_zero, lsum_nil]; grind
  | n + 1 => by
    rw [prefixSum_succ, prefixSum_cons p ps n]
    simp only [prodAt]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e1 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      have e2 : (n + 1) / 2 = n / 2 := by omega
      rw [e1, prefixSum_succ, e2]
      simp only [h, show ¬ (0 = 1) by decide, ↓reduceIte]
      grind
    · have e1 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      have e2 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [e1, e2, prefixSum_succ]
      simp only [h, ↓reduceIte]
      grind

/-- **A group of copies.** For copies `c0 .. c0 + 2^m` (`c0 % 2^m = 0`), entry `c0 + c` of the
product table of `ps` is the table of the copy bits below `m` at `c` times the fixed factor of the
bits above `m` at `c0 / 2^m`. -/
theorem prodAt_group (ps : List (F × F)) (m c0 c : Nat) (hm : m ≤ ps.length) (hc0 : c0 % 2 ^ m = 0)
    (hc : c < 2 ^ m) :
    prodAt (ps.take m) c * prodAt (ps.drop m) (c0 / 2 ^ m) = prodAt ps (c0 + c) := by
  have ht : (ps.take m).length = m := by simp; omega
  obtain ⟨q, rfl⟩ : ∃ q, c0 = 2 ^ m * q := ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc0)).symm⟩
  have := prodAt_append (ps.take m) (ps.drop m) c q (by rw [ht]; exact hc)
  rw [List.take_append_drop, ht] at this
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos m), ← this, Nat.add_comm]

theorem eqIdx_group (x : List F) (m c0 c : Nat) (hm : m ≤ x.length) (hc0 : c0 % 2 ^ m = 0) (hc : c < 2 ^ m) :
    eqIdx (x.take m) c * eqIdx (x.drop m) (c0 / 2 ^ m) = eqIdx x (c0 + c) := by
  unfold eqIdx eqPairs
  rw [List.map_take, List.map_drop]
  exact prodAt_group _ m c0 c (by simpa using hm) hc0 hc

/-- **The copies' eq table sums to one.** -/
theorem prefixSum_eqPairs_cube : ∀ x : List F, prefixSum (eqPairs x) (2 ^ x.length) = 1
  | [] => by simp [eqPairs, prefixSum_nil]
  | a :: x => by
    simp only [eqPairs, List.map_cons, List.length_cons]
    rw [prefixSum_cons, show (2 ^ (x.length + 1) + 1) / 2 = 2 ^ x.length by rw [Nat.pow_succ]; omega,
      show 2 ^ (x.length + 1) / 2 = 2 ^ x.length by rw [Nat.pow_succ]; omega]
    have := prefixSum_eqPairs_cube x
    unfold eqPairs at this
    rw [this]
    grind

/-- `(prefixSum ps m, prefixSum ps (m + 1))` in one pass from the top bit: what
`template::copy_factor` computes. -/
def prefixPair : List (F × F) → Nat → F × F
  | [], m => (if 1 ≤ m then 1 else 0, 1)
  | p :: ps, m =>
    let ab := prefixPair ps (m / 2)
    if m % 2 = 0 then (p.1 * ab.1 + p.2 * ab.1, p.1 * ab.2 + p.2 * ab.1)
    else (p.1 * ab.2 + p.2 * ab.1, p.1 * ab.2 + p.2 * ab.2)

theorem prefixPair_eq : ∀ (ps : List (F × F)) (m : Nat), prefixPair ps m = (prefixSum ps m, prefixSum ps (m + 1))
  | [], m => by simp only [prefixPair, prefixSum_nil, show 1 ≤ m + 1 by omega, ↓reduceIte]
  | p :: ps, m => by
    simp only [prefixPair, prefixPair_eq ps (m / 2), prefixSum_cons]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp only [h, ↓reduceIte]
      rw [show (m + 1) / 2 = m / 2 by omega, show (m + 1 + 1) / 2 = m / 2 + 1 by omega]
    · simp only [h, show ¬ (1 = 0) by decide, ↓reduceIte]
      rw [show (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1 + 1) / 2 = m / 2 + 1 by omega]

/-- Pairs of `eq(g, ·) eq(u, ·) eq(v, ·)`. -/
def eq3Pairs : List F → List F → List F → List (F × F)
  | g :: gs, u :: us, v :: vs => ((1 - g) * (1 - u) * (1 - v), g * u * v) :: eq3Pairs gs us vs
  | _, _, _ => []

theorem eq3_prodAt : ∀ (g u v : List F), g.length = u.length → u.length = v.length → ∀ c : Nat,
    eqIdx g c * eqIdx u c * eqIdx v c = prodAt (eq3Pairs g u v) c
  | [], [], [], _, _, c => by
    simp only [eqIdx, eqPairs, List.map_nil, prodAt, eq3Pairs]; split <;> grind
  | g :: gs, u :: us, v :: vs, h1, h2, c => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    have ih := eq3_prodAt gs us vs h1 h2 (c / 2)
    simp only [eqIdx, eqPairs, List.map_cons, prodAt, eq3Pairs] at ih ⊢
    rw [← ih]
    split <;> grind
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h

/-! ## The wiring of a stack of copies -/

/-- One entry `coeff · V[left] · V[right]` into output `out`. -/
structure Entry (F : Type) where
  out : Nat
  left : Nat
  right : Nat
  coeff : F

/-- The multilinear extension of a layer's wiring at `(g, u, v)`. -/
def wiringMle (es : List (Entry F)) (g u v : List F) : F :=
  lsum es fun e => e.coeff * eqIdx g e.out * eqIdx u e.left * eqIdx v e.right

/-- `n` copies of a layer with blocks of `2^a` outputs and `2^b` inputs. -/
def stackEntries (n a b : Nat) (es : List (Entry F)) : List (Entry F) :=
  (List.range n).flatMap fun c =>
    es.map fun e => ⟨e.out + 2 ^ a * c, e.left + 2 ^ b * c, e.right + 2 ^ b * c, e.coeff⟩

/-- **The wiring of `n` copies factors.** At points split into per-copy low parts (`a`, `b`
coordinates) and copy high parts, the stacked layer's wiring extension is the one copy's times the
copy factor `Σ_{c < n} eq(g_hi, c) eq(u_hi, c) eq(v_hi, c)`. -/
theorem wiringMle_stack (n a b : Nat) (es : List (Entry F))
    (hes : ∀ e ∈ es, e.out < 2 ^ a ∧ e.left < 2 ^ b ∧ e.right < 2 ^ b)
    (gl gh ul uh vl vh : List F) (hg : gl.length = a) (hu : ul.length = b) (hv : vl.length = b)
    (h1 : gh.length = uh.length) (h2 : uh.length = vh.length) :
    wiringMle (stackEntries n a b es) (gl ++ gh) (ul ++ uh) (vl ++ vh) =
      wiringMle es gl ul vl * prefixSum (eq3Pairs gh uh vh) n := by
  unfold wiringMle stackEntries prefixSum
  rw [lsum_flatMap, lsum_mul_left]
  refine lsum_congr _ _ _ fun c _ => ?_
  rw [lsum_map, lsum_mul_right]
  refine lsum_congr _ _ _ fun e he => ?_
  obtain ⟨ho, hl, hr⟩ := hes e he
  simp only
  rw [eqIdx_append' gl gh a _ _ hg ho, eqIdx_append' ul uh b _ _ hu hl, eqIdx_append' vl vh b _ _ hv hr,
    ← eq3_prodAt gh uh vh h1 h2 c]
  grind

/-! ## Folding the weights -/

/-- One pairwise fold, `w'(i) = w(2i) + r (w(2i+1) - w(2i))`. -/
def foldW (r : F) (w : Nat → F) : Nat → F := fun i => w (2 * i) + r * (w (2 * i + 1) - w (2 * i))

/-- Fold by every challenge in order (`basefold`: the `fold0` challenges, then each round's). -/
def foldAll : List F → (Nat → F) → Nat → F
  | [], w => w
  | r :: rs, w => foldAll rs (foldW r w)

theorem foldAll_append (rs ss : List F) (w : Nat → F) :
    foldAll (rs ++ ss) w = foldAll ss (foldAll rs w) := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih => exact ih (foldW r w)

/-- **Folding is the multilinear extension in the low bits.** -/
theorem foldAll_eq : ∀ (rs : List F) (w : Nat → F) (i : Nat),
    foldAll rs w i = lsum (List.range (2 ^ rs.length)) fun x => eqIdx rs x * w (x + 2 ^ rs.length * i)
  | [], w, i => by
    simp only [foldAll, List.length_nil, Nat.pow_zero, List.range_one, lsum_cons, lsum_nil, eqIdx,
      eqPairs, List.map_nil, prodAt, ↓reduceIte, Nat.one_mul, Nat.zero_add]; grind
  | r :: rs, w, i => by
    simp only [foldAll, List.length_cons]
    rw [foldAll_eq rs (foldW r w) i, Nat.pow_succ, Nat.mul_comm (2 ^ rs.length) 2, lsum_range_double]
    refine lsum_congr _ _ _ fun x _ => ?_
    simp only [foldW, eqIdx, eqPairs, List.map_cons, prodAt]
    have e0 : 2 * (x + 2 ^ rs.length * i) = 2 * x + 2 * 2 ^ rs.length * i := by grind
    have e1 : 2 * x + 2 * 2 ^ rs.length * i + 1 = 2 * x + 1 + 2 * 2 ^ rs.length * i := by omega
    rw [e0, e1]
    simp only [Nat.mul_mod_right, show (2 * x + 1) % 2 = 1 by omega, show ¬ (0 = 1) by decide,
      ↓reduceIte, Nat.mul_div_cancel_left _ (show 0 < 2 by decide),
      show (2 * x + 1) / 2 = x by omega]
    grind

theorem foldAll_smul (c : F) : ∀ (rs : List F) (w : Nat → F) (i : Nat),
    foldAll rs (fun j => c * w j) i = c * foldAll rs w i
  | [], _, _ => rfl
  | r :: rs, w, i => by
    simp only [foldAll]
    have : foldW r (fun j => c * w j) = fun j => c * foldW r w j := by
      funext j; simp only [foldW]; grind
    rw [this, foldAll_smul c rs (foldW r w) i]

/-- `Π_t (p_t.1 (1 - r_t) + p_t.2 r_t)` over the first `|rs|` pairs. -/
def linAt : List (F × F) → List F → F
  | p :: ps, r :: rs => (p.1 * (1 - r) + p.2 * r) * linAt ps rs
  | _, _ => 1

/-- **A product table folds to a product table.** -/
theorem foldAll_prodAt : ∀ (rs : List F) (ps : List (F × F)), rs.length ≤ ps.length → ∀ i : Nat,
    foldAll rs (prodAt ps) i = linAt ps rs * prodAt (ps.drop rs.length) i
  | [], ps, _, i => by cases ps <;> simp [foldAll, linAt] <;> grind
  | r :: rs, [], h, _ => by simp at h
  | r :: rs, p :: ps, h, i => by
    simp only [foldAll, linAt, List.length_cons, List.drop_succ_cons]
    have hf : foldW r (prodAt (p :: ps)) = fun j => (p.1 * (1 - r) + p.2 * r) * prodAt ps j := by
      funext j
      simp only [foldW, prodAt, Nat.mul_mod_right, show (2 * j + 1) % 2 = 1 by omega,
        show ¬ (0 = 1) by decide, ↓reduceIte, Nat.mul_div_cancel_left _ (show 0 < 2 by decide),
        show (2 * j + 1) / 2 = j by omega]
      grind
    rw [hf, foldAll_smul, foldAll_prodAt rs ps (by simp at h; omega) i]
    grind

/-! ## Weight terms -/

/-- A weight term (`linear_form::Term`): a sparse table `(x, c)` on the low `m` bits times the
product table of `high` on the bits above. -/
def termVal (m : Nat) (sparse : List (Nat × F)) (high : List (F × F)) (j : Nat) : F :=
  lsum sparse (fun s => if j % 2 ^ m = s.1 then s.2 else 0) * prodAt high (j / 2 ^ m)

/-- **A term folded by at least its sparse bits** (`m ≤ |rs|`): the sparse table's extension at
the first `m` challenges, times the product over the next ones, times the product table of the
rest. -/
theorem foldAll_term_le (m : Nat) (sparse : List (Nat × F)) (high : List (F × F))
    (hs : ∀ s ∈ sparse, s.1 < 2 ^ m) (rs : List F) (hm : m ≤ rs.length)
    (hh : rs.length - m ≤ high.length) (i : Nat) :
    foldAll rs (termVal m sparse high) i =
      lsum sparse (fun s => s.2 * eqIdx (rs.take m) s.1) * linAt high (rs.drop m) *
        prodAt (high.drop (rs.length - m)) i := by
  have ht : (rs.take m).length = m := by simp; omega
  have h1 : foldAll (rs.take m) (termVal m sparse high) =
      fun j => lsum sparse (fun s => s.2 * eqIdx (rs.take m) s.1) * prodAt high j := by
    funext j
    rw [foldAll_eq, ht]
    unfold termVal
    have : ∀ x, x < 2 ^ m → (x + 2 ^ m * j) % 2 ^ m = x ∧ (x + 2 ^ m * j) / 2 ^ m = j := fun x hx => by
      refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx], ?_⟩
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [lsum_congr _ (fun x => (lsum sparse fun s => if x = s.1 then s.2 * eqIdx (rs.take m) x else 0) * prodAt high j)
      _ fun x hx => by
        obtain ⟨e1, e2⟩ := this x (List.mem_range.1 hx)
        rw [e1, e2, mul_assoc', lsum_mul_left]
        congr 1
        refine lsum_congr _ _ _ fun s _ => ?_
        split <;> grind]
    rw [← lsum_mul_right]
    congr 1
    have swap : ∀ (xs : List Nat), lsum xs (fun x => lsum sparse fun s => if x = s.1 then s.2 * eqIdx (rs.take m) x else 0)
        = lsum sparse fun s => lsum xs fun x => if x = s.1 then s.2 * eqIdx (rs.take m) x else 0 := by
      intro xs
      induction xs with
      | nil => simp only [lsum_nil]; exact (lsum_zero sparse).symm
      | cons x xs ih => rw [lsum_cons, ih, ← lsum_add]; rfl
    rw [swap]
    refine lsum_congr _ _ _ fun s hs' => ?_
    rw [lsum_range_ite (fun x => s.2 * eqIdx (rs.take m) x)]
    simp only [hs s hs', ↓reduceIte]
  have hsplit : foldAll rs (termVal m sparse high) =
      foldAll (rs.drop m) (foldAll (rs.take m) (termVal m sparse high)) := by
    rw [← foldAll_append, List.take_append_drop]
  rw [hsplit, h1, foldAll_smul, foldAll_prodAt (rs.drop m) high (by simp; omega) i, List.length_drop]
  grind

/-- **A term folded by fewer challenges than its sparse bits** (`|rs| < m`, the point terms): each
sparse entry lands at output `i` when its bits above the challenges are `i`'s low `m - |rs|` bits,
weighted by `eq(rs, ·)` at its low bits. -/
theorem foldAll_term_gt (m : Nat) (sparse : List (Nat × F)) (high : List (F × F))
    (rs : List F) (hm : rs.length < m) (i : Nat) :
    foldAll rs (termVal m sparse high) i =
      lsum sparse (fun s => if s.1 / 2 ^ rs.length = i % 2 ^ (m - rs.length)
        then s.2 * eqIdx rs (s.1 % 2 ^ rs.length) else 0) * prodAt high (i / 2 ^ (m - rs.length)) := by
  rw [foldAll_eq]
  generalize hM : rs.length = M at *
  generalize hd : m - M = d
  have hmd : 2 ^ m = 2 ^ M * 2 ^ d := by rw [← Nat.pow_add]; congr 1; omega
  have key : ∀ x, x < 2 ^ M → (x + 2 ^ M * i) % 2 ^ m = x + 2 ^ M * (i % 2 ^ d) ∧
      (x + 2 ^ M * i) / 2 ^ m = i / 2 ^ d := by
    intro x hx
    have hlt : x + 2 ^ M * (i % 2 ^ d) < 2 ^ m := by
      rw [hmd]
      have : i % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have : 2 ^ M * (i % 2 ^ d) ≤ 2 ^ M * (2 ^ d - 1) := Nat.mul_le_mul_left _ (by omega)
      have : 2 ^ M * (2 ^ d - 1) = 2 ^ M * 2 ^ d - 2 ^ M := by rw [Nat.mul_sub_one]
      have : 2 ^ M ≤ 2 ^ M * 2 ^ d := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)
      omega
    have hsplit : x + 2 ^ M * i = (x + 2 ^ M * (i % 2 ^ d)) + 2 ^ m * (i / 2 ^ d) := by
      rw [hmd]
      have := Nat.mod_add_div i (2 ^ d)
      calc x + 2 ^ M * i = x + 2 ^ M * (i % 2 ^ d + 2 ^ d * (i / 2 ^ d)) := by rw [this]
        _ = _ := by rw [Nat.mul_add, Nat.mul_assoc]; omega
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  have hiff : ∀ x s, x < 2 ^ M → (x + 2 ^ M * (i % 2 ^ d) = s ↔ x = s % 2 ^ M ∧ s / 2 ^ M = i % 2 ^ d) := by
    intro x s hx
    constructor
    · intro h; subst h
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt hx, Nat.zero_add]
    · rintro ⟨h1, h2⟩
      rw [h1, ← h2]; exact Nat.mod_add_div s (2 ^ M)
  unfold termVal
  rw [lsum_mul_right]
  rw [lsum_congr _ (fun x => lsum sparse fun s => if x = s.1 % 2 ^ M then
      (if s.1 / 2 ^ M = i % 2 ^ d then eqIdx rs x * s.2 * prodAt high (i / 2 ^ d) else 0) else 0) _
    fun x hx => by
      obtain ⟨e1, e2⟩ := key x (List.mem_range.1 hx)
      rw [e1, e2, mul_assoc', lsum_mul_left, lsum_mul_right]
      refine lsum_congr _ _ _ fun s _ => ?_
      by_cases h : x + 2 ^ M * (i % 2 ^ d) = s.1
      · have h3 := (hiff x s.1 (List.mem_range.1 hx)).1 h
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h3.1),
          ite_eq_left_of_eq_true _ _ (eq_true h3.2)]
      · have : ¬ (x = s.1 % 2 ^ M ∧ s.1 / 2 ^ M = i % 2 ^ d) := fun h' =>
          h ((hiff x s.1 (List.mem_range.1 hx)).2 h')
        simp only [h, ↓reduceIte]
        by_cases hx' : x = s.1 % 2 ^ M
        · have h2 : ¬ s.1 / 2 ^ M = i % 2 ^ d := fun h2 => this ⟨hx', h2⟩
          simp only [hx', ↓reduceIte, h2]; grind
        · simp only [hx', ↓reduceIte]; grind]
  rw [lsum_comm]
  refine lsum_congr _ _ _ fun s _ => ?_
  rw [lsum_range_ite (fun x => if s.1 / 2 ^ M = i % 2 ^ d then eqIdx rs x * s.2 * prodAt high (i / 2 ^ d) else 0)
    (2 ^ M) (s.1 % 2 ^ M), ite_eq_left_of_eq_true _ _ (eq_true (Nat.mod_lt _ (Nat.two_pow_pos M)))]
  split <;> grind

/-! ## Regions of copies -/

/-- A region of the committed input (`sidecar.rs`, `Region`): slots `lo .. lo + 2^e` of copies
`c0 .. c0 + 2^m`, copy `c0 + c`'s slot `lo + u` at committed index `base + u + 2^e c`. -/
structure Region where
  lo : Nat
  e : Nat
  base : Nat
  c0 : Nat
  m : Nat

/-- **A region's weight on committed slot `j`** (`sidecar.rs`, `InputLayout::region_term`): a
weight `W` on the region's slot `lo + j mod 2^e`, the fixed factor of the copy bits at and above
`m` at `c0 / 2^m`, and above the low `e` bits the product table of the copy pairs below `m` and the
region's index. -/
def regionVal (W : Nat → F) (ps : List (F × F)) (L : Nat) (r : Region) (j : Nat) : F :=
  W (r.lo + j % 2 ^ r.e) * prodAt (ps.drop r.m) (r.c0 / 2 ^ r.m) *
    prodAt (ps.take r.m ++ bitPairs (L - (r.e + r.m)) (r.base / 2 ^ (r.e + r.m))) (j / 2 ^ r.e)

/-- **A region's weight at a placed slot**: at the committed index of copy `c0 + c`'s slot
`lo + u`, `W (lo + u)` times entry `c0 + c` of the copy table. -/
theorem regionVal_at (W : Nat → F) (ps : List (F × F)) (L : Nat) (r : Region) (u c : Nat)
    (hm : r.m ≤ ps.length) (hc0 : r.c0 % 2 ^ r.m = 0) (hb : r.base % 2 ^ (r.e + r.m) = 0)
    (hbL : r.base < 2 ^ L) (hL : r.e + r.m ≤ L) (hu : u < 2 ^ r.e) (hc : c < 2 ^ r.m) :
    regionVal W ps L r (r.base + u + 2 ^ r.e * c) = W (r.lo + u) * prodAt ps (r.c0 + c) := by
  obtain ⟨lo, e, base, c0, m⟩ := r
  simp only at *
  have ht : (ps.take m).length = m := by simp; omega
  obtain ⟨Q, rfl⟩ : ∃ Q, base = 2 ^ (e + m) * Q := ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)).symm⟩
  have hQ : 2 ^ (e + m) * Q / 2 ^ (e + m) = Q := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  have hQL : Q < 2 ^ (L - (e + m)) := by
    rw [← hQ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hL]; exact hbL
  have hj : 2 ^ (e + m) * Q + u + 2 ^ e * c = u + 2 ^ e * (c + 2 ^ (ps.take m).length * Q) := by
    rw [ht, Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc]; grind
  unfold regionVal
  rw [hQ, hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e),
    Nat.div_eq_of_lt hu, Nat.zero_add, prodAt_append _ _ _ _ (by rw [ht]; exact hc), prodAt_bitPairs _ _ _ hQL,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ← prodAt_group ps m c0 c hm hc0 hc]
  grind

/-- **A region's weight off the region is `0`.** -/
theorem regionVal_outside (W : Nat → F) (ps : List (F × F)) (L : Nat) (r : Region) (j : Nat)
    (hm : r.m ≤ ps.length) (hbL : r.base < 2 ^ L) (hL : r.e + r.m ≤ L)
    (hj : j / 2 ^ (r.e + r.m) ≠ r.base / 2 ^ (r.e + r.m)) :
    regionVal W ps L r j = 0 := by
  obtain ⟨lo, e, base, c0, m⟩ := r
  simp only at *
  have ht : (ps.take m).length = m := by simp; omega
  have hRb : base / 2 ^ (e + m) < 2 ^ (L - (e + m)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hL]; exact hbL
  have h1 : j / 2 ^ e = (j / 2 ^ e) % 2 ^ (ps.take m).length + 2 ^ (ps.take m).length * (j / 2 ^ (e + m)) := by
    rw [ht, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  unfold regionVal
  rw [h1, prodAt_append _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)), prodAt_bitPairs _ _ _ hRb,
    ite_eq_right_of_eq_false _ _ (eq_false hj)]
  grind

/-- **A region's sum against `V_D`**: over every committed index, the region's weight against
`V` is the sum over its copies `c0 + c` and slots `lo + u`. -/
theorem region_sum (W : Nat → F) (ps : List (F × F)) (L : Nat) (r : Region) (V : Nat → F)
    (hm : r.m ≤ ps.length) (hc0 : r.c0 % 2 ^ r.m = 0) (hb : r.base % 2 ^ (r.e + r.m) = 0)
    (hbL : r.base < 2 ^ L) (hL : r.e + r.m ≤ L) :
    lsum (List.range (2 ^ L)) (fun j => regionVal W ps L r j * V j) =
      lsum (List.range (2 ^ r.m)) fun c => prodAt ps (r.c0 + c) *
        lsum (List.range (2 ^ r.e)) fun u => W (r.lo + u) * V (r.base + u + 2 ^ r.e * c) := by
  let f : Nat → F := fun j => regionVal W ps L r j * V j
  have hQ : r.base = 2 ^ (r.e + r.m) * (r.base / 2 ^ (r.e + r.m)) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)).symm
  have hQL : r.base / 2 ^ (r.e + r.m) < 2 ^ (L - (r.e + r.m)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hL]; exact hbL
  have h2L : 2 ^ (r.e + r.m) * 2 ^ (L - (r.e + r.m)) = 2 ^ L := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hL]
  have s1 := lsum_range_mul f (2 ^ (r.e + r.m)) (2 ^ (L - (r.e + r.m)))
  rw [h2L] at s1
  have s2 : ∀ q, q < 2 ^ (L - (r.e + r.m)) →
      lsum (List.range (2 ^ (r.e + r.m))) (fun j => f (j + 2 ^ (r.e + r.m) * q)) =
        if q = r.base / 2 ^ (r.e + r.m) then lsum (List.range (2 ^ (r.e + r.m))) (fun j => f (j + r.base)) else 0 := by
    intro q _
    by_cases hq : q = r.base / 2 ^ (r.e + r.m)
    · rw [ite_eq_left hq, hq, ← hQ]
    · rw [ite_eq_right hq]
      refine Eq.trans (lsum_congr _ (fun _ => (0 : F)) _ fun j hj => ?_) (lsum_zero _)
      have hj' := List.mem_range.1 hj
      have hd : (j + 2 ^ (r.e + r.m) * q) / 2 ^ (r.e + r.m) = q := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj', Nat.zero_add]
      show regionVal W ps L r _ * _ = 0
      rw [regionVal_outside W ps L r _ hm hbL hL (by rw [hd]; exact hq)]
      grind
  rw [s1, lsum_congr _ _ _ fun q hq => s2 q (List.mem_range.1 hq), lsum_range_ite _ _ _, ite_eq_left hQL]
  have s3 := lsum_range_mul (fun j => f (j + r.base)) (2 ^ r.e) (2 ^ r.m)
  rw [← Nat.pow_add] at s3
  rw [s3]
  refine lsum_congr _ _ _ fun c hc => ?_
  rw [lsum_mul_left]
  refine lsum_congr _ _ _ fun u hu => ?_
  show regionVal W ps L r _ * _ = _
  rw [show u + 2 ^ r.e * c + r.base = r.base + u + 2 ^ r.e * c by omega,
    regionVal_at W ps L r u c hm hc0 hb hbL hL (List.mem_range.1 hu) (List.mem_range.1 hc)]
  grind

/-! ## The layout of the committed input -/

/-- The binary digits `e ≤ M` of `N`, largest first. -/
def digs (N M : Nat) : List Nat := (List.range (M + 1)).reverse.filter fun e => N.testBit e

theorem digs_succ (N M : Nat) :
    digs N (M + 1) = if N.testBit (M + 1) then (M + 1) :: digs N M else digs N M := by
  unfold digs
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.filter_cons]

theorem mem_digs {N M e : Nat} (h : e ∈ digs N M) : e ≤ M ∧ N.testBit e = true := by
  simp only [digs, List.mem_filter, List.mem_reverse, List.mem_range] at h
  exact ⟨by omega, h.2⟩

/-- **A digit's place**: digit `2^e` of `N` sits at `N / 2^(e+1) · 2^(e+1)` (after the larger
digits), aligned to `2^e`, and ends at or before `N`. -/
theorem digit_place {N e : Nat} (hb : N.testBit e = true) :
    N / 2 ^ (e + 1) * 2 ^ (e + 1) % 2 ^ e = 0 ∧ N / 2 ^ (e + 1) * 2 ^ (e + 1) + 2 ^ e ≤ N := by
  have hbit : N / 2 ^ e % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
  generalize hQ : N / 2 ^ (e + 1) = Q
  have hq : N / 2 ^ e = 2 * Q + 1 := by
    rw [← hQ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  have hdm : N / 2 ^ e * 2 ^ e ≤ N := Nat.div_mul_le_self _ _
  rw [hq] at hdm
  have hlo : Q * 2 ^ (e + 1) = 2 * Q * 2 ^ e := by rw [Nat.pow_succ]; grind
  have hlo2 : (2 * Q + 1) * 2 ^ e = 2 * Q * 2 ^ e + 2 ^ e := by grind
  refine ⟨by rw [hlo, Nat.mul_mod_left], by omega⟩

/-- **The digits of `N < 2^(M+1)` sum to `N`.** -/
theorem digs_sum : ∀ (M N : Nat), N < 2 ^ (M + 1) → ((digs N M).map (2 ^ ·)).sum = N
  | 0, N, h => by
    rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl <;> decide
  | M + 1, N, h => by
    rw [digs_succ]
    by_cases hN : N < 2 ^ (M + 1)
    · rw [Nat.testBit_lt_two_pow hN]
      exact digs_sum M N hN
    · obtain ⟨N', rfl⟩ : ∃ N', N = 2 ^ (M + 1) + N' := ⟨N - 2 ^ (M + 1), by omega⟩
      have hN' : N' < 2 ^ (M + 1) := by rw [Nat.pow_succ] at h; omega
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hN']
      simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
      have : digs (2 ^ (M + 1) + N') M = digs N' M := by
        unfold digs
        refine List.filter_congr fun e he => ?_
        simp only [List.mem_reverse, List.mem_range] at he
        rw [Nat.testBit_two_pow_add_gt (by omega)]
      rw [this, digs_sum M N' hN']

/-- **Digit blocks cover `0 .. N` once.** -/
theorem digs_cover (f : Nat → F) (N M : Nat) (h : N < 2 ^ (M + 1)) :
    lsum (digs N M) (fun e => lsum (List.range (2 ^ e)) fun u => f (N / 2 ^ (e + 1) * 2 ^ (e + 1) + u)) =
      lsum (List.range N) f := by
  unfold digs
  rw [lsum_filter, lsum_reverse]
  have := digits_cover f (M + 1) N 0 h
  simp only [Nat.zero_add] at this
  exact this

/-- `InputLayout::new`'s cells before stacking: one per set digit `2^e` of `inSize` (`e ≤ lb`) and
set digit `2^m` of `n` (`m ≤ lc`), its slots after those of the larger digits of `inSize`, its
copies after those of the larger digits of `n`. -/
def cells (inSize lb n lc : Nat) : List Region :=
  (digs inSize lb).flatMap fun e => (digs n lc).map fun m =>
    ⟨inSize / 2 ^ (e + 1) * 2 ^ (e + 1), e, 0, n / 2 ^ (m + 1) * 2 ^ (m + 1), m⟩

/-- Larger regions first (`2^(e+m)` slots). -/
def bySize (a b : Region) : Bool := decide (b.e + b.m ≤ a.e + a.m)

/-- Stack the regions down from `top`, each below the one before. -/
def stackDown : Nat → List Region → List Region
  | _, [] => []
  | top, r :: rs => { r with base := top - 2 ^ (r.e + r.m) } :: stackDown (top - 2 ^ (r.e + r.m)) rs

/-- **`InputLayout::new(inSize, lb, lc, n, L)`'s regions**: the cells, larger first (a stable sort,
as the Rust's `sort_by_key`), stacked down from `2^L`. -/
def regions (inSize lb n lc L : Nat) : List Region :=
  stackDown (2 ^ L) ((cells inSize lb n lc).mergeSort bySize)

/-- The slots the regions occupy. -/
def sizeSum : List Region → Nat
  | [] => 0
  | r :: rs => 2 ^ (r.e + r.m) + sizeSum rs

theorem sizeSum_perm {xs ys : List Region} (h : xs.Perm ys) : sizeSum xs = sizeSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sizeSum, ih]
  | swap x y l => simp only [sizeSum]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sizeSum_append : ∀ xs ys : List Region, sizeSum (xs ++ ys) = sizeSum xs + sizeSum ys
  | [], ys => by simp [sizeSum]
  | x :: xs, ys => by simp only [List.cons_append, sizeSum, sizeSum_append xs ys]; omega

theorem sizeSum_row (lo e c : Nat → Nat) (e0 : Nat) : ∀ l : List Nat,
    sizeSum (l.map fun m => (⟨lo m, e0, 0, c m, m⟩ : Region)) = 2 ^ e0 * (l.map (2 ^ ·)).sum
  | [] => by simp [sizeSum]
  | m :: l => by
    simp only [List.map_cons, sizeSum, List.sum_cons, sizeSum_row lo e c e0 l, Nat.pow_add, Nat.mul_add]

/-- **The cells occupy `inSize · n` slots.** -/
theorem sizeSum_cells (inSize lb n lc : Nat) (hin : inSize < 2 ^ (lb + 1)) (hn : n < 2 ^ (lc + 1)) :
    sizeSum (cells inSize lb n lc) = inSize * n := by
  have key : ∀ l : List Nat, sizeSum (l.flatMap fun e => (digs n lc).map fun m =>
      (⟨inSize / 2 ^ (e + 1) * 2 ^ (e + 1), e, 0, n / 2 ^ (m + 1) * 2 ^ (m + 1), m⟩ : Region)) =
      (l.map (2 ^ ·)).sum * n := by
    intro l
    induction l with
    | nil => simp [sizeSum]
    | cons e l ih =>
      rw [List.flatMap_cons, sizeSum_append, ih,
        sizeSum_row (fun _ => inSize / 2 ^ (e + 1) * 2 ^ (e + 1)) (fun _ => e) (fun m => n / 2 ^ (m + 1) * 2 ^ (m + 1)),
        digs_sum lc n hn, List.map_cons, List.sum_cons, Nat.add_mul]
  unfold cells
  rw [key, digs_sum lb inSize hin]

theorem stackDown_base (G : Region → F) (hG : ∀ r b, G { r with base := b } = G r) :
    ∀ (top : Nat) (rs : List Region), lsum (stackDown top rs) G = lsum rs G
  | _, [] => rfl
  | top, r :: rs => by rw [stackDown, lsum_cons, lsum_cons, hG, stackDown_base G hG _ rs]

/-- **Stacking keeps each region aligned and below `top`**, when the regions come larger first,
each size divides `top`, and their slots fit below it. -/
theorem stackDown_ok : ∀ (top : Nat) (rs : List Region), rs.Pairwise (fun a b => bySize a b = true) →
    (∀ r ∈ rs, 2 ^ (r.e + r.m) ∣ top) → sizeSum rs ≤ top →
    ∀ r ∈ stackDown top rs, (∃ r0 ∈ rs, r = { r0 with base := r.base }) ∧
      r.base % 2 ^ (r.e + r.m) = 0 ∧ r.base + 2 ^ (r.e + r.m) ≤ top
  | _, [], _, _, _, r, hr => by simp [stackDown] at hr
  | top, r0 :: rs, hp, hd, hs, r, hr => by
    rw [List.pairwise_cons] at hp
    simp only [sizeSum] at hs
    have hd0 := hd r0 (List.mem_cons_self ..)
    rw [stackDown, List.mem_cons] at hr
    rcases hr with rfl | hr
    · refine ⟨⟨r0, List.mem_cons_self .., rfl⟩, ?_, by simp only; omega⟩
      simp only
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd0 (Nat.dvd_refl _))
    · have hd' : ∀ r ∈ rs, 2 ^ (r.e + r.m) ∣ top - 2 ^ (r0.e + r0.m) := by
        intro r hr
        have hle : r.e + r.m ≤ r0.e + r0.m := by have := hp.1 r hr; simpa [bySize] using this
        have hdv : 2 ^ (r.e + r.m) ∣ 2 ^ (r0.e + r0.m) := Nat.pow_dvd_pow 2 hle
        exact Nat.dvd_sub (Nat.dvd_trans (hd r (List.mem_cons_of_mem _ hr)) (Nat.dvd_refl _) |> fun h => h) hdv
      obtain ⟨⟨r1, h1, h1e⟩, h2, h3⟩ := stackDown_ok _ rs hp.2 hd' (by omega) r hr
      exact ⟨⟨r1, List.mem_cons_of_mem _ h1, h1e⟩, h2, by omega⟩

/-- **Every region is aligned and fits** (`InputLayout::new` checks `inSize · n ≤ 2^L`;
`Sidecar::build` puts the pads and masks below the regions, so the fit is strict): its slots are
digit `2^e` of `inSize`, its copies digit `2^m` of `n`, its base aligned to its `2^(e+m)` slots. -/
theorem regions_ok {inSize lb n lc L : Nat} (hin : inSize < 2 ^ (lb + 1)) (hn : n < 2 ^ (lc + 1))
    (hfit : inSize * n < 2 ^ L) {r : Region} (hr : r ∈ regions inSize lb n lc L) :
    r.e ≤ lb ∧ r.m ≤ lc ∧ r.lo % 2 ^ r.e = 0 ∧ r.lo + 2 ^ r.e ≤ inSize ∧
      r.c0 % 2 ^ r.m = 0 ∧ r.c0 + 2 ^ r.m ≤ n ∧
      r.base % 2 ^ (r.e + r.m) = 0 ∧ r.base + 2 ^ (r.e + r.m) ≤ 2 ^ L ∧ r.e + r.m < L := by
  have hperm := List.mergeSort_perm (cells inSize lb n lc) bySize
  have hsorted : ((cells inSize lb n lc).mergeSort bySize).Pairwise (fun a b => bySize a b = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp [bySize] at *; omega)
      (fun a b => by simp [bySize]; omega) _
  have hcell : ∀ r ∈ cells inSize lb n lc, r.e ≤ lb ∧ r.m ≤ lc ∧ r.lo % 2 ^ r.e = 0 ∧
      r.lo + 2 ^ r.e ≤ inSize ∧ r.c0 % 2 ^ r.m = 0 ∧ r.c0 + 2 ^ r.m ≤ n := by
    intro r hr
    simp only [cells, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨e, he, m, hm, rfl⟩ := hr
    obtain ⟨he1, he2⟩ := mem_digs he
    obtain ⟨hm1, hm2⟩ := mem_digs hm
    obtain ⟨p1, p2⟩ := digit_place he2
    obtain ⟨q1, q2⟩ := digit_place hm2
    exact ⟨he1, hm1, p1, p2, q1, q2⟩
  have hsz : sizeSum ((cells inSize lb n lc).mergeSort bySize) ≤ 2 ^ L := by
    rw [sizeSum_perm hperm, sizeSum_cells inSize lb n lc hin hn]; omega
  have hdvd : ∀ r ∈ (cells inSize lb n lc).mergeSort bySize, 2 ^ (r.e + r.m) ∣ 2 ^ L := by
    intro r hr
    obtain ⟨-, -, -, h1, -, h2⟩ := hcell r (hperm.mem_iff.1 hr)
    have h3 : 2 ^ (r.e + r.m) ≤ inSize * n := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : 2 ^ (r.e + r.m) < 2 ^ L := by omega
    exact Nat.pow_dvd_pow 2 (Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).1 h4))
  obtain ⟨⟨r0, h0, hr0⟩, hb, hbL⟩ := stackDown_ok _ _ hsorted hdvd hsz r hr
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcell r0 (hperm.mem_iff.1 h0)
  have he : r.e = r0.e := by have := congrArg Region.e hr0; exact this
  have hm : r.m = r0.m := by have := congrArg Region.m hr0; exact this
  have hlo : r.lo = r0.lo := by have := congrArg Region.lo hr0; exact this
  have hc0 : r.c0 = r0.c0 := by have := congrArg Region.c0 hr0; exact this
  rw [he, hm] at hb hbL
  rw [he, hm, hlo, hc0]
  have h3 : 2 ^ (r0.e + r0.m) ≤ inSize * n := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul (by omega) (by omega)
  have h4 : 2 ^ (r0.e + r0.m) < 2 ^ L := by omega
  exact ⟨c1, c2, c3, c4, c5, c6, hb, hbL, (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).1 h4⟩

/-- **The regions hold every copy `c < n`'s slots `0 .. inSize` once.** -/
theorem regions_cover (g : Nat → Nat → F) (inSize lb n lc L : Nat) (hin : inSize < 2 ^ (lb + 1))
    (hn : n < 2 ^ (lc + 1)) :
    lsum (regions inSize lb n lc L) (fun r => lsum (List.range (2 ^ r.m)) fun c =>
        lsum (List.range (2 ^ r.e)) fun u => g (r.c0 + c) (r.lo + u)) =
      lsum (List.range n) fun c => lsum (List.range inSize) fun s => g c s := by
  unfold regions
  rw [stackDown_base _ (fun _ _ => rfl), lsum_perm _ (List.mergeSort_perm _ _)]
  unfold cells
  rw [lsum_flatMap]
  simp only [lsum_map]
  rw [lsum_comm]
  rw [← digs_cover (fun c => lsum (List.range inSize) fun s => g c s) n lc hn]
  refine lsum_congr _ _ _ fun m _ => ?_
  rw [lsum_comm]
  refine lsum_congr _ _ _ fun c _ => ?_
  exact digs_cover (fun s => g (n / 2 ^ (m + 1) * 2 ^ (m + 1) + c) s) inSize lb hin

/-- **The regions' terms against `V_D` read the copies' input** (`sidecar.rs`, every claim on the
committed input: `SidecarInput::add_eval` and the pins of `add_pins`). If `V_D` holds copy `c`'s
slot `s` at its region's index (`hV`, `Sidecar::input`), the sum of every region's weight
`regionVal W ps` against `V_D` is `Σ_{c<n} prodAt ps c Σ_{s<inSize} W s Vin(s + 2^lb c)`: the
copies past `n` are not in it. Who discharges: `hV` the prover's `Sidecar::input` (by reading;
`sidecar.rs`'s test `input_layout_places_every_copy_slot_once_and_its_form_reads_the_virtual_input`
checks it), the sizes `InputLayout::new` and `Sidecar::build`. -/
theorem dense_sum (W : Nat → F) (ps : List (F × F)) (V Vin : Nat → F) (inSize lb n lc L : Nat)
    (hin : inSize < 2 ^ (lb + 1)) (hn : n < 2 ^ (lc + 1)) (hfit : inSize * n < 2 ^ L)
    (hps : lc ≤ ps.length)
    (hV : ∀ r ∈ regions inSize lb n lc L, ∀ c u, c < 2 ^ r.m → u < 2 ^ r.e →
      V (r.base + u + 2 ^ r.e * c) = Vin (r.lo + u + 2 ^ lb * (r.c0 + c))) :
    lsum (List.range (2 ^ L)) (fun j => lsum (regions inSize lb n lc L) (fun r => regionVal W ps L r j) * V j) =
      lsum (List.range n) fun c => prodAt ps c * lsum (List.range inSize) fun s => W s * Vin (s + 2 ^ lb * c) := by
  simp only [lsum_mul_right]
  rw [lsum_comm]
  rw [lsum_congr _ (fun r => lsum (List.range (2 ^ r.m)) fun c =>
      lsum (List.range (2 ^ r.e)) fun u => prodAt ps (r.c0 + c) * (W (r.lo + u) * Vin (r.lo + u + 2 ^ lb * (r.c0 + c)))) _
    fun r hr => by
      obtain ⟨-, hm, -, -, hc0, -, hb, hbL, hL⟩ := regions_ok hin hn hfit hr
      rw [region_sum W ps L r V (by omega) hc0 hb (by have := Nat.two_pow_pos (r.e + r.m); omega) (by omega)]
      refine lsum_congr _ _ _ fun c hc => ?_
      rw [lsum_mul_left]
      refine lsum_congr _ _ _ fun u hu => ?_
      rw [hV r hr c u (List.mem_range.1 hc) (List.mem_range.1 hu)]]
  rw [regions_cover (fun c s => prodAt ps c * (W s * Vin (s + 2 ^ lb * c))) inSize lb n lc L hin hn]
  exact lsum_congr _ _ _ fun c _ => (lsum_mul_left _ _ _).symm

/-! ## The verifier's terms on the regions -/

/-- **The input term of a region** (`SidecarInput::add_eval`): the product the verifier adds for
region `r` at the point `ulo ++ uhi`, `eq(ulo above e, lo / 2^e)` times the group's factor
`eq(uhi above m, c0 / 2^m)` times the product table of `eq(ulo below e)`, `eq(uhi below m)` and the
region's index, is `regionVal (eqIdx ulo) (eqPairs uhi)` at every committed index. -/
theorem input_term (ulo uhi : List F) (L : Nat) (r : Region) (j : Nat) (he : r.e ≤ ulo.length)
    (hlo : r.lo % 2 ^ r.e = 0) :
    eqIdx (ulo.drop r.e) (r.lo / 2 ^ r.e) * eqIdx (uhi.drop r.m) (r.c0 / 2 ^ r.m) *
        prodAt (eqPairs (ulo.take r.e) ++ (eqPairs (uhi.take r.m) ++
          bitPairs (L - (r.e + r.m)) (r.base / 2 ^ (r.e + r.m)))) j =
      regionVal (eqIdx ulo) (eqPairs uhi) L r j := by
  have ht : (eqPairs (ulo.take r.e)).length = r.e := by simp; omega
  have hj : j = j % 2 ^ r.e + 2 ^ (eqPairs (ulo.take r.e)).length * (j / 2 ^ r.e) := by
    rw [ht, Nat.mod_add_div]
  have hlow : eqIdx (ulo.take r.e) (j % 2 ^ r.e) * eqIdx (ulo.drop r.e) (r.lo / 2 ^ r.e) =
      eqIdx ulo (r.lo + j % 2 ^ r.e) := by
    have := eqIdx_append' (ulo.take r.e) (ulo.drop r.e) r.e (j % 2 ^ r.e) (r.lo / 2 ^ r.e) (by simp; omega)
      (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [List.take_append_drop] at this
    rw [← this, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlo), Nat.add_comm]
  unfold regionVal
  rw [hj, prodAt_append _ _ _ _ (by rw [ht]; exact Nat.mod_lt _ (Nat.two_pow_pos _)), ← hj, ← hlow]
  simp only [eqIdx, eqPairs, List.map_take, List.map_drop]
  grind

/-- The weights `w` of the slots `(s, w)` in `pins`, as a function of the slot. -/
def slotW (pins : List (Nat × F)) (s : Nat) : F := lsum pins fun p => if s = p.1 then p.2 else 0

/-- **A pin's term on a region** (`InputLayout::region_term`): the sparse term of the pinned
slots inside region `r` (each at its offset from `lo`), its weights scaled by the group's factor
on the copy bits at and above `m`, with the copy pairs below `m` and the region's index above, is
`regionVal (slotW pins) ps` at every committed index. -/
theorem pin_term (pins : List (Nat × F)) (ps : List (F × F)) (L : Nat) (r : Region) (j : Nat) :
    termVal r.e ((pins.filter fun p => decide (r.lo ≤ p.1 ∧ p.1 < r.lo + 2 ^ r.e)).map fun p =>
        (p.1 - r.lo, p.2 * prodAt (ps.drop r.m) (r.c0 / 2 ^ r.m)))
      (ps.take r.m ++ bitPairs (L - (r.e + r.m)) (r.base / 2 ^ (r.e + r.m))) j =
      regionVal (slotW pins) ps L r j := by
  have hL : lsum ((pins.filter fun p => decide (r.lo ≤ p.1 ∧ p.1 < r.lo + 2 ^ r.e)).map fun p =>
        (p.1 - r.lo, p.2 * prodAt (ps.drop r.m) (r.c0 / 2 ^ r.m))) (fun s => if j % 2 ^ r.e = s.1 then s.2 else 0) =
      slotW pins (r.lo + j % 2 ^ r.e) * prodAt (ps.drop r.m) (r.c0 / 2 ^ r.m) := by
    unfold slotW
    rw [lsum_map, lsum_filter, lsum_mul_right]
    refine lsum_congr _ _ _ fun p _ => ?_
    have hu := Nat.mod_lt j (Nat.two_pow_pos r.e)
    by_cases h : r.lo ≤ p.1 ∧ p.1 < r.lo + 2 ^ r.e
    · rw [ite_eq_left (decide_eq_true h)]
      by_cases h2 : j % 2 ^ r.e = p.1 - r.lo
      · simp only [h2, show r.lo + (p.1 - r.lo) = p.1 by omega, ↓reduceIte]
      · simp only [h2, show ¬ (r.lo + j % 2 ^ r.e = p.1) by omega, ↓reduceIte]; grind
    · rw [ite_eq_right (fun h' => h (of_decide_eq_true h')), ite_eq_right (show ¬ (r.lo + j % 2 ^ r.e = p.1) by omega)]
      grind
  unfold termVal regionVal
  rw [hL]

/-- **The groups' factors sum to the committed copies' eq table** (`InputLayout::groups_sum`): one
group per set digit `2^m` of `n`, its factor `eq(x above m, c0 / 2^m)`, sums to
`Σ_{c < n} eq(x, c)`. -/
theorem groups_sum (x : List F) (n lc : Nat) (hx : lc ≤ x.length) (hn : n < 2 ^ (lc + 1)) :
    lsum (digs n lc) (fun m => eqIdx (x.drop m) (n / 2 ^ (m + 1) * 2 ^ (m + 1) / 2 ^ m)) =
      prefixSum (eqPairs x) n := by
  unfold prefixSum
  rw [← digs_cover (prodAt (eqPairs x)) n lc hn]
  refine lsum_congr _ _ _ fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := mem_digs hm
  obtain ⟨p1, -⟩ := digit_place hm2
  have hcube := prefixSum_eqPairs_cube (x.take m)
  rw [show (x.take m).length = m by simp; omega] at hcube
  unfold prefixSum at hcube
  rw [lsum_congr (fun u => prodAt (eqPairs x) (n / 2 ^ (m + 1) * 2 ^ (m + 1) + u))
    (fun c => eqIdx (x.take m) c * eqIdx (x.drop m) (n / 2 ^ (m + 1) * 2 ^ (m + 1) / 2 ^ m)) _
    fun c hc => (eqIdx_group x m _ c (by omega) p1 (List.mem_range.1 hc)).symm, ← lsum_mul_right]
  unfold eqIdx at *
  rw [hcube]
  grind

/-- **The blocks past the committed copies**: when every block `c ≥ n` of the GKR's input holds
the constant block `K` and copy `c < n`'s slots past `inSize` are zero, `V_in~(ulo ++ uhi)` is the
committed copies' part plus `(1 - Σ_{c<n} eq(uhi, c))` times `K~(ulo)`. -/
theorem stack_eval_split (ulo uhi : List F) (Vin K : Nat → F) (inSize n : Nat) (hn : n ≤ 2 ^ uhi.length)
    (hin : inSize ≤ 2 ^ ulo.length)
    (hpad : ∀ c, n ≤ c → c < 2 ^ uhi.length → ∀ s, s < 2 ^ ulo.length → Vin (s + 2 ^ ulo.length * c) = K s)
    (hzero : ∀ c, c < n → ∀ s, inSize ≤ s → s < 2 ^ ulo.length → Vin (s + 2 ^ ulo.length * c) = 0) :
    lsum (List.range (2 ^ (ulo.length + uhi.length))) (fun v => eqIdx (ulo ++ uhi) v * Vin v) =
      lsum (List.range n) (fun c => eqIdx uhi c *
          lsum (List.range inSize) fun s => eqIdx ulo s * Vin (s + 2 ^ ulo.length * c)) +
        (1 - prefixSum (eqPairs uhi) n) * lsum (List.range (2 ^ ulo.length)) fun s => eqIdx ulo s * K s := by
  rw [Nat.pow_add, lsum_range_mul]
  have hrow : ∀ c, lsum (List.range (2 ^ ulo.length)) (fun s => eqIdx (ulo ++ uhi) (s + 2 ^ ulo.length * c) *
      Vin (s + 2 ^ ulo.length * c)) =
      eqIdx uhi c * lsum (List.range (2 ^ ulo.length)) fun s => eqIdx ulo s * Vin (s + 2 ^ ulo.length * c) := by
    intro c
    rw [lsum_mul_left]
    exact lsum_congr _ _ _ fun s hs => by rw [eqIdx_append ulo uhi s c (List.mem_range.1 hs)]; grind
  rw [lsum_congr _ _ _ fun c _ => hrow c]
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ uhi.length = n + d := ⟨2 ^ uhi.length - n, by omega⟩
  have hcube := prefixSum_eqPairs_cube uhi
  unfold prefixSum at hcube ⊢
  rw [hd] at hcube ⊢
  rw [lsum_range_add] at hcube ⊢
  have htail : lsum (List.range d) (fun i => eqIdx uhi (n + i) * lsum (List.range (2 ^ ulo.length)) fun s =>
      eqIdx ulo s * Vin (s + 2 ^ ulo.length * (n + i))) =
      lsum (List.range d) (fun i => prodAt (eqPairs uhi) (n + i)) *
        lsum (List.range (2 ^ ulo.length)) fun s => eqIdx ulo s * K s := by
    rw [lsum_mul_right]
    refine lsum_congr _ _ _ fun i hi => ?_
    have hi' := List.mem_range.1 hi
    rw [lsum_congr _ (fun s => eqIdx ulo s * K s) _ fun s hs => by
      rw [hpad (n + i) (by omega) (by omega) s (List.mem_range.1 hs)]]
    rfl
  have hhead : ∀ c, c < n → lsum (List.range (2 ^ ulo.length)) (fun s => eqIdx ulo s * Vin (s + 2 ^ ulo.length * c)) =
      lsum (List.range inSize) fun s => eqIdx ulo s * Vin (s + 2 ^ ulo.length * c) := by
    intro c hc
    obtain ⟨d', hd'⟩ : ∃ d', 2 ^ ulo.length = inSize + d' := ⟨2 ^ ulo.length - inSize, by omega⟩
    rw [show List.range (2 ^ ulo.length) = List.range (inSize + d') by rw [hd'], lsum_range_add,
      lsum_congr _ (fun _ => (0 : F)) (List.range d') fun s hs => by
      rw [hzero c hc (inSize + s) (by omega) (by have := List.mem_range.1 hs; omega)]; grind, lsum_zero]
    grind
  rw [htail, lsum_congr _ _ _ fun c hc => by rw [hhead c (List.mem_range.1 hc)]]
  have : lsum (List.range d) (fun i => prodAt (eqPairs uhi) (n + i)) =
      1 - lsum (List.range n) (prodAt (eqPairs uhi)) := by grind
  rw [this]

/-- One padding block (`Sidecar::input`): slot `0` is one and each chained pair `(ins, outs, fin)`
holds `fin` in both slots. -/
def padBlock (chain : List (Nat × Nat × F)) (s : Nat) : F :=
  (if s = 0 then 1 else 0) + lsum chain fun t => t.2.2 * ((if s = t.1 then 1 else 0) + (if s = t.2.1 then 1 else 0))

theorem lsum_eqIdx_ind (ulo : List F) (a : Nat) (ha : a < 2 ^ ulo.length) :
    lsum (List.range (2 ^ ulo.length)) (fun s => eqIdx ulo s * if s = a then (1 : F) else 0) = eqIdx ulo a := by
  rw [lsum_congr _ (fun s => if s = a then eqIdx ulo s else 0) _ fun s _ => by split <;> grind,
    lsum_range_ite, ite_eq_left_of_eq_true _ _ (eq_true ha)]

/-- **The padding block's extension** is what `SidecarInput::add_eval` adds per unit of the
padding blocks' weight: `eq(ulo, 0) + Σ_j fin_j (eq(ulo, ins_j) + eq(ulo, outs_j))`. -/
theorem padBlock_eval (ulo : List F) (chain : List (Nat × Nat × F))
    (hch : ∀ t ∈ chain, t.1 < 2 ^ ulo.length ∧ t.2.1 < 2 ^ ulo.length) :
    lsum (List.range (2 ^ ulo.length)) (fun s => eqIdx ulo s * padBlock chain s) =
      eqIdx ulo 0 + lsum chain fun t => t.2.2 * (eqIdx ulo t.1 + eqIdx ulo t.2.1) := by
  have e1 : ∀ s, eqIdx ulo s * padBlock chain s = eqIdx ulo s * (if s = 0 then (1 : F) else 0) +
      lsum chain (fun t => t.2.2 * (eqIdx ulo s * (if s = t.1 then (1 : F) else 0) +
        eqIdx ulo s * (if s = t.2.1 then (1 : F) else 0))) := by
    intro s
    unfold padBlock
    rw [Lean.Grind.Semiring.left_distrib, lsum_mul_left]
    exact congrArg (_ + ·) (lsum_congr _ _ _ fun t _ => by grind)
  rw [lsum_congr _ _ _ fun s _ => e1 s, lsum_add, lsum_comm, lsum_eqIdx_ind ulo 0 (Nat.two_pow_pos _)]
  refine congrArg (eqIdx ulo 0 + ·) (lsum_congr _ _ _ fun t ht => ?_)
  obtain ⟨h1, h2⟩ := hch t ht
  rw [← lsum_mul_left, lsum_add, lsum_eqIdx_ind ulo _ h1, lsum_eqIdx_ind ulo _ h2]

/-! ## The verifier's claims on the dense layout -/

/-- **The input claim** (`SidecarInput::add_eval`, `quad_gkr::build_final_linear_claim`): the
regions' input terms against `V_D`, plus the part `add_eval` returns for the blocks past the
committed copies (`(1 - Σ_groups) K~(ulo)`), are `V_in~(ulo ++ uhi)` of the GKR's whole input
layer, whose blocks `c ≥ n` hold the constant block `K` (`Sidecar::input`: slot `0` one, the chain
slots their end values, `padBlock`) and whose copies hold zeros past `inSize`. Who discharges:
`hV`, `hpad`, `hzero` the prover's `Sidecar::input` (the honest prover; a prover that commits other
values is held to them through the GKR, which reads the same layer); the sizes `InputLayout::new`
and `Sidecar::build`. -/
theorem input_claim (ulo uhi : List F) (V Vin K : Nat → F) (inSize n L : Nat)
    (hin : inSize ≤ 2 ^ ulo.length) (hn : n ≤ 2 ^ uhi.length) (hfit : inSize * n < 2 ^ L)
    (hV : ∀ r ∈ regions inSize ulo.length n uhi.length L, ∀ c u, c < 2 ^ r.m → u < 2 ^ r.e →
      V (r.base + u + 2 ^ r.e * c) = Vin (r.lo + u + 2 ^ ulo.length * (r.c0 + c)))
    (hpad : ∀ c, n ≤ c → c < 2 ^ uhi.length → ∀ s, s < 2 ^ ulo.length → Vin (s + 2 ^ ulo.length * c) = K s)
    (hzero : ∀ c, c < n → ∀ s, inSize ≤ s → s < 2 ^ ulo.length → Vin (s + 2 ^ ulo.length * c) = 0) :
    lsum (List.range (2 ^ L)) (fun j => lsum (regions inSize ulo.length n uhi.length L)
        (fun r => regionVal (eqIdx ulo) (eqPairs uhi) L r j) * V j) +
      (1 - lsum (digs n uhi.length) fun m => eqIdx (uhi.drop m) (n / 2 ^ (m + 1) * 2 ^ (m + 1) / 2 ^ m)) *
        lsum (List.range (2 ^ ulo.length)) (fun s => eqIdx ulo s * K s) =
      lsum (List.range (2 ^ (ulo.length + uhi.length))) fun v => eqIdx (ulo ++ uhi) v * Vin v := by
  have hin' : inSize < 2 ^ (ulo.length + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos ulo.length; omega
  have hn' : n < 2 ^ (uhi.length + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos uhi.length; omega
  rw [dense_sum (eqIdx ulo) (eqPairs uhi) V Vin inSize ulo.length n uhi.length L hin' hn' hfit (by simp) hV,
    groups_sum uhi n uhi.length (Nat.le_refl _) hn', stack_eval_split ulo uhi Vin K inSize n hn hin hpad hzero]
  rfl

/-- `Σ_{s < N} slotW pins s · X s` is `Σ_pins w · X slot` when every slot is below `N`. -/
theorem slotW_sum (pins : List (Nat × F)) (X : Nat → F) (N : Nat) (hp : ∀ p ∈ pins, p.1 < N) :
    lsum (List.range N) (fun s => slotW pins s * X s) = lsum pins fun p => p.2 * X p.1 := by
  unfold slotW
  simp only [lsum_mul_right]
  rw [lsum_comm]
  refine lsum_congr _ _ _ fun p hp' => ?_
  rw [lsum_congr _ (fun s => if s = p.1 then p.2 * X s else 0) _ fun s _ => by split <;> grind,
    lsum_range_ite, ite_eq_left_of_eq_true _ _ (eq_true (hp p hp'))]

/-- **The slot-`0` pin** (`add_pins`): its terms on the regions against `V_D` are
`sc Σ_{c<n} eq(ρ, c) V(c, 0)`, which the verifier sets to `sc Σ_groups` (`groups_sum`:
`sc Σ_{c<n} eq(ρ, c)`), so the claim states `Σ_{c<n} eq(ρ, c) (V(c, 0) - 1) = 0`. -/
theorem pin_one (sc : F) (ρ : List F) (V Vin : Nat → F) (inSize lb n lc L : Nat)
    (hin : inSize < 2 ^ (lb + 1)) (hn : n < 2 ^ (lc + 1)) (hfit : inSize * n < 2 ^ L) (hρ : lc ≤ ρ.length)
    (h0 : 0 < inSize)
    (hV : ∀ r ∈ regions inSize lb n lc L, ∀ c u, c < 2 ^ r.m → u < 2 ^ r.e →
      V (r.base + u + 2 ^ r.e * c) = Vin (r.lo + u + 2 ^ lb * (r.c0 + c))) :
    lsum (List.range (2 ^ L)) (fun j => lsum (regions inSize lb n lc L)
        (fun r => regionVal (slotW [(0, sc)]) (eqPairs ρ) L r j) * V j) =
      sc * lsum (List.range n) fun c => eqIdx ρ c * Vin (2 ^ lb * c) := by
  rw [dense_sum _ _ V Vin inSize lb n lc L hin hn hfit (by simp; omega) hV, lsum_mul_left]
  refine lsum_congr _ _ _ fun c _ => ?_
  rw [slotW_sum _ _ _ (by simpa using h0)]
  simp only [lsum_cons, lsum_nil, Nat.zero_add]
  unfold eqIdx
  grind

/-! ## Chained copies

`sidecar.rs`, `ChainPin`: copy `c` takes a running value from copy `c - 1`. For each chained
pair of input slots `(ins_j, outs_j)`, public start `init_j` and public end `fin_j`, over the `n`
committed copies, the verifier adds the region terms of `sc` on slot `ins_j` and `-sc σ` on slot
`outs_j` under the product table `geoPairs σ k` on the copy bits (entry `c` is `σ^c`,
`prodAt_geoPairs`), and sets their claim to `sc (init_j - σ^n fin_j)`. `chain_claim`: when copy
`0`'s ins are `init`, each copy's ins are the previous copy's outs and copy `N - 1`'s outs are
`fin`, that is the value of the two sums; `chain_claim_dense` is it on the regions with `N = n`.
A separate single-copy pin (`bitPairs k (n - 1)` on the copy bits, `last_pin`) sets copy `n - 1`'s
outs to `fin`.

The converse, that an accepted claim at a transcript-drawn `σ` gives the relations for every
copy, reads `chain_telescope` as a polynomial identity of degree `N` in `σ`:
`Dsig.Sidecar.ChainSound`. -/

/-- The pairs of `σ^c` on `k` copy bits: bit `t` contributes `1` or `σ^(2^t)`. -/
def geoPairs (σ : F) : Nat → List (F × F)
  | 0 => []
  | k + 1 => (1, σ) :: geoPairs (σ * σ) k

@[simp] theorem geoPairs_length (σ : F) : ∀ k : Nat, (geoPairs σ k).length = k
  | 0 => rfl
  | k + 1 => by simp [geoPairs, geoPairs_length _ k]

theorem pow_sq_eq (σ : F) : ∀ m : Nat, (σ * σ) ^ m = σ ^ (2 * m)
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | m + 1 => by
    rw [Semiring.pow_succ, pow_sq_eq σ m, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Semiring.pow_succ, Semiring.pow_succ]
    grind

/-- **Entry `c` of the geometric table is `σ^c`.** -/
theorem prodAt_geoPairs (σ : F) : ∀ (k c : Nat), c < 2 ^ k → prodAt (geoPairs σ k) c = σ ^ c
  | 0, c, h => by
    have : c = 0 := by simpa using h
    subst this; simp only [geoPairs, prodAt, ↓reduceIte, Semiring.pow_zero]
  | k + 1, c, h => by
    simp only [geoPairs, prodAt]
    rw [prodAt_geoPairs (σ * σ) k (c / 2) (by rw [Nat.pow_succ] at h; omega), pow_sq_eq]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · rw [show σ ^ c = σ ^ (2 * (c / 2)) by congr 1; omega]
      simp only [hc, show ¬ (0 = 1) by decide, ↓reduceIte]; grind
    · rw [show σ ^ c = σ ^ (2 * (c / 2) + 1) by congr 1; omega, Semiring.pow_succ]
      simp only [hc, ↓reduceIte]; grind

/-- **Telescoping**, with `N = M + 1`. -/
theorem chain_telescope_succ (σ : F) (a b : Nat → F) : ∀ M : Nat,
    lsum (List.range (M + 1)) (fun c => σ ^ c * a c) - σ * lsum (List.range (M + 1)) (fun c => σ ^ c * b c) =
      (a 0 - σ ^ (M + 1) * b M) + lsum (List.range M) (fun c => σ ^ (c + 1) * (a (c + 1) - b c))
  | 0 => by
    simp only [List.range_one, lsum_cons, lsum_nil, List.range_zero, Semiring.pow_zero, Nat.zero_add,
      Semiring.pow_one]
    grind
  | M + 1 => by
    have ih := chain_telescope_succ σ a b M
    rw [lsum_range_succ (fun c => σ ^ c * a c) (M + 1), lsum_range_succ (fun c => σ ^ c * b c) (M + 1),
      lsum_range_succ (fun c => σ ^ (c + 1) * (a (c + 1) - b c)) M]
    rw [show σ ^ (M + 1 + 1) = σ ^ (M + 1) * σ from Semiring.pow_succ _ _]
    grind

/-- **The geometric chain sum telescopes**: for any `a b : Nat → F` and `N ≥ 1`,
`Σ_{c<N} σ^c a c - σ Σ_{c<N} σ^c b c` is `a 0 - σ^N b (N - 1)` plus
`Σ_{c < N - 1} σ^(c+1) (a (c + 1) - b c)`. -/
theorem chain_telescope (σ : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N) :
    lsum (List.range N) (fun c => σ ^ c * a c) - σ * lsum (List.range N) (fun c => σ ^ c * b c) =
      (a 0 - σ ^ N * b (N - 1)) + lsum (List.range (N - 1)) (fun c => σ ^ (c + 1) * (a (c + 1) - b c)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact chain_telescope_succ σ a b M

/-- **The chain claim.** If block `0`'s chained value `a 0` is `i`, each block's `a (c + 1)` is the
previous block's `b c`, and the last block's `b (N - 1)` is `f`, the verifier's two terms sum to
`i - σ^N f`. The prover discharges the hypotheses: `Sidecar::prove_chained` checks them on the
committed copies, `N = n` (`chain_claim_dense`). -/
theorem chain_claim (σ i f : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N) (h0 : a 0 = i)
    (hlink : ∀ c, c + 1 < N → a (c + 1) = b c) (hfin : b (N - 1) = f) :
    lsum (List.range N) (fun c => σ ^ c * a c) - σ * lsum (List.range N) (fun c => σ ^ c * b c) =
      i - σ ^ N * f := by
  rw [chain_telescope σ a b N hN,
    lsum_congr _ (fun _ => (0 : F)) _ fun c hc => by
      rw [hlink c (by have := List.mem_range.1 hc; omega)]; grind,
    lsum_zero, h0, hfin]
  grind

/-- **The chain pin on the dense layout** (`add_pins`, the chain): its terms on the regions,
`sc` on slot `i` and `-sc σ` on slot `o` under `geoPairs σ lc` on the copy bits, against `V_D` are
`sc (Σ_{c<n} σ^c a c - σ Σ_{c<n} σ^c b c)` with `a c`, `b c` copy `c`'s two slots: `chain_claim`
with `N = n`, and no term for the blocks past `n`. -/
theorem chain_terms (sc σ : F) (V Vin : Nat → F) (inSize lb n lc L i o : Nat)
    (hin : inSize < 2 ^ (lb + 1)) (hn : n ≤ 2 ^ lc) (hfit : inSize * n < 2 ^ L)
    (hi : i < inSize) (ho : o < inSize)
    (hV : ∀ r ∈ regions inSize lb n lc L, ∀ c u, c < 2 ^ r.m → u < 2 ^ r.e →
      V (r.base + u + 2 ^ r.e * c) = Vin (r.lo + u + 2 ^ lb * (r.c0 + c))) :
    lsum (List.range (2 ^ L)) (fun j => lsum (regions inSize lb n lc L)
        (fun r => regionVal (slotW [(i, sc), (o, -(sc * σ))]) (geoPairs σ lc) L r j) * V j) =
      sc * (lsum (List.range n) (fun c => σ ^ c * Vin (i + 2 ^ lb * c)) -
        σ * lsum (List.range n) (fun c => σ ^ c * Vin (o + 2 ^ lb * c))) := by
  have hn' : n < 2 ^ (lc + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos lc; omega
  rw [dense_sum _ _ V Vin inSize lb n lc L hin hn' hfit (by simp) hV,
    lsum_congr _ (fun c => sc * (σ ^ c * Vin (i + 2 ^ lb * c)) - sc * σ * (σ ^ c * Vin (o + 2 ^ lb * c))) _
      fun c hc => by
        rw [slotW_sum _ _ _ (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption),
          prodAt_geoPairs σ lc c (by have := List.mem_range.1 hc; omega)]
        simp only [lsum_cons, lsum_nil]
        grind,
    lsum_sub, ← lsum_mul_left, ← lsum_mul_left]
  grind

/-- **The dense chain claim**: if copy `0`'s slot `i` is `init`, each copy's slot `i` is the
previous copy's slot `o` and copy `n - 1`'s slot `o` is `fin` (`Sidecar::prove_chained` checks
them), the chain pin's terms on the regions against `V_D` are `sc (init - σ^n fin)`, the value
`add_pins` claims. -/
theorem chain_claim_dense (sc σ init fin : F) (V Vin : Nat → F) (inSize lb n lc L i o : Nat)
    (hin : inSize < 2 ^ (lb + 1)) (hn : n ≤ 2 ^ lc) (hn1 : 1 ≤ n) (hfit : inSize * n < 2 ^ L)
    (hi : i < inSize) (ho : o < inSize)
    (hV : ∀ r ∈ regions inSize lb n lc L, ∀ c u, c < 2 ^ r.m → u < 2 ^ r.e →
      V (r.base + u + 2 ^ r.e * c) = Vin (r.lo + u + 2 ^ lb * (r.c0 + c)))
    (h0 : Vin (i + 2 ^ lb * 0) = init) (hlink : ∀ c, c + 1 < n → Vin (i + 2 ^ lb * (c + 1)) = Vin (o + 2 ^ lb * c))
    (hfin : Vin (o + 2 ^ lb * (n - 1)) = fin) :
    lsum (List.range (2 ^ L)) (fun j => lsum (regions inSize lb n lc L)
        (fun r => regionVal (slotW [(i, sc), (o, -(sc * σ))]) (geoPairs σ lc) L r j) * V j) =
      sc * (init - σ ^ n * fin) := by
  rw [chain_terms sc σ V Vin inSize lb n lc L i o hin hn hfit hi ho hV,
    chain_claim σ init fin (fun c => Vin (i + 2 ^ lb * c)) (fun c => Vin (o + 2 ^ lb * c)) n hn1 h0 hlink hfin]

/-- **The last copy's pin** (`add_pins`, the chain's single-copy pin): `sc` on slot `o` under
`bitPairs lc (n - 1)` on the copy bits weighs copy `n - 1`'s slot `o` alone. -/
theorem last_pin (sc : F) (V Vin : Nat → F) (inSize lb n lc L o : Nat)
    (hin : inSize < 2 ^ (lb + 1)) (hn : n ≤ 2 ^ lc) (hn1 : 1 ≤ n) (hfit : inSize * n < 2 ^ L)
    (ho : o < inSize)
    (hV : ∀ r ∈ regions inSize lb n lc L, ∀ c u, c < 2 ^ r.m → u < 2 ^ r.e →
      V (r.base + u + 2 ^ r.e * c) = Vin (r.lo + u + 2 ^ lb * (r.c0 + c))) :
    lsum (List.range (2 ^ L)) (fun j => lsum (regions inSize lb n lc L)
        (fun r => regionVal (slotW [(o, sc)]) (bitPairs lc (n - 1)) L r j) * V j) =
      sc * Vin (o + 2 ^ lb * (n - 1)) := by
  have hn' : n < 2 ^ (lc + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos lc; omega
  rw [dense_sum _ _ V Vin inSize lb n lc L hin hn' hfit (by simp) hV]
  rw [lsum_congr _ (fun c => if c = n - 1 then sc * Vin (o + 2 ^ lb * c) else 0) _ fun c _ => by
      rw [slotW_sum _ _ _ (by simpa using ho), prodAt_bitPairs lc (n - 1) c (by omega)]
      simp only [lsum_cons, lsum_nil]
      split <;> grind,
    lsum_range_ite, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

end Dsig.Sidecar.Succinct

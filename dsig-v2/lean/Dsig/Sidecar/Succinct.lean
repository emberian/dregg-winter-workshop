/-!
# `Dsig.Sidecar.Succinct` — the sidecar verifier's work, independent of the batch size

The sidecar prover (`dsig-v2/crates/dsig-circle-p256`) proves `n` copies of one circuit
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

Copy `c`'s input slot `s` is virtual index `s + 2^B c` of the GKR's input layer. The committed
vector holds the slots in aligned regions, one per binary digit of the input size: the chunk of
slots `lo .. lo + 2^e` of every copy at `R + x + 2^e c`. `chunk_weight_placed`: the product term the
verifier adds for that chunk weighs the committed slot holding virtual index `lo + x + 2^B c`
exactly by `eq(u, lo + x + 2^B c)`; `chunk_weight_outside`: it weighs every slot outside the
region by `0`.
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

/-! ## The committed input's regions -/

/-- **A chunk's weight at a placed slot.** The chunk of slots `lo .. lo + 2^e` of every copy sits
at `R + x + 2^e c` in a committed vector of `2^L` slots; the verifier's term for the claim
`V~(u_lo ++ u_hi)` on that chunk is `eq(u_lo above e, lo / 2^e)` times the product table of
`eq(u_lo below e)`, `eq(u_hi)` and the region's index. At the slot holding copy `c`'s slot
`lo + x` it is `eq(u, lo + x + 2^B c)`. -/
theorem chunk_weight_placed (ulo uhi : List F) (B e k L lo R x c : Nat) (hB : ulo.length = B)
    (hk : uhi.length = k) (he : e ≤ B) (hlo : lo % 2 ^ e = 0) (hlx : lo + 2 ^ e ≤ 2 ^ B)
    (hR : R % 2 ^ (e + k) = 0) (hRL : R < 2 ^ L) (hL : e + k ≤ L) (hx : x < 2 ^ e) (hc : c < 2 ^ k) :
    eqIdx (ulo.drop e) (lo / 2 ^ e) *
        prodAt (eqPairs (ulo.take e) ++ (eqPairs uhi ++ bitPairs (L - (e + k)) (R / 2 ^ (e + k))))
          (R + x + 2 ^ e * c) =
      eqIdx (ulo ++ uhi) (lo + x + 2 ^ B * c) := by
  have ht : (ulo.take e).length = e := by simp; omega
  obtain ⟨Q, rfl⟩ : ∃ Q, R = 2 ^ (e + k) * Q := ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hR)).symm⟩
  have hQ : 2 ^ (e + k) * Q / 2 ^ (e + k) = Q := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  have hQL : Q < 2 ^ (L - (e + k)) := by
    rw [← hQ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hL]; exact hRL
  have hidx : 2 ^ (e + k) * Q + x + 2 ^ e * c =
      x + 2 ^ (eqPairs (ulo.take e)).length * (c + 2 ^ (eqPairs uhi).length * Q) := by
    simp only [eqPairs_length, ht, hk]
    rw [Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc]; grind
  have hlx' : lo + x < 2 ^ B := by omega
  have hr : eqIdx ulo (lo + x) = eqIdx (ulo.take e) x * eqIdx (ulo.drop e) (lo / 2 ^ e) := by
    have := eqIdx_append' (ulo.take e) (ulo.drop e) e x (lo / 2 ^ e) ht hx
    rw [List.take_append_drop] at this
    rw [← this, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlo), Nat.add_comm]
  rw [hQ, hidx, prodAt_append _ _ _ _ (by simpa [ht] using hx),
    prodAt_append _ _ _ _ (by simpa [hk] using hc), prodAt_bitPairs _ _ _ hQL, ite_eq_left_of_eq_true _ _ (eq_true rfl),
    eqIdx_append' ulo uhi B (lo + x) c hB hlx', hr]
  simp only [eqIdx]
  grind

/-- **A chunk's weight off its region is `0`.** -/
theorem chunk_weight_outside (ulo uhi : List F) (e k L R j : Nat) (hk : uhi.length = k)
    (he : e ≤ ulo.length) (hRL : R < 2 ^ L) (hL : e + k ≤ L) (hj : j / 2 ^ (e + k) ≠ R / 2 ^ (e + k)) :
    prodAt (eqPairs (ulo.take e) ++ (eqPairs uhi ++ bitPairs (L - (e + k)) (R / 2 ^ (e + k)))) j = 0 := by
  have ht : (ulo.take e).length = e := by simp; omega
  have hRb : R / 2 ^ (e + k) < 2 ^ (L - (e + k)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hL]; exact hRL
  have h1 : j = j % 2 ^ e + 2 ^ (eqPairs (ulo.take e)).length * ((j / 2 ^ e) % 2 ^ (eqPairs uhi).length +
      2 ^ (eqPairs uhi).length * (j / 2 ^ (e + k))) := by
    simp only [eqPairs_length, ht, hk]
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]
  rw [h1, prodAt_append _ _ _ _ (by simpa [ht] using Nat.mod_lt j (Nat.two_pow_pos e)),
    prodAt_append _ _ _ _ (by simpa [hk] using Nat.mod_lt (j / 2 ^ e) (Nat.two_pow_pos k)),
    prodAt_bitPairs _ _ _ hRb, ite_eq_right_of_eq_false _ _ (eq_false hj)]
  grind

/-! ## Chained copies

`sidecar.rs`, `ChainPin`: copy `c` takes a running value from copy `c - 1`. For each chained
pair of input slots `(ins_j, outs_j)`, public start `init_j` and public end `fin_j`, over the
`N = 2^k` blocks of the batch, the verifier adds two weight terms under the product table
`geoPairs σ k` on the copy bits (entry `c` is `σ^c`, `prodAt_geoPairs`; at a placed slot the term
weighs copy `c` by `σ^c`, `chain_weight_placed`): slot `ins_j` with scale `1` and slot `outs_j`
with scale `-σ`, and sets their claim to `init_j - σ^N fin_j`. `chain_claim`: when copy `0`'s
ins are `init`, each copy's ins are the previous copy's outs and the last block's outs are `fin`,
that is the value of the terms, so the honest prover's claim holds; it fills the padding blocks'
ins and outs with `fin`. A separate single-copy pin (`bitPairs k (n - 1)` on the copy bits) sets
copy `n - 1`'s outs to `fin`.

The converse, that an accepted claim at a transcript-drawn `σ` gives the relations for every
block, reads `chain_telescope` as a polynomial identity of degree `N` in `σ` and is the
Schwartz–Zippel step of the proof system's soundness, which this module does not state. -/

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

/-- **A chain term at a placed slot.** The term on slot `x` of a region of `2^e` slots per copy at
`R` in `2^L` slots, with `geoPairs σ k` on the copy bits and the region's index above, weighs the
slot holding copy `c`'s value by `s σ^c`. -/
theorem chain_weight_placed (σ s : F) (e k L R x c : Nat) (hR : R % 2 ^ (e + k) = 0)
    (hRL : R < 2 ^ L) (hL : e + k ≤ L) (hx : x < 2 ^ e) (hc : c < 2 ^ k) :
    termVal e [(x, s)] (geoPairs σ k ++ bitPairs (L - (e + k)) (R / 2 ^ (e + k))) (R + x + 2 ^ e * c) =
      s * σ ^ c := by
  obtain ⟨Q, rfl⟩ : ∃ Q, R = 2 ^ (e + k) * Q := ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hR)).symm⟩
  have hQ : 2 ^ (e + k) * Q / 2 ^ (e + k) = Q := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
  have hQL : Q < 2 ^ (L - (e + k)) := by
    rw [← hQ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hL]; exact hRL
  have hj : 2 ^ (e + k) * Q + x + 2 ^ e * c = x + 2 ^ e * (c + 2 ^ (geoPairs σ k).length * Q) := by
    simp only [geoPairs_length]
    rw [Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc]; grind
  unfold termVal
  rw [hQ, hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e),
    Nat.div_eq_of_lt hx, Nat.zero_add, prodAt_append _ _ _ _ (by simpa using hc), prodAt_bitPairs _ _ _ hQL,
    prodAt_geoPairs σ k c hc]
  simp only [lsum_cons, lsum_nil, ↓reduceIte]
  grind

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
real copies and writes `f` into both slots of every padding block. -/
theorem chain_claim (σ i f : F) (a b : Nat → F) (N : Nat) (hN : 1 ≤ N) (h0 : a 0 = i)
    (hlink : ∀ c, c + 1 < N → a (c + 1) = b c) (hfin : b (N - 1) = f) :
    lsum (List.range N) (fun c => σ ^ c * a c) - σ * lsum (List.range N) (fun c => σ ^ c * b c) =
      i - σ ^ N * f := by
  rw [chain_telescope σ a b N hN,
    lsum_congr _ (fun _ => (0 : F)) _ fun c hc => by
      rw [hlink c (by have := List.mem_range.1 hc; omega)]; grind,
    lsum_zero, h0, hfin]
  grind

end Dsig.Sidecar.Succinct

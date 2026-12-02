import Hfhss.ConcreteSecurity.HybridFast

/-!
# Primal hybrid: guessing then primal uSVP (`ConcreteSecurity/PrimalHybrid.lean`)

The attack guesses `g` secret coordinates from a list of `N` candidates of total probability `mass`,
and for each candidate runs BKZ-`β` on the primal embedding of the remaining instance (dimension
`n - g`, the same modulus, error and sample budget). It succeeds when the guess is right and the
reduced instance satisfies the ADPS16 condition. Its cost (`Lattice.primalHybridCost`) is
`s β + log2 N - log2 mass` (`log2 N / 2` under Grover, as `Lattice.hybridCost` charges it): one
reduction per candidate, over the success probability `mass`, the accounting of every cost here.
This is the "guess and drop" hybrid of `validation/concrete_lattice_estimator.py` with the guessed
coordinates drawn from the exact share-sum distribution instead of a fixed-weight secret; a
meet-in-the-middle search over the guessed part is not covered.

Two facts bound it below:

* `GuessList.guess_bits`: every vector has weight at most `wmax^g`, so `mass · W^g ≤ N · wmax^g` and
  `log2 N - log2 mass ≥ g · (log2 W - log2 wmax)` (half that under Grover, using `mass ≤ 1`);
* `primalExcluded_mono`: the primal test is monotone in the dimension, so one check at the smallest
  dimension of a block of guess counts covers the block.

`PrimalHybridOK` is what a certificate of blocks `(g₀, X)` and a guessing rate `gb` with `GuessRateOK C
w gb` (`gb ≤ guessBitsLo w`, `2 gb ≤ guessBitsLo w` under Grover) must satisfy: on the block `g₀ ≤ g <
g₁`, BKZ needs `β ≥ X` at dimension `n - (g₁ - 1)`, and `s X + g₀ gb / 2^40 ≥ T`; the last block needs
only `g₀ gb / 2^40 ≥ T`. A shipped row builds it with `phBlocks_cons`, one kernel evaluation per block;
`primalHybridOK_of_checks` builds it from the single `Bool` `phBlocksCheck` instead.
`primal_hybrid_cost_ge` is the bound for every `g`, every sample count, every `β ≥ 50` and every
candidate list.
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

/- The `log2` certificates are evaluated by the kernel (`decide +kernel`), never by the elaborator; keeping
them irreducible here stops definitional checks on symbolic parameters from unfolding them. -/
attribute [local irreducible] log2Lo log2Hi

/-- The instance left after guessing `g` coordinates. -/
def LweParams.drop (P : LweParams) (g : Nat) : LweParams := { P with n := P.n - g }

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- The guessing part of the primal-hybrid cost: `log2 N` for a search of the `N` candidates
    (`log2 N / 2` under Grover, as `Lattice.hybridCost` charges it), plus `-log2 mass` for the
    success probability, as in every cost here (cost over success probability). -/
noncomputable def Lattice.phGuessTerm (C : CostModel) (R : RealLog K) (N : Nat) (mass : K) : K :=
  (if C.grover then R.log2 (N : K) / 2 else R.log2 (N : K)) - R.log2 mass

/-- Cost in bits of the primal hybrid: one BKZ-`β` reduction per candidate. -/
noncomputable def Lattice.primalHybridCost (C : CostModel) (R : RealLog K) (β N : Nat) (mass : K) : K :=
  Lattice.sieveBits C β + Lattice.phGuessTerm C R N mass

end Field

/-- Largest entry of a weight vector. -/
def wmax : List Nat → Nat
  | [] => 0
  | x :: w => max x (wmax w)

theorem le_wmax : ∀ (w : List Nat) (i : Nat), w.getD i 0 ≤ wmax w
  | [], _ => by simp [wmax]
  | x :: w, 0 => by simp [wmax]; omega
  | x :: w, i + 1 => by
    have := le_wmax w i
    simp only [List.getD_cons_succ, wmax]; omega

theorem wt_le_wmax (w : List Nat) : ∀ v : List Nat, Guess.wt w v ≤ wmax w ^ v.length
  | [] => by simp [Guess.wt]
  | i :: v => by
    simp only [Guess.wt, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (wmax w ^ v.length)]
    exact Nat.mul_le_mul (le_wmax w i) (wt_le_wmax w v)

theorem lsum_wt_le (w : List Nat) (g : Nat) : ∀ S : List (List Nat), (∀ v ∈ S, v.length = g) →
    Guess.lsum (Guess.wt w) S ≤ S.length * wmax w ^ g
  | [], _ => by simp [Guess.lsum]
  | v :: S, h => by
    have h1 := wt_le_wmax w v
    rw [h v (List.mem_cons_self ..)] at h1
    have h2 := lsum_wt_le w g S (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [Guess.lsum, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## Monotonicity of the primal test in the dimension -/

/-! The enclosures read only `q` and the variances. Each equation is proved by comparing those fields:
unfolding the enclosures themselves would evaluate the `log2` certificates symbolically. -/

theorem ivLogQ_with_n (P : LweParams) (n' : Nat) : ivLogQ { P with n := n' } = ivLogQ P := by
  show Iv.log2 _ = Iv.log2 _; rfl

theorem ivLogVarE_with_n (P : LweParams) (n' : Nat) : ivLogVarE { P with n := n' } = ivLogVarE P := by
  show (Iv.log2 _).sub (Iv.log2 _) = (Iv.log2 _).sub (Iv.log2 _); rfl

theorem ivLogVarS_with_n (P : LweParams) (n' : Nat) : ivLogVarS { P with n := n' } = ivLogVarS P := by
  show (Iv.log2 _).sub (Iv.log2 _) = (Iv.log2 _).sub (Iv.log2 _); rfl

theorem primalY_with_n (P : LweParams) (n' : Nat) (β : Nat) : primalY { P with n := n' } β = primalY P β := by
  unfold primalY; rw [ivLogQ_with_n, ivLogVarE_with_n]


/-- `2 log2 q ≥ log2 σ_e² - log2 σ_s²` on the enclosures: the embedding volume grows with each extra
    secret coordinate (the Kannan term does not depend on the dimension). -/
def PrimalSlope (P : LweParams) : Prop := ((ivLogVarE P).sub (ivLogVarS P)).hi ≤ 2 * (ivLogQ P).lo

instance (P : LweParams) : Decidable (PrimalSlope P) := by unfold PrimalSlope; infer_instance

theorem primalSlope_with_n {P : LweParams} (n' : Nat) (h : PrimalSlope P) : PrimalSlope { P with n := n' } := by
  unfold PrimalSlope at *; rw [ivLogQ_with_n, ivLogVarE_with_n, ivLogVarS_with_n]; exact h

theorem lin_mono (a b : Int) (n' k : Nat) (h : b ≤ 2 * a) :
    2 * ((n' : Int) + 1) * a - (n' : Int) * b
      ≤ 2 * (((n' + k : Nat) : Int) + 1) * a - ((n' + k : Nat) : Int) * b := by
  have hd : (0 : Int) ≤ (k : Int) * (2 * a - b) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.natCast_add]
  grind

theorem primalA2_lo_eq (P : LweParams) (kannan : Bool) :
    (primalA2 P kannan).lo
      = 2 * ((P.n : Int) + 1) * (ivLogQ P).lo - (P.n : Int) * ((ivLogVarE P).sub (ivLogVarS P)).hi
        - (if kannan then (ivLogVarE P).hi else 0) := by
  unfold primalA2
  cases kannan <;> simp only [Iv.sub, Iv.smul, Bool.false_eq_true, ite_false, ite_true, Int.natCast_mul,
    Int.natCast_add] <;> grind

theorem primalA2_lo_mono {P : LweParams} (kannan : Bool) (hs : PrimalSlope P) {n' : Nat}
    (hn : n' ≤ P.n) : (primalA2 { P with n := n' } kannan).lo ≤ (primalA2 P kannan).lo := by
  unfold PrimalSlope at hs
  obtain ⟨k, hk⟩ : ∃ k, P.n = n' + k := ⟨P.n - n', by omega⟩
  rw [primalA2_lo_eq, primalA2_lo_eq, ivLogQ_with_n, ivLogVarE_with_n, ivLogVarS_with_n]
  dsimp only
  have hl := lin_mono (ivLogQ P).lo ((ivLogVarE P).sub (ivLogVarS P)).hi n' k hs
  rw [← hk] at hl
  show _ - _ ≤ _ - _
  generalize (ivLogQ P).lo = a at *
  generalize ((ivLogVarE P).sub (ivLogVarS P)).hi = b at *
  generalize (if kannan then (ivLogVarE P).hi else 0) = c
  generalize (P.n : Int) = N at *
  omega

theorem primalExcluded_mono {P : LweParams} (kannan : Bool) (hs : PrimalSlope P) {n' : Nat}
    (hn : n' ≤ P.n) {β : Nat} (hβ : 1 ≤ β) (h : primalExcluded { P with n := n' } kannan β = true) :
    primalExcluded P kannan β = true := by
  have hA := primalA2_lo_mono kannan hs hn
  simp only [primalExcluded, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, primalY_with_n] at h ⊢
  obtain ⟨⟨hw, ha⟩, hc⟩ := h
  refine ⟨⟨hw, by omega⟩, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl hc
  · right
    have h1 : 4 * ((β : Int) - 1) * (primalA2 { P with n := n' } kannan).lo * (ivW β).lo
        ≤ 4 * ((β : Int) - 1) * (primalA2 P kannan).lo * (ivW β).lo := by
      apply Int.mul_le_mul_of_nonneg_right _ (by omega)
      apply Int.mul_le_mul_of_nonneg_left hA (by omega)
    omega

/-! ## The certificate check -/

/-- `2^40 · (log2 W - log2 wmax)`, rounded down. -/
def guessBitsLo (w : List Nat) : Int := (log2Lo w.sum : Int) - log2Hi (wmax w)

/-! The block conditions take the guessing rate as an integer `gb` (any value with
`gb ≤ guessBitsLo w` will do) rather than computing `guessBitsLo w` inside. With `w` a variable, the
kernel compares definitions containing `guessBitsLo w` by unfolding it, and so runs the `log2`
squaring loop on a symbolic argument; that is what made these checks time out. `guessBitsLo w` is only
ever evaluated on a closed `w`, once per row. -/

/-- The cost part of a block: `s X + g₀ gb / 2^40 ≥ T`, scaled by `2000 · 2^40 · Tden`. -/
def PhCost (C : CostModel) (Tnum Tden : Nat) (gb : Int) (g₀ X : Nat) : Prop :=
  (2000 * Tnum * scale : Int) ≤ (C.sieveNum * X * scale : Int) * Tden + 2000 * g₀ * gb * Tden

instance (C : CostModel) (Tnum Tden : Nat) (gb : Int) (g₀ X : Nat) : Decidable (PhCost C Tnum Tden gb g₀ X) := by
  unfold PhCost; infer_instance

/-- A block `g₀ ≤ g < g₁` that needs `β ≥ X` at dimension `n - (g₁ - 1)`. -/
def PhBlock (P : LweParams) (C : CostModel) (Tnum Tden : Nat) (gb : Int) (g₀ X g₁ : Nat) : Prop :=
  g₀ < g₁ ∧ g₁ ≤ P.n + 1 ∧ 50 ≤ X ∧ allFrom (primalExcluded (P.drop (g₁ - 1)) C.kannan) 50 (X - 50) = true ∧
    PhCost C Tnum Tden gb g₀ X

/-- Blocks `(g₀, X)` in increasing order; the last block, `g ≥ g_last`, is covered by guessing alone. -/
def PhBlocks (P : LweParams) (C : CostModel) (Tnum Tden : Nat) (gb : Int) : List (Nat × Nat) → Prop
  | [] => False
  | (g₀, X) :: rest =>
    match rest with
    | [] => PhCost C Tnum Tden gb g₀ 0
    | (g₁, _) :: _ => PhBlock P C Tnum Tden gb g₀ X g₁ ∧ PhBlocks P C Tnum Tden gb rest

/-- The guessing rate `gb` (per guessed coordinate, at scale `2^40`) a model allows: `guessBitsLo w`,
    halved under Grover. -/
def GuessRateOK (C : CostModel) (w : List Nat) (gb : Int) : Prop :=
  (if C.grover then 2 * gb else gb) ≤ guessBitsLo w

instance (C : CostModel) (w : List Nat) (gb : Int) : Decidable (GuessRateOK C w gb) := by
  unfold GuessRateOK; infer_instance

/-- What a primal-hybrid certificate `(gb, blocks)` must satisfy. -/
def PrimalHybridOK (P : LweParams) (C : CostModel) (Tnum Tden : Nat) (w : List Nat) (gb : Int)
    (blocks : List (Nat × Nat)) : Prop :=
  0 < Tden ∧ 0 < w.sum ∧ 0 < wmax w ∧ GuessRateOK C w gb ∧ 0 ≤ gb ∧ PrimalSlope P ∧
    blocks.head?.map Prod.fst = some 0 ∧ PhBlocks P C Tnum Tden gb blocks

/-! `phBlocksCheck` is `PhBlocks` as one `Bool`: structural recursion over the certificate with one
integer comparison per block and one `allFrom` scan of the primal test. A shipped row builds
`PhBlocks` with `phBlocks_cons` instead, so that each block's scan is its own kernel evaluation;
the rows' `check_fails_above` controls evaluate `phBlocksCheck` itself. -/

/-- `PhBlocks` as a `Bool`, by the same recursion. -/
def phBlocksCheck (P : LweParams) (C : CostModel) (Tnum Tden : Nat) (gb : Int) : List (Nat × Nat) → Bool
  | [] => false
  | (g₀, X) :: rest =>
    match rest with
    | [] => decide (PhCost C Tnum Tden gb g₀ 0)
    | (g₁, _) :: _ =>
      decide (g₀ < g₁) && decide (g₁ ≤ P.n + 1) && decide (50 ≤ X) &&
        allFrom (primalExcluded (P.drop (g₁ - 1)) C.kannan) 50 (X - 50) &&
        decide (PhCost C Tnum Tden gb g₀ X) && phBlocksCheck P C Tnum Tden gb rest

theorem phBlocksCheck_sound {P : LweParams} {C : CostModel} {Tnum Tden : Nat} {gb : Int}
    (l : List (Nat × Nat)) : phBlocksCheck P C Tnum Tden gb l = true → PhBlocks P C Tnum Tden gb l := by
  induction l with
  | nil => exact Bool.false_ne_true
  | cons b rest ih =>
    obtain ⟨g₀, X⟩ := b
    cases rest with
    | nil => exact of_decide_eq_true
    | cons b' rest' =>
      obtain ⟨g₁, X'⟩ := b'
      intro h
      have h' : (decide (g₀ < g₁) && decide (g₁ ≤ P.n + 1) && decide (50 ≤ X) &&
          allFrom (primalExcluded (P.drop (g₁ - 1)) C.kannan) 50 (X - 50) &&
          decide (PhCost C Tnum Tden gb g₀ X) && phBlocksCheck P C Tnum Tden gb ((g₁, X') :: rest')) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h'
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
      exact ⟨⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, h4, of_decide_eq_true h5⟩,
        ih h6⟩

/-- `PhBlocks` built one block at a time, so that a row proves each block's `allFrom` scan as its own
    kernel evaluation. -/
theorem phBlocks_cons {P : LweParams} {C : CostModel} {Tnum Tden : Nat} {gb : Int} {g₀ X g₁ X' : Nat}
    {rest : List (Nat × Nat)} (h1 : g₀ < g₁) (h2 : g₁ ≤ P.n + 1) (h3 : 50 ≤ X)
    (h4 : allFrom (primalExcluded (P.drop (g₁ - 1)) C.kannan) 50 (X - 50) = true)
    (h5 : PhCost C Tnum Tden gb g₀ X) (hr : PhBlocks P C Tnum Tden gb ((g₁, X') :: rest)) :
    PhBlocks P C Tnum Tden gb ((g₀, X) :: (g₁, X') :: rest) :=
  ⟨⟨h1, h2, h3, h4, h5⟩, hr⟩

theorem phBlocks_last {P : LweParams} {C : CostModel} {Tnum Tden : Nat} {gb : Int} {g₀ X : Nat}
    (h : PhCost C Tnum Tden gb g₀ 0) : PhBlocks P C Tnum Tden gb [(g₀, X)] := h

theorem phBlocks_cons_fast {P : LweParams} {C : CostModel} {Tnum Tden : Nat} {gb : Int} {g₀ X g₁ X' : Nat}
    {rest : List (Nat × Nat)} (h1 : g₀ < g₁) (h2 : g₁ ≤ P.n + 1) (h3 : 50 ≤ X)
    (h4 : primalScanFast (P.drop (g₁ - 1)) C.kannan 50 (X - 50) = true)
    (h5 : PhCost C Tnum Tden gb g₀ X) (hr : PhBlocks P C Tnum Tden gb ((g₁, X') :: rest)) :
    PhBlocks P C Tnum Tden gb ((g₀, X) :: (g₁, X') :: rest) :=
  ⟨⟨h1, h2, h3, (primalScanFast_eq (P.drop (g₁ - 1)) C.kannan 50 (X - 50)).symm ▸ h4, h5⟩, hr⟩

/-- Pair table `(Iv.log2 s, ivW s)` for `s, …, s + k - 1`, sharing forced `ivLogPi`, `ivLogE`. -/
def lwTableA (lpi le : Iv) : Nat → Nat → List (Iv × Iv)
  | _, 0 => []
  | s, k + 1 =>
    forceIv (Iv.log2 s) fun lb =>
      forceIv ((lpi.add lb).add ((((lb.sub (Iv.const 1)).sub lpi).sub le).smul s)) fun wβ =>
        (lb, wβ) :: lwTableA lpi le (s + 1) k

def allLwPrefix (a : Atoms) (a2 : Iv) : Nat → Nat → List (Iv × Iv) → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | s, k + 1, (lb, wβ) :: rest =>
    forceNat s fun β =>
      forceIv ((wβ.smul 2).add (((((a.lq).smul 2).sub a.lE).sub lb).smul (β - 1))) fun yβ =>
        (decide (0 < wβ.lo) && decide (0 < a2.lo) &&
          (decide (yβ.hi ≤ 0) ||
            decide ((β : Int) * yβ.hi * yβ.hi < 4 * ((β : Int) - 1) * a2.lo * wβ.lo))) &&
          allLwPrefix a a2 (β + 1) k rest

theorem allLwPrefix_sound (P : LweParams) (kannan : Bool) :
    ∀ (m k s : Nat), allLwPrefix (atomsOf P) (primalA2 P kannan) s k (lwTableA ivLogPi ivLogE s m) = true →
      allFrom (primalExcluded P kannan) s k = true
  | _, 0, _, _ => rfl
  | 0, _ + 1, _, h => Bool.noConfusion h
  | m + 1, k + 1, s, h => by
    rw [lwTableA, forceIv_eq, forceIv_eq, allLwPrefix, forceNat_eq, forceIv_eq, Bool.and_eq_true] at h
    rw [allFrom, Bool.and_eq_true]
    exact ⟨h.1, allLwPrefix_sound P kannan m k (s + 1) h.2⟩

def phBlocksTabCheck (n : Nat) (C : CostModel) (Tnum Tden : Nat) (gb : Int) (a : Atoms)
    (tab : List (Iv × Iv)) : List (Nat × Nat) → Bool
  | [] => false
  | (g₀, _) :: [] => decide (PhCost C Tnum Tden gb g₀ 0)
  | (g₀, X) :: (g₁, X') :: rest =>
    decide (g₀ < g₁) && decide (g₁ ≤ n + 1) && decide (50 ≤ X) &&
      forceIv (primalA2A a (n - (g₁ - 1)) C.kannan) (fun a2 =>
        allLwPrefix a a2 50 (X - 50) tab) &&
      decide (PhCost C Tnum Tden gb g₀ X) &&
      phBlocksTabCheck n C Tnum Tden gb a tab ((g₁, X') :: rest)

def forceLwList {α : Type} : List (Iv × Iv) → (List (Iv × Iv) → α) → α
  | [], k => k []
  | (x, y) :: l, k => forceIv x fun x' => forceIv y fun y' => forceLwList l fun l' => k ((x', y') :: l')

theorem forceLwList_eq {α : Type} : ∀ (l : List (Iv × Iv)) (k : List (Iv × Iv) → α), forceLwList l k = k l
  | [], _ => rfl
  | (x, y) :: l, k => by simp [forceLwList, forceIv_eq, forceLwList_eq l]

/-- Single-table primal-hybrid certificate check: evaluates `(Iv.log2 β, ivW β)` once for `β ∈ [50, Xmax)`. -/
def phBlocksCheckFast (P : LweParams) (C : CostModel) (Tnum Tden : Nat) (gb : Int) (Xmax : Nat)
    (blocks : List (Nat × Nat)) : Bool :=
  forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi => forceIv ivLogE fun le =>
    forceLwList (lwTableA lpi le 50 (Xmax - 50)) fun tab =>
      phBlocksTabCheck P.n C Tnum Tden gb a tab blocks

theorem phBlocksTabCheck_sound {P : LweParams} {C : CostModel} {Tnum Tden Xmax : Nat} {gb : Int} :
    ∀ (l : List (Nat × Nat)),
      phBlocksTabCheck P.n C Tnum Tden gb (atomsOf P) (lwTableA ivLogPi ivLogE 50 (Xmax - 50)) l = true →
      PhBlocks P C Tnum Tden gb l
  | [], h => Bool.noConfusion h
  | (_, _) :: [], h => phBlocks_last (_root_.of_decide_eq_true h)
  | (g₀, X) :: (g₁, X') :: rest, h => by
    have h' : (decide (g₀ < g₁) && decide (g₁ ≤ P.n + 1) && decide (50 ≤ X) &&
        forceIv (primalA2A (atomsOf P) (P.n - (g₁ - 1)) C.kannan) (fun a2 =>
          allLwPrefix (atomsOf P) a2 50 (X - 50) (lwTableA ivLogPi ivLogE 50 (Xmax - 50))) &&
        decide (PhCost C Tnum Tden gb g₀ X) &&
        phBlocksTabCheck P.n C Tnum Tden gb (atomsOf P) (lwTableA ivLogPi ivLogE 50 (Xmax - 50))
          ((g₁, X') :: rest)) = true := h
    rw [forceIv_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at h'
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
    have hdropA : atomsOf (P.drop (g₁ - 1)) = atomsOf P := by cases P; rfl
    have hdrop2 : primalA2A (atomsOf P) (P.n - (g₁ - 1)) C.kannan = primalA2 (P.drop (g₁ - 1)) C.kannan := by
      cases P; rfl
    rw [hdrop2, ← hdropA] at h4
    exact ⟨⟨_root_.of_decide_eq_true h1, _root_.of_decide_eq_true h2, _root_.of_decide_eq_true h3,
      allLwPrefix_sound (P.drop (g₁ - 1)) C.kannan (Xmax - 50) (X - 50) 50 h4, _root_.of_decide_eq_true h5⟩,
      phBlocksTabCheck_sound ((g₁, X') :: rest) h6⟩

theorem primalHybridOK_of_fast {P : LweParams} {C : CostModel} {Tnum Tden Xmax : Nat} {w : List Nat} {gb : Int}
    {blocks : List (Nat × Nat)} (hT : 0 < Tden) (hW : 0 < w.sum) (hm : 0 < wmax w)
    (hgb : GuessRateOK C w gb) (hgb0 : 0 ≤ gb) (hs : PrimalSlope P) (hhead : blocks.head?.map Prod.fst = some 0)
    (hbl : phBlocksCheckFast P C Tnum Tden gb Xmax blocks = true) : PrimalHybridOK P C Tnum Tden w gb blocks := by
  simp only [phBlocksCheckFast, forceAtoms_eq, forceIv_eq, forceLwList_eq] at hbl
  exact ⟨hT, hW, hm, hgb, hgb0, hs, hhead, phBlocksTabCheck_sound blocks hbl⟩

/-- A certificate from evaluated checks. Each hypothesis is about closed data in a shipped row and is
    closed by `decide` (`decide +kernel` for the two that run the `log2` certificates and the scan). -/
theorem primalHybridOK_of_checks {P : LweParams} {C : CostModel} {Tnum Tden : Nat} {w : List Nat} {gb : Int}
    {blocks : List (Nat × Nat)} (hT : 0 < Tden) (hW : 0 < w.sum) (hm : 0 < wmax w)
    (hgb : GuessRateOK C w gb) (hgb0 : 0 ≤ gb) (hs : PrimalSlope P) (hhead : blocks.head?.map Prod.fst = some 0)
    (hbl : phBlocksCheck P C Tnum Tden gb blocks = true) : PrimalHybridOK P C Tnum Tden w gb blocks :=
  ⟨hT, hW, hm, hgb, hgb0, hs, hhead, phBlocksCheck_sound _ hbl⟩

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- `log2 N - log2 mass ≥ g (log2 W - log2 wmax)` for every candidate list. -/
theorem GuessList.guess_bits (R : RealLog K) {w : List Nat} {g N : Nat} {mass : K} (hG : GuessList w g N mass)
    (hW : 0 < w.sum) (hm : 0 < wmax w) :
    (g : K) * (R.log2 ((w.sum : Nat) : K) - R.log2 ((wmax w : Nat) : K)) ≤ R.log2 (N : K) - R.log2 mass := by
  obtain ⟨S, hnd, hS, hlen, hpos, hμ⟩ := hG
  have h1 := lsum_wt_le w g S (fun v hv => (hS v hv).1)
  rw [hlen] at h1
  have h1K := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ h1
  rw [Semiring.natCast_mul, Semiring.natCast_pow] at h1K
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      rw [h0] at h1K
      have hp : (0 : K) < ((w.sum : Nat) : K) ^ g := pow_pos' (natCast_pos' hW) g
      have := OrderedRing.mul_pos hpos hp
      have h00 : ((0 : Nat) : K) = 0 := by grind
      rw [h00, Semiring.zero_mul] at h1K
      grind
    · exact h0
  have hle : mass * ((w.sum : Nat) : K) ^ g ≤ (N : K) * ((wmax w : Nat) : K) ^ g :=
    Std.le_trans hμ h1K
  have hpWg : (0 : K) < ((w.sum : Nat) : K) ^ g := pow_pos' (natCast_pos' hW) g
  have hpmg : (0 : K) < ((wmax w : Nat) : K) ^ g := pow_pos' (natCast_pos' hm) g
  have hl := R.log2_mono _ _ (OrderedRing.mul_pos hpos hpWg) hle
  rw [R.log2_mul _ _ hpos hpWg, R.log2_mul _ _ (natCast_pos' hNpos) hpmg,
    R.log2_pow (natCast_pos' hW), R.log2_pow (natCast_pos' hm)] at hl
  grind

theorem phBlocksOK_sound (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {Tnum Tden : Nat}
    {w : List Nat} {gb : Int} (hT : 0 < Tden) (hW : 0 < w.sum) (hm : 0 < wmax w) (hgb : GuessRateOK C w gb)
    (hH : 0 ≤ gb)
    (hs : PrimalSlope P) {g m β N : Nat} {mass : K} (hβ : 50 ≤ β)
    (hsucc : Lattice.primalSucceeds R (P.drop g) C m β) (hG : GuessList w g N mass) :
    ∀ (b : Nat × Nat) (rest : List (Nat × Nat)), PhBlocks P C Tnum Tden gb (b :: rest) → b.1 ≤ g →
      (Tnum : K) / (Tden : K) ≤ Lattice.primalHybridCost C R β N mass := by
  have hTK : (0 : K) < (Tden : K) := natCast_pos' hT
  have hs0 := scale_pos (K := K)
  have hgs0 := hG.guess_bits R hW hm
  have hml : 0 ≤ -R.log2 mass := by
    have := R.log2_mono _ _ hG.mass_pos (hG.mass_le_one hW)
    rw [R.log2_one] at this; grind
  have eH : (Iv.log2 w.sum).sub (Iv.log2 (wmax w)) |>.Encl
      (R.log2 ((w.sum : Nat) : K) - R.log2 ((wmax w : Nat) : K)) :=
    (Iv.Encl.log2 R hW).sub (Iv.Encl.log2 R hm)
  have hHK0 : ((guessBitsLo w : Int) : K) ≤ (scale : K) * (R.log2 ((w.sum : Nat) : K) - R.log2 ((wmax w : Nat) : K)) :=
    eH.1
  have hgbK := intCast_le' (K := K) hgb
  unfold GuessRateOK at hgbK
  -- the model's guessing rate: `H0` per coordinate, `H0 / 2` under Grover
  have hrate : ∃ H : K, ((gb : Int) : K) ≤ (scale : K) * H ∧ (g : K) * H ≤ Lattice.phGuessTerm C R N mass := by
    unfold Lattice.phGuessTerm
    generalize ((guessBitsLo w : Int) : K) = gl at *
    generalize R.log2 ((w.sum : Nat) : K) - R.log2 ((wmax w : Nat) : K) = H0 at *
    generalize R.log2 (N : K) = lN at *
    generalize R.log2 mass = lm at *
    generalize (scale : K) = S at *
    cases hgr : C.grover
    · simp only [hgr, Bool.false_eq_true, ite_false] at hgbK ⊢
      exact ⟨H0, Std.le_trans hgbK hHK0, hgs0⟩
    · simp only [hgr, ite_true, Ring.intCast_mul] at hgbK ⊢
      rw [show ((2 : Int) : K) = 2 by grind] at hgbK
      generalize ((gb : Int) : K) = gK at *
      refine ⟨H0 / 2, ?_, ?_⟩ <;> grind
  obtain ⟨H, hHK, hgs⟩ := hrate
  have hH0 : (0 : K) ≤ H := by
    have := intCast_le' (K := K) hH
    have h00 : ((0 : Int) : K) = 0 := by grind
    rw [h00] at this
    apply le_of_mul_le_mul_left' hs0; grind
  -- a lower bound from "s β' + g₀ H ≥ T" for β' ≤ β and g₀ ≤ g
  have key : ∀ (g₀ X : Nat), g₀ ≤ g → X ≤ β →
      PhCost C Tnum Tden gb g₀ X →
      (Tnum : K) / (Tden : K) ≤ Lattice.primalHybridCost C R β N mass := by
    intro g₀ X hg hX hc
    unfold PhCost at hc
    unfold Lattice.primalHybridCost Lattice.sieveBits
    have hcK := intCast_le' (K := K) hc
    simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_natCast] at hcK
    rw [show ((2000 : Int) : K) = 2000 by grind] at hcK
    have hXK : (X : K) ≤ (β : K) := OrderedRing.natCast_le_natCast_of_le _ _ hX
    have hgK : (g₀ : K) ≤ (g : K) := OrderedRing.natCast_le_natCast_of_le _ _ hg
    have hsn : (0 : K) ≤ (C.sieveNum : K) := OrderedRing.natCast_nonneg
    have hg0 : (0 : K) ≤ (g₀ : K) := OrderedRing.natCast_nonneg
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left hXK hsn
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right hgK hH0
    have a3 := OrderedRing.mul_le_mul_of_nonneg_left hHK hg0
    apply div_le_of_le_mul hTK
    apply le_of_mul_le_mul_left' (show (0 : K) < 2000 * (scale : K) from OrderedRing.mul_pos (by grind) hs0)
    have b1 := OrderedRing.mul_le_mul_of_nonneg_right a3 (Preorder.le_of_lt hTK)
    have b2 := OrderedRing.mul_le_mul_of_nonneg_right a1 (Preorder.le_of_lt (OrderedRing.mul_pos hs0 hTK))
    have b3 := OrderedRing.mul_le_mul_of_nonneg_right a2 (Preorder.le_of_lt (OrderedRing.mul_pos hs0 hTK))
    have b4 := OrderedRing.mul_le_mul_of_nonneg_right hgs (Preorder.le_of_lt (OrderedRing.mul_pos hs0 hTK))
    generalize Lattice.phGuessTerm C R N mass = L at *
    generalize ((gb : Int) : K) = gh at *
    generalize (scale : K) = S at *
    generalize (Tden : K) = td at *
    generalize (Tnum : K) = tn at *
    generalize (C.sieveNum : K) = sn at *
    have e : 2000 * S * ((sn * (β : K) / 2000 + L) * td) = sn * (β : K) * (S * td) + 2000 * (L * (S * td)) := by
      grind
    rw [e]
    have f1 : (g₀ : K) * (S * H) * td = (g₀ : K) * H * (S * td) := by grind
    have f2 : 2000 * tn * S = 2000 * S * tn := by grind
    rw [← f2]
    have f3 : sn * (X : K) * S * td = sn * (X : K) * (S * td) := by grind
    have f4 : 2000 * (g₀ : K) * gh * td = 2000 * ((g₀ : K) * gh * td) := by grind
    rw [f3, f4] at hcK
    rw [f1] at b1
    generalize (g₀ : K) * H * (S * td) = u at *
    generalize (g : K) * H * (S * td) = v at *
    generalize sn * (X : K) * (S * td) = x at *
    generalize sn * (β : K) * (S * td) = y at *
    generalize (g₀ : K) * gh * td = z at *
    generalize L * (S * td) = l at *
    grind
  intro b rest
  induction rest generalizing b with
  | nil =>
    intro h hb
    obtain ⟨gl, X⟩ := b
    exact key gl 0 hb (Nat.zero_le _) h
  | cons b' rest ih =>
    intro h hb
    obtain ⟨g₀, X⟩ := b
    obtain ⟨g₁, X'⟩ := b'
    obtain ⟨⟨hg01, hg1n, hX50, hall, hc⟩, hrest⟩ := h
    rcases Nat.lt_or_ge g g₁ with hlt | hge
    · rcases Nat.lt_or_ge β X with hβX | hβX
      · exfalso
        have hex := allFrom_spec hall β hβ (by omega)
        have hn' : (P.drop (g₁ - 1)).n ≤ (P.drop g).n := by simp [LweParams.drop]; omega
        have hs' : PrimalSlope (P.drop g) := primalSlope_with_n _ hs
        have heq : P.drop (g₁ - 1) = { P.drop g with n := (P.drop (g₁ - 1)).n } := by
          cases P; rfl
        have hex' : primalExcluded { P.drop g with n := (P.drop (g₁ - 1)).n } C.kannan β = true :=
          cast (congrArg (fun Q => primalExcluded Q C.kannan β = true) heq) hex
        have hmono := primalExcluded_mono (P := P.drop g) C.kannan hs' hn' (β := β) (by omega) hex'
        have hWF : (P.drop g).WF := hP
        exact primalExcluded_sound R C hWF (by omega) hmono m hsucc
      · exact key g₀ X hb hβX hc
    · exact ih (g₁, X') hrest hge

/-- **Primal hybrid cost bound.** If `PrimalHybridOK` holds, then for every number `g` of guessed
    coordinates, every sample count `m`, every block size `β ≥ 50` for which BKZ-`β` solves the reduced
    instance, and every candidate list, the primal hybrid costs at least `Tnum / Tden` bits. -/
theorem primal_hybrid_cost_ge (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {Tnum Tden : Nat}
    {w : List Nat} {gb : Int} {blocks : List (Nat × Nat)} (h : PrimalHybridOK P C Tnum Tden w gb blocks)
    (g m β N : Nat) (mass : K) (hβ : 50 ≤ β) (hsucc : Lattice.primalSucceeds R (P.drop g) C m β)
    (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.primalHybridCost C R β N mass := by
  obtain ⟨hT, hW, hm, hgb, hH, hs, hhead, hbl⟩ := h
  match blocks, hhead, hbl with
  | b :: rest, hhead, hbl =>
    have h0 : b.1 = 0 := by simpa using hhead
    exact phBlocksOK_sound R C hP hT hW hm hgb hH hs hβ hsucc hG b rest hbl (by omega)

end Field

/-- The primal-hybrid bound for a row: for every `RealLog` structure, every guess count, sample
    count, block size `β ≥ 50` at which BKZ solves the reduced instance, and every candidate list,
    the primal hybrid costs at least `T` bits. -/
def PrimalHybridBound (P : LweParams) (C : CostModel) (w : List Nat) (T : Nat × Nat) : Prop :=
  ∀ {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] (R : RealLog K)
    (g m β N : Nat) (mass : K), 50 ≤ β → Lattice.primalSucceeds R (P.drop g) C m β → GuessList w g N mass →
      (T.1 : K) / (T.2 : K) ≤ Lattice.primalHybridCost C R β N mass

theorem primalHybridBound_of_ok {P : LweParams} {C : CostModel} {w : List Nat} {T : Nat × Nat} {gb : Int}
    {blocks : List (Nat × Nat)} (hP : P.WF) (h : PrimalHybridOK P C T.1 T.2 w gb blocks) :
    PrimalHybridBound P C w T :=
  fun R g m β N mass hβ hs hG => primal_hybrid_cost_ge R C hP h g m β N mass hβ hs hG

end Hfhss.ConcreteSecurity

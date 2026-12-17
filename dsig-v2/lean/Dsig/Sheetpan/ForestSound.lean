import Dsig.Sheetpan.Forest
import Dsig.Sheetpan.RegionSem
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Sheetpan.ForestSound`: what the forest rows state

On every table satisfying `Forest.head` at parameter words `ps` with
`k = ps[0] ≥ 1` (`N = 2 ^ k`):

* `head_claim`: the cell `claimOut k base` holds the claim after the `k`
  index rounds, `sentAll (sum_(i<N) gamma ^ i * sigma_i) [(c0_j, c2_j, r_j)]_(j<k)`;
* `head_weights`: the cell `weightOut k base i` holds
  `e_i = prod_(j<k) (if bit j of i then r_j else 1 + r_j)`;
* `head_check`: `E = M * sum_(i<N) e_i * gamma ^ i * W_i`.

On every table satisfying `Forest.fibers`, `fibers_sound`: on each lane
`q < draws`, the slot `p6 + N - 1` holds `sum_(i<N) e_i * F_(i,q)`.

The subjects are the templates `dsig-sheetpan` loads, for all parameter
words: nothing assumes the named cells are distinct.
-/

namespace Dsig.Sheetpan.ForestSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Forest

set_option autoImplicit false

/-! ## Sums, products, and the round -/

section algebra
variable {F : Type} [CommRing F]

/-- One index round: `PanZk.Zkvm.ForestRound.sent`, restated with the same
    body: the value at `t` of the round polynomial `c0 + c1 t + c2 t ^ 2`
    with `c1 = claim + c2`, the one coefficient that makes
    `p(0) + p(1) = claim` in characteristic two. -/
def sent (claim c0 c2 t : F) : F := c0 + t * ((claim + c2) + t * c2)

/-- The claim after the rounds `(c0_j, c2_j, r_j)`, in order. -/
def sentAll (claim : F) (rs : List (F × F × F)) : F :=
  rs.foldl (fun c x => sent c x.1 x.2.1 x.2.2) claim

/-- `sum_(t<n) f t`. -/
def sumTo (f : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `prod_(t<n) f t`. -/
def prodTo (f : Nat → F) : Nat → F
  | 0 => 1
  | n + 1 => prodTo f n * f n

theorem sumTo_congr {f g : Nat → F} : ∀ {n : Nat}, (∀ t, t < n → f t = g t) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]; rw [sumTo_congr (fun t ht => h t (by omega)), h n (by omega)]

theorem prodTo_congr {f g : Nat → F} : ∀ {n : Nat}, (∀ t, t < n → f t = g t) → prodTo f n = prodTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodTo]; rw [prodTo_congr (fun t ht => h t (by omega)), h n (by omega)]

theorem sumTo_succ_left (f : Nat → F) : ∀ n : Nat, sumTo f (n + 1) = f 0 + sumTo (fun t => f (t + 1)) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by rw [sumTo, sumTo_succ_left f n, sumTo]; grind

theorem prodTo_succ_left (f : Nat → F) : ∀ n : Nat, prodTo f (n + 1) = f 0 * prodTo (fun t => f (t + 1)) n
  | 0 => by simp only [prodTo]; grind
  | n + 1 => by rw [prodTo, prodTo_succ_left f n, prodTo]; grind

theorem sumTo_mul_left (c : F) (f : Nat → F) : ∀ n : Nat, c * sumTo f n = sumTo (fun t => c * f t) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [← sumTo_mul_left c f n]; grind

/-- Horner's rule from the top: `Y 0 = gamma * s_(N-1) + s_(N-2)` and
    `Y (m+1) = gamma * Y m + s_(N-3-m)` give `Y (N-2) = sum_i gamma ^ i * s_i`. -/
theorem horner_top (gam : F) (s Y : Nat → F) (N : Nat) (hN : 2 ≤ N)
    (h0 : Y 0 = gam * s (N - 1) + s (N - 2))
    (hs : ∀ m, m + 2 < N → Y (m + 1) = gam * Y m + s (N - 3 - m)) :
    Y (N - 2) = sumTo (fun i => gam ^ i * s i) N := by
  have key : ∀ m, m + 2 ≤ N → Y m = sumTo (fun t => gam ^ t * s (N - 2 - m + t)) (m + 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [sumTo, Semiring.pow_zero, Semiring.pow_succ]
      rw [h0, show N - 2 - 0 + 0 = N - 2 by omega, show N - 2 - 0 + 1 = N - 1 by omega]
      grind
    | succ m ih =>
      intro hm
      rw [hs m (by omega), ih (by omega), sumTo_succ_left _ (m + 2), sumTo_mul_left]
      have ec : sumTo (fun t => gam * (gam ^ t * s (N - 2 - m + t))) (m + 2) =
          sumTo (fun t => gam ^ (t + 1) * s (N - 2 - (m + 1) + (t + 1))) (m + 2) :=
        sumTo_congr fun t _ => by
          rw [show N - 2 - (m + 1) + (t + 1) = N - 2 - m + t by omega, Semiring.pow_succ]; grind
      rw [ec, show N - 2 - (m + 1) + 0 = N - 3 - m by omega, Semiring.pow_zero]
      grind
  rw [key (N - 2) (by omega), show N - 2 + 2 = N by omega]
  exact sumTo_congr fun t _ => by rw [show N - 2 - (N - 2) + t = t by omega]

/-- A chain of rounds. -/
theorem rounds_chain (C c0 c2 r : Nat → F) (n : Nat)
    (hs : ∀ j, j < n → C (j + 1) = sent (C j) (c0 j) (c2 j) (r j)) :
    C n = sentAll (C 0) ((List.range n).map fun j => (c0 j, c2 j, r j)) := by
  have key : ∀ j, j ≤ n → C j = sentAll (C 0) ((List.range j).map fun j => (c0 j, c2 j, r j)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [hs j (by omega), ih (by omega), List.range_succ, List.map_append]
      simp only [sentAll, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil]
  exact key n (Nat.le_refl n)

/-- The weights level by level: level `l` binds `r_(n-l)` to bit 0, so at
    level `n` bit `j` of the index is bound by `r_j`. -/
theorem levels_eq (r : Nat → F) (n : Nat) (L : Nat → Nat → F)
    (h1a : L 1 0 = 1 + r (n - 1)) (h1b : L 1 1 = r (n - 1))
    (hA : ∀ l a, l + 2 ≤ n → a < 2 ^ (l + 1) → L (l + 2) (2 * a) = L (l + 1) a * r (n - 2 - l) + L (l + 1) a)
    (hB : ∀ l a, l + 2 ≤ n → a < 2 ^ (l + 1) → L (l + 2) (2 * a + 1) = L (l + 1) a * r (n - 2 - l)) :
    ∀ l, 1 ≤ l → l ≤ n → ∀ a, a < 2 ^ l →
      L l a = prodTo (fun j => if a.testBit j then r (n - l + j) else 1 + r (n - l + j)) l := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ l ih =>
    intro _ hl a ha
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      simp only [prodTo]
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · rw [h1a]; simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false]
        rw [show n - (0 + 1) + 0 = n - 1 by omega]; grind
      · rw [h1b]; simp only [Nat.testBit_zero, show 1 % 2 = 1 from rfl, decide_true, ite_true]
        rw [show n - (0 + 1) + 0 = n - 1 by omega]; grind
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      have hb : a / 2 < 2 ^ (m + 1) := by
        rw [Nat.pow_succ] at ha ⊢; omega
      have ihb := ih (by omega) (by omega) (a / 2) hb
      rw [prodTo_succ_left]
      have tail : prodTo (fun t => if a.testBit (t + 1) then r (n - (m + 1 + 1) + (t + 1))
            else 1 + r (n - (m + 1 + 1) + (t + 1))) (m + 1) = L (m + 1) (a / 2) := by
        rw [ihb]
        exact prodTo_congr fun t _ => by
          rw [← Nat.testBit_div_two, show n - (m + 1 + 1) + (t + 1) = n - (m + 1) + t by omega]
      rw [tail, Nat.testBit_zero, show n - (m + 1 + 1) + 0 = n - 2 - m by omega]
      rcases Nat.mod_two_eq_zero_or_one a with he | ho
      · have e : a = 2 * (a / 2) := by omega
        have := hA m (a / 2) (by omega) hb
        rw [← e] at this
        rw [this, he]; simp only [show (0 = 1) = False from by decide, decide_false,
          Bool.false_eq_true, ite_false]
        grind
      · have e : a = 2 * (a / 2) + 1 := by omega
        have := hB m (a / 2) (by omega) hb
        rw [← e] at this
        rw [this, ho]; simp only [decide_true, ite_true]
        grind

theorem pow_chain (gam : F) (G : Nat → F) (N : Nat) (h1 : G 1 = gam)
    (hs : ∀ i, 1 ≤ i → i + 1 < N → G (i + 1) = gam * G i) :
    ∀ i, 1 ≤ i → i < N → G i = gam ^ i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [h1, Semiring.pow_succ, Semiring.pow_zero]; grind
    · rw [hs i hpos hi, ih hpos (by omega), Semiring.pow_succ]; grind

theorem acc_chain (A u W : Nat → F) (N : Nat) (h0 : A 0 = u 0 * W 0)
    (hs : ∀ i, i + 1 < N → A (i + 1) = u (i + 1) * W (i + 1) + A i) :
    ∀ i, i < N → A i = sumTo (fun t => u t * W t) (i + 1) := by
  intro i
  induction i with
  | zero => intro _; simp only [sumTo]; rw [h0]; grind
  | succ i ih =>
    intro hi
    have e : sumTo (fun t => u t * W t) (i + 1 + 1) = sumTo (fun t => u t * W t) (i + 1) +
      u (i + 1) * W (i + 1) := rfl
    rw [hs i hi, ih (by omega), e]; grind

end algebra

/-! ## Rows -/

section rows
variable {F : Type} [CommRing F] {d : Decode F}

theorem mem_one {α β : Type} {inst : List Nat → List Nat → α → β} {ps env : List Nat} (x : α) :
    inst ps env x ∈ (Many.one x).eval inst ps env := by simp [Many.eval]

theorem mem_appL {α β : Type} {inst : List Nat → List Nat → α → β} {ps env : List Nat}
    {a b : Many α} {y : β} (h : y ∈ a.eval inst ps env) : y ∈ (Many.app a b).eval inst ps env := by
  simp [Many.eval, h]

theorem mem_appR {α β : Type} {inst : List Nat → List Nat → α → β} {ps env : List Nat}
    {a b : Many α} {y : β} (h : y ∈ b.eval inst ps env) : y ∈ (Many.app a b).eval inst ps env := by
  simp [Many.eval, h]

theorem mem_range {α β : Type} {inst : List Nat → List Nat → α → β} {ps env : List Nat}
    {n : Ex} {body : Many α} {y : β} {j : Nat} (hj : j < n.eval ps env)
    (h : y ∈ body.eval inst ps (j :: env)) : y ∈ (Many.range n body).eval inst ps env := by
  simp only [Many.eval, List.mem_flatMap, List.mem_range]; exact ⟨j, hj, h⟩

/-- `Σ` of the terms of a list, at lane `l`. -/
def tsum (d : Decode F) (sv : Nat) (w : Seg) (l : Nat) (ps env : List Nat) (ts : List TTerm) : F :=
  ts.foldr (fun t acc => Term.eval d sv w l (t.inst ps env) + acc) 0

theorem foldr_init (e : TTerm → F) (z : F) : ∀ ts : List TTerm,
    ts.foldr (fun t acc => e t + acc) z = ts.foldr (fun t acc => e t + acc) 0 + z
  | [] => by simp only [List.foldr_nil]; grind
  | t :: ts => by simp only [List.foldr_cons]; rw [foldr_init e z ts]; grind

theorem lin_eval (hd : d.Lawful) (sv : Nat) (w : Seg) (l : Nat) (ps env : List Nat)
    (ts : List TTerm) (k : Limbs) :
    Lin.eval d sv w l ((lin ts k).inst ps env) = tsum d sv w l ps env ts + Limbs.eval d k := by
  simp only [lin, TLin.inst, ite_true]
  rw [Lin.eval_canon d hd]
  simp only [Lin.eval, List.foldr_map, tsum]
  exact foldr_init _ _ ts

/-- A satisfied `gate` defines its destination on each active lane. -/
theorem gate_eq (hd : d.Lawful) {sv : Nat} {w : Seg} {ps env : List Nat} {count : Ex}
    {a b : TLin} {c : List TTerm} {dst : TTerm} {k : Limbs}
    (h : ((gate count a b c dst k).inst ps env).Holds d sv w) {l : Nat} (hl : l < count.eval ps env) :
    Term.eval d sv w l (dst.inst ps env) =
      Lin.eval d sv w l (a.inst ps env) * Lin.eval d sv w l (b.inst ps env) +
        tsum d sv w l ps env c + Limbs.eval d k := by
  have row := h l (Nat.zero_le _) (by simpa [gate, TRow.inst] using hl)
  simp only [gate, TRow.inst] at row
  rw [lin_eval hd, tsum, List.foldr_append, List.foldr_cons, List.foldr_nil,
    foldr_init] at row
  have := hd.char2 (Term.eval d sv w l (dst.inst ps env))
  simp only [tsum]
  grind

theorem limbs_zero (hd : d.Lawful) : Limbs.eval d ({} : Limbs) = 0 := hd.zero

end rows

/-! ## `head` -/

section head
variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (ps : List Nat)

/-- Cell `i` of segment 0: slot `i % 512` of lane `i / 512`. -/
def X (i : Nat) : F := cell d 9 w (i / 512) (i % 512)

/-- Parameter word `i`. -/
def g (i : Nat) : Nat := ps.getD i 0

/-- `gamma`. -/
def gam : F := X d w (g ps 1)
/-- `sigma_i`. -/
def sig (i : Nat) : F := X d w (g ps (5 + 3 * g ps 0 + 2 * i))
/-- `W_i`. -/
def wv (i : Nat) : F := X d w (g ps (6 + 3 * g ps 0 + 2 * i))
/-- `r_j`. -/
def rv (j : Nat) : F := X d w (g ps (7 + 3 * j))
/-- Round `j`: `(c0_j, c2_j, r_j)`. -/
def round (j : Nat) : F × F × F := (X d w (g ps (5 + 3 * j)), X d w (g ps (6 + 3 * j)), rv d w ps j)

/-- `e_i = eq(r, i)`, bit `j` of `i` bound by `r_j`. -/
def weight (i : Nat) : F :=
  prodTo (fun j => if i.testBit j then rv d w ps j else 1 + rv d w ps j) (g ps 0)

variable {d w ps}

theorem at_eval (hd : d.Lawful) (l : Nat) (env : List Nat) (e : Ex) :
    Term.eval d 9 w l ((atT e).inst ps env) = X d w (e.eval ps env) := by
  simp [atT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, X]
  grind

theorem lin1 (hd : d.Lawful) (env : List Nat) (e : Ex) :
    Lin.eval d 9 w 0 ((lin [atT e]).inst ps env) = X d w (e.eval ps env) := by
  rw [lin_eval hd]; simp only [tsum, List.foldr_cons, List.foldr_nil, at_eval hd, limbs_zero hd]
  grind

/-- A satisfied `hgate` defines its destination. -/
theorem hgate_eq (hd : d.Lawful) {env : List Nat} {a b : Ex} {c : List Ex} {dst : Ex}
    (h : ((hgate a b c dst).inst ps env).Holds d 9 w) :
    X d w (dst.eval ps env) = X d w (a.eval ps env) * X d w (b.eval ps env) +
      c.foldr (fun e acc => X d w (e.eval ps env) + acc) 0 := by
  have r := gate_eq hd h (l := 0) (by simp [Ex.eval])
  rw [at_eval hd, lin1 hd, lin1 hd, limbs_zero hd] at r
  rw [r]
  simp only [tsum, List.foldr_map, at_eval hd]
  grind

/-- Evaluate the expressions of `head` to natural numbers. -/
local macro "fev" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Ex.eval, Forest.P, Forest.v, Forest.k, nT, Forest.base, c0, c2, rr, sigma, wt,
    sCell, claimCell, hCell, eBase, eCell, gBase, gCell, uBase, uCell, accBase, levX, levR, eval_add,
    eval_sub, eval_mul, eval_ofNat, List.getD_cons_zero, List.getD_cons_succ, List.foldr_cons,
    List.foldr_nil, Nat.one_mul] $(loc)?)

set_option linter.unusedSimpArgs false

/-- What every row of `head` defines, with the positions as natural numbers. -/
theorem head_rows (hd : d.Lawful) (hk : 1 ≤ g ps 0)
    (hall : ∀ r ∈ headRegion.rows.eval TRow.inst ps [], r.Holds d 9 w) :
    let n := 2 ^ g ps 0
    let kk := g ps 0
    let b := g ps 4
    let EB := b + n - 1 + 2 * kk
    let GB := EB + 2 * n - 2
    let UB := GB + n - 2
    let AB := UB + n - 1
    let Gc := fun i => if 1 < i then GB + i - 2 else g ps 1
    (X d w b = gam d w ps * sig d w ps (n - 1) + sig d w ps (n - 2)) ∧
    (∀ m, m + 2 < n → X d w (b + m + 1) = gam d w ps * X d w (b + m) + sig d w ps (n - 3 - m)) ∧
    (∀ j, j < kk → X d w (b + n + 2 * (j + 1) - 2) =
      sent (X d w (b + n + 2 * j - 2)) (round d w ps j).1 (round d w ps j).2.1 (rv d w ps j)) ∧
    (X d w EB = Limbs.eval d one * rv d w ps (kk - 1) + Limbs.eval d one) ∧
    (X d w (EB + 1) = Limbs.eval d one * rv d w ps (kk - 1)) ∧
    (∀ l a, l + 2 ≤ kk → a < 2 ^ (l + 1) →
      X d w (EB + 2 ^ (l + 2) - 2 + 2 * a) =
        X d w (EB + 2 ^ (l + 1) - 2 + a) * rv d w ps (kk - 2 - l) + X d w (EB + 2 ^ (l + 1) - 2 + a)) ∧
    (∀ l a, l + 2 ≤ kk → a < 2 ^ (l + 1) →
      X d w (EB + 2 ^ (l + 2) - 2 + (2 * a + 1)) =
        X d w (EB + 2 ^ (l + 1) - 2 + a) * rv d w ps (kk - 2 - l)) ∧
    (∀ i, i + 2 < n → X d w (Gc (i + 2)) = gam d w ps * X d w (Gc (i + 1))) ∧
    (∀ i, i + 1 < n → X d w (UB + i) = X d w (EB + n - 2 + (i + 1)) * X d w (Gc (i + 1))) ∧
    (X d w AB = X d w (EB + n - 2) * wv d w ps 0) ∧
    (∀ i, i + 1 < n → X d w (AB + i + 1) = X d w (UB + i) * wv d w ps (i + 1) + X d w (AB + i)) ∧
    (X d w (g ps 3) = X d w (AB + n - 1) * X d w (g ps 2)) := by
  have hn : 2 ≤ 2 ^ g ps 0 :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g ps 0 := Nat.pow_le_pow_right (by omega) hk
  dsimp only
  simp only [gam, sig, wv, rv, round, g] at hn hk ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have r := hgate_eq hd (hall _ (mem_appL (mem_one sFirst)))
    fev at r; grind
  · intro m hm
    have r := hgate_eq hd (hall _ (mem_appR (mem_appL (mem_range (j := m) (by fev; omega)
      (mem_one sStep)))))
    fev at r; grind
  · intro j hj
    have rh := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appL (mem_range (j := j) (by fev; omega)
      (mem_appL (mem_one hRow)))))))
    have rc := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appL (mem_range (j := j) (by fev; omega)
      (mem_appR (mem_one cRow)))))))
    fev at rh rc; simp only [sent]; grind
  · have r := gate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appL (mem_appL
      (mem_one lev1a))))))) (l := 0) (by simp [Ex.eval])
    simp only [lin_eval hd, tsum, List.foldr_cons, List.foldr_nil, at_eval hd, limbs_zero hd] at r
    fev at r; grind
  · have r := gate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appL (mem_appR (mem_appL
      (mem_one lev1b)))))))) (l := 0) (by simp [Ex.eval])
    simp only [lin_eval hd, tsum, List.foldr_cons, List.foldr_nil, at_eval hd, limbs_zero hd] at r
    fev at r; grind
  · intro l a hl ha
    have r := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appL (mem_appR (mem_appR
      (mem_range (j := l) (by fev; omega) (mem_range (j := a) (by fev; omega)
        (mem_appL (mem_one levA)))))))))))
    fev at r; grind
  · intro l a hl ha
    have r := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appL (mem_appR (mem_appR
      (mem_range (j := l) (by fev; omega) (mem_range (j := a) (by fev; omega)
        (mem_appR (mem_one levB)))))))))))
    fev at r; grind
  · intro i hi
    have r := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL
      (mem_range (j := i) (by fev; omega) (mem_one gRow))))))))
    fev at r; grind
  · intro i hi
    have r := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appL
      (mem_range (j := i) (by fev; omega) (mem_one uRow)))))))))
    fev at r; grind
  · have r := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR
      (mem_appL (mem_one acc0)))))))))
    fev at r; grind
  · intro i hi
    have r := hgate_eq hd (hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR
      (mem_appR (mem_appL (mem_range (j := i) (by fev; omega) (mem_one accRow)))))))))))
    fev at r; grind
  · have h := hall _ (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR (mem_appR
      (mem_appR (mem_appR (mem_one final)))))))))
    have row := h 0 (Nat.le_refl 0) (by simp [final, TRow.inst, Ex.eval])
    simp only [final, TRow.inst, lin1 hd] at row
    fev at row
    have := hd.char2 (X d w (ps.getD 3 0))
    grind

/-- The rows of a satisfied `head`. -/
theorem head_hall (seg : Nat → Seg) (hw : seg 0 = w)
    (h : (head.piece ps).Holds d seg) : ∀ r ∈ headRegion.rows.eval TRow.inst ps [], r.Holds d 9 w := by
  have hreg := h.1 (headRegion.inst ps []) (by
    simp [Tmpl.piece, head, Many.eval, TItem.inst, Piece.regions])
  have e : seg (headRegion.inst ps []).seg = w := hw
  rw [e] at hreg
  exact fun r hr => hreg.1 r hr

theorem two_le_pow (hk : 1 ≤ g ps 0) : 2 ≤ 2 ^ g ps 0 :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ g ps 0 := Nat.pow_le_pow_right (by omega) hk

/-- On a table satisfying `head`, the cell `claimOut k base` holds the claim
    `sum_i gamma ^ i * sigma_i` after the `k` index rounds. -/
theorem head_claim (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w) (hk : 1 ≤ g ps 0)
    (h : (head.piece ps).Holds d seg) :
    X d w (claimOut (g ps 0) (g ps 4)) =
      sentAll (sumTo (fun i => gam d w ps ^ i * sig d w ps i) (2 ^ g ps 0))
        ((List.range (g ps 0)).map (round d w ps)) := by
  obtain ⟨r1, rs, rr, -⟩ := head_rows hd hk (head_hall seg hw h)
  have hn := two_le_pow hk
  have hS := horner_top (gam d w ps) (sig d w ps) (fun m => X d w (g ps 4 + m)) (2 ^ g ps 0) hn
    (by simpa using r1) (fun m hm => by simpa [Nat.add_assoc] using rs m hm)
  have hC := rounds_chain (fun j => X d w (g ps 4 + 2 ^ g ps 0 + 2 * j - 2))
    (fun j => (round d w ps j).1) (fun j => (round d w ps j).2.1) (rv d w ps) (g ps 0) rr
  have e0 : X d w (g ps 4 + 2 ^ g ps 0 + 2 * 0 - 2) = X d w (g ps 4 + (2 ^ g ps 0 - 2)) := by
    rw [show g ps 4 + 2 ^ g ps 0 + 2 * 0 - 2 = g ps 4 + (2 ^ g ps 0 - 2) by omega]
  rw [claimOut, hC, e0, hS]
  rfl

/-- On a table satisfying `head`, the cell `weightOut k base i` holds
    `e_i = prod_(j<k) (if bit j of i then r_j else 1 + r_j)`. Who discharges
    `hone`: the reading of `BinExt320` words, in which the limbs
    `(1, 0, 0, 0, 0)` are `BinExt::ONE`. -/
theorem head_weights (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (seg : Nat → Seg)
    (hw : seg 0 = w) (hk : 1 ≤ g ps 0) (h : (head.piece ps).Holds d seg) :
    ∀ i, i < 2 ^ g ps 0 → X d w (weightOut (g ps 0) (g ps 4) i) = weight d w ps i := by
  obtain ⟨-, -, -, h1a, h1b, hA, hB, -⟩ := head_rows hd hk (head_hall seg hw h)
  have hn := two_le_pow hk
  have ho : Limbs.eval d one = 1 := hone
  rw [ho] at h1a h1b
  let EB := g ps 4 + 2 ^ g ps 0 - 1 + 2 * g ps 0
  have hl := levels_eq (rv d w ps) (g ps 0) (fun l a => X d w (EB + 2 ^ l - 2 + a))
    (by simp only [EB, Nat.pow_one, Nat.add_zero]; grind)
    (by simp only [EB, Nat.pow_one]; grind)
    hA hB (g ps 0) hk (Nat.le_refl _)
  intro i hi
  have e : weightOut (g ps 0) (g ps 4) i = EB + 2 ^ g ps 0 - 2 + i := by
    simp only [weightOut, EB, Nat.pow_succ]; omega
  rw [e, hl i hi, weight]
  exact prodTo_congr fun t _ => by rw [Nat.sub_self, Nat.zero_add]

/-- On a table satisfying `head`, `E = M * sum_(i<N) e_i * gamma ^ i * W_i`.
    `hone` as for `head_weights`. -/
theorem head_check (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (seg : Nat → Seg)
    (hw : seg 0 = w) (hk : 1 ≤ g ps 0) (h : (head.piece ps).Holds d seg) :
    X d w (g ps 3) =
      X d w (g ps 2) * sumTo (fun i => weight d w ps i * gam d w ps ^ i * wv d w ps i) (2 ^ g ps 0) := by
  have hweights := head_weights hd hone seg hw hk h
  obtain ⟨-, -, -, -, -, -, -, hg, hu, ha0, ha, hfin⟩ := head_rows hd hk (head_hall seg hw h)
  have hn := two_le_pow hk
  let n := 2 ^ g ps 0
  let EB := g ps 4 + n - 1 + 2 * g ps 0
  let GB := EB + 2 * n - 2
  let UB := GB + n - 2
  let AB := UB + n - 1
  let Gc := fun i => if 1 < i then GB + i - 2 else g ps 1
  have hpow := pow_chain (gam d w ps) (fun i => X d w (Gc i)) n (by simp [Gc, gam])
    (fun i hi1 hi => by
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      exact hg m hi)
  have e : ∀ t, t < n → X d w (EB + n - 2 + t) = weight d w ps t := fun t ht => by
    rw [← hweights t ht]; congr 1; simp only [weightOut, EB, n, Nat.pow_succ]; omega
  have hacc := acc_chain (fun i => X d w (AB + i)) (fun t => weight d w ps t * gam d w ps ^ t)
    (wv d w ps) n
    (by simp only [Nat.add_zero, Semiring.pow_zero]; rw [ha0, ← e 0 (by omega)]; simp only [Nat.add_zero]; grind)
    (fun i hi => by
      rw [← Nat.add_assoc, ha i hi, hu i hi, e (i + 1) hi, hpow (i + 1) (by omega) hi])
    (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hacc
  rw [hfin]
  show X d w (AB + n - 1) * X d w (g ps 2) = X d w (g ps 2) * sumTo _ n
  rw [Nat.add_sub_assoc (show 1 ≤ 2 ^ g ps 0 by omega), hacc]
  grind

end head

/-! ## `fibers` -/

section fibers
variable {F : Type} [CommRing F] (d : Decode F) (w : Seg) (ps : List Nat)

/-- Slot `s` of lane `q`. -/
def Y (q s : Nat) : F := cell d 8 w q s

/-- `F_(i,q)`: slot `p4` of lane `q` for `i = 0`, else slot `p5 + i - 1`. -/
def fib (i q : Nat) : F := if i = 0 then Y d w q (g ps 4) else Y d w q (g ps 5 + i - 1)

variable {d w ps}

theorem sT_eval (hd : d.Lawful) (l : Nat) (env : List Nat) (s : Ex) :
    Term.eval d 8 w l ((sT s).inst ps env) = Y d w l (s.eval ps env) := by
  simp [sT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, Y]
  grind

theorem eT_eval (hd : d.Lawful) (l : Nat) (env : List Nat) (i : Ex) :
    Term.eval d 8 w l ((eT i).inst ps env) = Y d w (g ps 2) (g ps 3 + i.eval ps env) := by
  simp [eT, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, Y, Forest.P, Ex.eval, g]
  grind

/-- On a table satisfying `fibers` with `N ≥ 1`, each lane `q < draws` holds
    `sum_(i<N) e_i * F_(i,q)` in slot `p6 + N - 1`, `e_i` slot `p3 + i` of
    lane `p2`. -/
theorem fibers_sound (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = w) (hN : 1 ≤ g ps 1)
    (h : (fibers.piece ps).Holds d seg) :
    ∀ q, q < g ps 0 → Y d w q (g ps 6 + g ps 1 - 1) =
      sumTo (fun i => Y d w (g ps 2) (g ps 3 + i) * fib d w ps i q) (g ps 1) := by
  have hreg := h.1 (fibersRegion.inst ps []) (by
    simp [Tmpl.piece, fibers, Many.eval, TItem.inst, Piece.regions])
  have e : seg (fibersRegion.inst ps []).seg = w := hw
  rw [e] at hreg
  have hall : ∀ r ∈ fibersRegion.rows.eval TRow.inst ps [], r.Holds d 8 w := fun r hr => hreg.1 r hr
  intro q hq
  have lin1 : ∀ env (t : TTerm), Lin.eval d 8 w q ((lin [t]).inst ps env) =
      Term.eval d 8 w q (t.inst ps env) := fun env t => by
    rw [lin_eval hd]; simp only [tsum, List.foldr_cons, List.foldr_nil, limbs_zero hd]; grind
  have h0 := gate_eq hd (hall _ (mem_appL (mem_one fibFirst))) (l := q)
    (by simpa [Forest.P, Ex.eval, g] using hq)
  simp only [lin1, tsum, List.foldr_nil, sT_eval hd, eT_eval hd, limbs_zero hd, accT, Forest.P,
    Ex.eval] at h0
  have hacc := acc_chain (fun i => Y d w q (g ps 6 + i)) (fun i => Y d w (g ps 2) (g ps 3 + i))
    (fun i => fib d w ps i q) (g ps 1)
    (by simp only [fib, ↓reduceIte]; simp only [g] at *; grind)
    (fun i hi => by
      have r := gate_eq hd (hall _ (mem_appR (mem_range (j := i)
        (by simp only [Forest.P, Ex.eval, eval_sub]; simp only [g] at hi; omega)
        (mem_one fibStep)))) (l := q)
        (by simpa [Forest.P, Ex.eval, g] using hq)
      simp only [lin1, tsum, List.foldr_cons, List.foldr_nil, sT_eval hd, eT_eval hd, limbs_zero hd,
        accT, fT, Forest.P, Forest.v, Ex.eval, eval_sub, List.getD_cons_zero] at r
      simp only [fib, Nat.add_one_ne_zero, ↓reduceIte]
      simp only [g] at *
      grind)
    (g ps 1 - 1) (by omega)
  rw [show g ps 1 - 1 + 1 = g ps 1 by omega] at hacc
  rw [← hacc]
  congr 1
  omega

end fibers

#assert_std_axioms head_claim head_weights head_check fibers_sound

end Dsig.Sheetpan.ForestSound

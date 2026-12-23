/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.TransparentLinksSpec
import Dsig.Tactics.StdAxioms

/-! # A batched weight over runs of consecutive words, in closed form

The pointer link's claims weigh words of a record: `L_i(x) = eq(x, w_i)`, and the verifier needs `Σ_i β^i L_i(x)`. Where the
words are consecutive the sum has a closed form. For the `2^k` words from `p · 2^k` on (`block_value`)

    Σ_{d < 2^k} β^d eq(x, p 2^k + d) = eq(x_{≥k}, p) · Π_{t<k} ((1 + x_t) + x_t β^(2^t)),

since `β^d` is the product of the `β^(2^t)` over the bits `t` of `d`. `blocks` cuts a list of words into such blocks, each as long
as the words allow, and `runs_sum` says that the blocks' values, each by the power of `β` at its first word, add up to the sum over
the words.

`target_weight` and `host_weight` are the two sums the pointer link needs: over a target part's columns, and over the columns that a
host's ports gather, as `TransparentLinksSpec.tWeights_spec` and `hWeights_spec` say them. `targetClaims_weightEval` and
`hostClaims_weightEval` say that the register the verifier's steps leave holds the closed form. A machine that knows the mark
`TransparentVm.Kind.runs` computes it that way (`dsig_solana_wire::semvm`). -/

namespace PanZk.Zkvm.TransparentRuns

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentLinks
open PanZk.Zkvm.TransparentVmSpec hiding challenge_spec export_spec
open PanZk.Zkvm.TransparentVmSumcheck hiding recv1_at challenge_at recv_at verifyRounds_spec
open PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling PanZk.Zkvm.TransparentLinksSpec
open Dsig.BinField Dsig.Spine

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## One block -/

/-- `β^(2^k)`, by squaring. -/
def square (β : F.E) : Nat → F.E
  | 0 => β
  | k + 1 => square (β * β) k

/-- `Π_t ((1 + x_t) + x_t β^(2^t))`. -/
def runFactor (β : F.E) : List F.E → F.E
  | [] => 1
  | x :: xs => ((1 + x) + x * β) * runFactor (β * β) xs

/-- The `2^k` consecutive words from `place · 2^k` on. -/
structure Block where
  k : Nat
  place : Nat
  deriving Repr, DecidableEq

def Block.words (b : Block) : List Nat := (List.range (2 ^ b.k)).map (b.place * 2 ^ b.k + ·)

/-- The closed form: `eq(x_{≥k}, place) · Π_{t<k} ((1 + x_t) + x_t β^(2^t))`. -/
def Block.value (β : F.E) (xs : List F.E) (b : Block) : F.E := eqKj b.place (xs.drop b.k) 0 * runFactor β (xs.take b.k)

theorem rlc_cons (β c : F.E) (cs : List F.E) : rlc β (c :: cs) = c + β * rlc β cs := rfl

theorem rlc_nil (β : F.E) : rlc β ([] : List F.E) = 0 := rfl

theorem range_double {α : Type} (f : Nat → α) : ∀ n, (List.range (2 * n)).map f = (List.range n).flatMap fun i => [f (2 * i), f (2 * i + 1)]
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.range_succ, List.map_append,
      List.map_append, range_double f n, List.flatMap_append, List.append_assoc]
    rfl

theorem words_succ (k p : Nat) : (Block.mk (k + 1) p).words = (Block.mk k p).words.flatMap fun w => [2 * w, 2 * w + 1] := by
  unfold Block.words
  dsimp only
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, range_double, List.flatMap_map]
  congr 1
  funext i
  rw [show p * (2 * 2 ^ k) = 2 * (p * 2 ^ k) by rw [Nat.mul_left_comm]]
  rw [show 2 * (p * 2 ^ k) + 2 * i = 2 * (p * 2 ^ k + i) by omega, show 2 * (p * 2 ^ k) + (2 * i + 1) = 2 * (p * 2 ^ k + i) + 1 by omega]

theorem eqKj_succ (w : Nat) : ∀ (xs : List F.E) (j : Nat), eqKj w xs (j + 1) = eqKj (w / 2) xs j
  | [], _ => rfl
  | x :: xs, j => by rw [eqKj, eqKj, eqKj_succ w xs (j + 1), Nat.testBit_succ]

theorem eqKj_even (w : Nat) (x : F.E) (xs : List F.E) : eqKj (2 * w) (x :: xs) 0 = (1 + x) * eqKj w xs 0 := by
  rw [eqKj, eqKj_succ, show 2 * w / 2 = w by omega, show (2 * w).testBit 0 = false by simp [Nat.testBit_zero]]
  simp

theorem eqKj_odd (w : Nat) (x : F.E) (xs : List F.E) : eqKj (2 * w + 1) (x :: xs) 0 = x * eqKj w xs 0 := by
  rw [eqKj, eqKj_succ, show (2 * w + 1) / 2 = w by omega, show (2 * w + 1).testBit 0 = true by simp [Nat.testBit_zero]]
  simp

theorem rlc_pairs (β x : F.E) (e : Nat → F.E) : ∀ l : List Nat,
    rlc β (l.flatMap fun w => [(1 + x) * e w, x * e w]) = ((1 + x) + x * β) * rlc (β * β) (l.map e)
  | [] => by show (0 : F.E) = _ * 0; grind
  | w :: l => by
    rw [List.flatMap_cons, List.map_cons, List.cons_append, List.cons_append, List.nil_append, rlc_cons, rlc_cons, rlc_cons,
      rlc_pairs β x e l]
    grind

/-- **A block's closed form is its sum**: `Σ_{d < 2^k} β^d eq(x, p 2^k + d)`. -/
theorem block_value : ∀ (k p : Nat) (β : F.E) (xs : List F.E), k ≤ xs.length →
    (Block.mk k p).value β xs = rlc β ((Block.mk k p).words.map fun w => eqKj w xs 0)
  | 0, p, β, xs, _ => by
    show eqKj p xs 0 * 1 = eqKj (p * 2 ^ 0 + 0) xs 0 + β * 0
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]; grind
  | k + 1, p, β, [], h => by simp at h
  | k + 1, p, β, x :: xs, h => by
    have ih := block_value k p (β * β) xs (by simpa using h)
    rw [words_succ, List.map_flatMap]
    simp only [List.map_cons, List.map_nil, eqKj_even, eqKj_odd]
    rw [rlc_pairs β x (fun w => eqKj w xs 0), ← ih]
    show eqKj p (xs.drop k) 0 * (((1 + x) + x * β) * runFactor (β * β) (xs.take k)) =
      ((1 + x) + x * β) * (eqKj p (xs.drop k) 0 * runFactor (β * β) (xs.take k))
    grind

/-! ## A list of words -/

/-- The largest `k ≤ most` for which `ws` starts with the `2^k` words of a block. -/
def longest (ws : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if ws.take (2 ^ (k + 1)) = (Block.mk (k + 1) (ws.headD 0 / 2 ^ (k + 1))).words then k + 1 else longest ws k

/-- `ws` cut into blocks of at most `2^most` words, each the longest that starts where the one before ends. -/
def blocks (most : Nat) : List Nat → List Block
  | [] => []
  | w :: ws => ⟨longest (w :: ws) most, w / 2 ^ longest (w :: ws) most⟩ :: blocks most (ws.drop (2 ^ longest (w :: ws) most - 1))
termination_by ws => ws.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem longest_le (ws : List Nat) : ∀ most, longest ws most ≤ most
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold longest
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (longest_le ws k)

theorem longest_words (w : Nat) (ws : List Nat) : ∀ most,
    (Block.mk (longest (w :: ws) most) (w / 2 ^ longest (w :: ws) most)).words = (w :: ws).take (2 ^ longest (w :: ws) most)
  | 0 => by
    show [w / 2 ^ 0 * 2 ^ 0 + 0] = (w :: ws).take 1
    simp
  | k + 1 => by
    by_cases h : (w :: ws).take (2 ^ (k + 1)) = (Block.mk (k + 1) (w / 2 ^ (k + 1))).words
    · have e : longest (w :: ws) (k + 1) = k + 1 := by
        unfold longest
        exact ite_eq_left h
      rw [e]; exact h.symm
    · have e : longest (w :: ws) (k + 1) = longest (w :: ws) k := by
        conv => lhs; unfold longest
        exact ite_eq_right h
      rw [e]; exact longest_words w ws k

/-- **The blocks' words, one block after another, are the words.** -/
theorem blocks_words (most : Nat) (ws : List Nat) : (blocks most ws).flatMap Block.words = ws := by
  fun_induction blocks most ws with
  | case1 => rfl
  | case2 w ws ih =>
    rw [List.flatMap_cons, ih, longest_words]
    have hp : 2 ^ longest (w :: ws) most = (2 ^ longest (w :: ws) most - 1) + 1 := by
      have := Nat.two_pow_pos (longest (w :: ws) most); omega
    rw [show ws.drop (2 ^ longest (w :: ws) most - 1) = (w :: ws).drop (2 ^ longest (w :: ws) most) by
      conv => rhs; rw [hp]
      rfl]
    exact List.take_append_drop _ _

theorem blocks_le (most : Nat) (ws : List Nat) : ∀ b ∈ blocks most ws, b.k ≤ most := by
  fun_induction blocks most ws with
  | case1 => simp
  | case2 w ws ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact longest_le _ _
    · exact ih b hb

/-- The values of blocks that follow one another, each by the power of `β` at its first word: one product by `β^(2^k)` past a block of
`2^k` words. -/
def sumBlocks (β : F.E) (xs : List F.E) : List Block → F.E
  | [] => 0
  | b :: bs => b.value β xs + square β b.k * sumBlocks β xs bs

/-- `β^n`. -/
def pow (β : F.E) : Nat → F.E
  | 0 => 1
  | n + 1 => β * pow β n

theorem pow_double (β : F.E) : ∀ n, pow β (2 * n) = pow (β * β) n
  | 0 => rfl
  | n + 1 => by
    show β * (β * pow β (2 * n)) = β * β * pow (β * β) n
    rw [pow_double β n]; grind

theorem square_eq : ∀ (k : Nat) (β : F.E), square β k = pow β (2 ^ k)
  | 0, β => by show β = β * 1; grind
  | k + 1, β => by
    rw [Nat.pow_succ, Nat.mul_comm, pow_double, ← square_eq k (β * β)]; rfl

theorem rlc_append (β : F.E) : ∀ as bs : List F.E, rlc β (as ++ bs) = rlc β as + pow β as.length * rlc β bs
  | [], bs => by show rlc β bs = 0 + 1 * rlc β bs; grind
  | a :: as, bs => by
    rw [List.cons_append, rlc_cons, rlc_cons, rlc_append β as bs]
    show a + β * (rlc β as + pow β as.length * rlc β bs) = a + β * rlc β as + β * pow β as.length * rlc β bs
    grind

theorem sumBlocks_eq (β : F.E) (xs : List F.E) : ∀ bs : List Block, (∀ b ∈ bs, b.k ≤ xs.length) →
    sumBlocks β xs bs = rlc β ((bs.flatMap Block.words).map fun w => eqKj w xs 0)
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.flatMap_cons, List.map_append, rlc_append, sumBlocks, sumBlocks_eq β xs bs fun b' hb => h b' (List.mem_cons_of_mem _ hb),
      block_value b.k b.place β xs (h b (List.mem_cons_self ..)), square_eq]
    simp [Block.words]

/-- **The sum over runs of words**: `Σ_i β^i eq(x, w_i)`, a product or two and an `eq` of the high coordinates for each block of
consecutive words. -/
theorem runs_sum (β : F.E) (xs : List F.E) (most : Nat) (h : most ≤ xs.length) (ws : List Nat) :
    sumBlocks β xs (blocks most ws) = rlc β (ws.map fun w => prodL (facs w xs 0)) := by
  rw [sumBlocks_eq β xs _ fun b hb => Nat.le_trans (blocks_le most ws b hb) h, blocks_words]
  simp only [prodL_facs]

/-! ## The link's two sums -/

theorem prodL_append' (as bs : List F.E) : prodL (as ++ bs) = prodL as * prodL bs := by
  induction as with
  | nil => show prodL bs = 1 * prodL bs; grind
  | cons a as ih => show a * prodL (as ++ bs) = a * prodL as * prodL bs; rw [ih]; grind

theorem rlc_scale {α : Type} (β k : F.E) (f : α → F.E) : ∀ l : List α, rlc β (l.map fun a => k * f a) = k * rlc β (l.map f)
  | [] => by show (0 : F.E) = k * 0; grind
  | a :: l => by rw [List.map_cons, List.map_cons, rlc_cons, rlc_cons, rlc_scale β k f l]; grind

/-- **A target part's columns**: the sum `weightEval_spec` leaves over the weights of `tWeights_spec`. -/
theorem target_weight (β : F.E) (low hi : List F.E) (most : Nat) (h : most ≤ hi.length) (ws : List Nat) :
    rlc β (ws.map fun w => prodL (low ++ facs w hi 0)) = prodL low * sumBlocks β hi (blocks most ws) := by
  simp only [prodL_append']
  rw [rlc_scale β (prodL low) (fun w => prodL (facs w hi 0)), runs_sum β hi most h ws]

theorem wsum_zero {α : Type} : ∀ (πv : List F.E) (l : List α), wsum πv (l.map fun _ => (0 : F.E)) = 0
  | [], l => by cases l <;> rfl
  | _ :: _, [] => rfl
  | p :: πv, a :: l => by rw [List.map_cons, wsum_cons, wsum_zero πv l]; grind

theorem wsum_add {α : Type} (β : F.E) (f g : α → F.E) : ∀ (πv : List F.E) (l : List α),
    wsum πv (l.map fun a => f a + β * g a) = wsum πv (l.map f) + β * wsum πv (l.map g)
  | [], l => by cases l <;> (show (0 : F.E) = 0 + β * 0; grind)
  | _ :: _, [] => by show (0 : F.E) = 0 + β * 0; grind
  | p :: πv, a :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, wsum_cons, wsum_cons, wsum_cons, wsum_add β f g πv l]; grind

/-- The sum over columns and the sum over ports change places. -/
theorem rlc_wsum {α : Type} (β : F.E) (πv : List F.E) (l : List α) (f : Nat → α → F.E) : ∀ cols : List Nat,
    rlc β (cols.map fun c => wsum πv (l.map (f c))) = wsum πv (l.map fun a => rlc β (cols.map fun c => f c a))
  | [] => by
    show (0 : F.E) = wsum πv (l.map fun _ => (0 : F.E))
    rw [wsum_zero]
  | c :: cols => by
    rw [List.map_cons, rlc_cons, rlc_wsum β πv l f cols]
    simp only [List.map_cons, rlc_cons]
    rw [wsum_add β (f c) (fun a => rlc β (cols.map fun c => f c a)) πv l]

theorem map_getD_range (ws : List Nat) : (List.range ws.length).map (fun i => ws.getD i 0) = ws := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **A host's gathered columns**: the sum `weightEval_spec` leaves over the weights of `hWeights_spec`. The enable word is one `eq` a
port, and the columns after it are, for each port, blocks of its words. -/
theorem host_weight (β : BinExt320) (τv πv xv : List BinExt320) (nc most : Nat) (hm : most ≤ (xv.drop 6).length)
    (words : List (List Nat)) (hlen : ∀ ws ∈ words, ws.length = 1 + nc) :
    rlc β ((List.range (1 + nc)).map (gatherV τv πv xv words)) =
      prodL (F := bin320) (facs 0 (xv.take 6) 0) * wsum (F := bin320) πv (words.map fun ws => eqKj (ws.headD 0) (xv.drop 6) 0) +
      β * (prodL (F := bin320) (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) *
        wsum (F := bin320) πv (words.map fun ws => sumBlocks (F := bin320) β (xv.drop 6) (blocks most ws.tail))) := by
  have hcols : (List.range nc).map (fun c => gatherV τv πv xv words (c + 1)) = (List.range nc).map fun c =>
      prodL (F := bin320) (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) *
        wsum (F := bin320) πv (words.map fun ws => prodL (F := bin320) (facs (ws.getD (c + 1) 0) (xv.drop 6) 0)) := by
    refine List.map_congr_left fun c _ => ?_
    show wsum (F := bin320) πv _ * prodL (F := bin320) _ = _
    grind
  rw [Nat.add_comm 1 nc, List.range_succ_eq_map, List.map_cons, List.map_map]
  show rlc β (gatherV τv πv xv words 0 :: (List.range nc).map fun c => gatherV τv πv xv words (c + 1)) = _
  rw [hcols, rlc_cons (F := bin320), rlc_scale (F := bin320) β _ (fun c => wsum (F := bin320) πv
    (words.map fun ws => prodL (F := bin320) (facs (ws.getD (c + 1) 0) (xv.drop 6) 0))),
    rlc_wsum (F := bin320) β πv words (fun c ws => prodL (F := bin320) (facs (ws.getD (c + 1) 0) (xv.drop 6) 0))]
  have hcol : ∀ ws ∈ words, rlc β ((List.range nc).map fun c => prodL (F := bin320) (facs (ws.getD (c + 1) 0) (xv.drop 6) 0)) =
      sumBlocks (F := bin320) β (xv.drop 6) (blocks most ws.tail) := by
    intro ws hws
    rw [runs_sum (F := bin320) β (xv.drop 6) most hm ws.tail]
    congr 1
    have hl := hlen ws hws
    cases ws with
    | nil => simp at hl; omega
    | cons w ws =>
      have hn : nc = ws.length := by simp at hl; omega
      subst hn
      conv => rhs; rw [List.tail_cons, ← map_getD_range ws, List.map_map]
      rfl
  rw [List.map_congr_left hcol]
  have h0 : words.map (fun ws => prodL (F := bin320) (facs (ws.getD 0 0) (xv.drop 6) 0)) =
      words.map fun ws => eqKj (F := bin320) (ws.headD 0) (xv.drop 6) 0 := by
    refine List.map_congr_left fun ws _ => ?_
    rw [prodL_facs]
    cases ws <;> rfl
  show wsum (F := bin320) πv (words.map fun ws => prodL (F := bin320) (facs (ws.getD 0 0) (xv.drop 6) 0)) *
    prodL (F := bin320) (facs 0 (xv.take 6) 0) + _ = _
  rw [h0]; grind

/-! ## The verifier's registers -/

variable {S : Streams}

/-- **The batched weight of a target part's claims** is left in a register as the closed form over the blocks of its columns' words. -/
theorem targetClaims_weightEval {s : St bin320} (h : Inv S s) (L : Link) (p : Part) (hp : L.parts = [p]) (c : Coins)
    (r tVals : List V) {τv : List BinExt320} (htau : HoldsL S s c.tauB τv) {x : List V} {xv : List BinExt320} (hx : HoldsL S s x xv)
    {beta : V} {β : BinExt320} (hb : Holds S s beta β) (most : Nat) (hm : most ≤ (xv.drop 6).length) :
    ∀ g ∈ targetClaims L c r tVals, Spec S s (g.weightEval beta x) True (Val S s
      (prodL (F := bin320) (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) *
        sumBlocks (F := bin320) β (xv.drop 6) (blocks most (p.columns.map p.word)))) := by
  intro g hg
  rw [targetClaims_one L p hp, List.mem_singleton] at hg
  subst hg
  rw [← target_weight (F := bin320) β _ (xv.drop 6) most hm, List.map_map]
  exact weightEval_spec _ hb (tWeights_spec h c p htau hx)

/-- **The batched weight of a host segment's claims** (`rowClaims`, whose first claims have the weights `hWeights`: `rowClaims_eq`) is
left in a register as the closed form over the blocks of its ports' words. -/
theorem hostClaims_weightEval {s : St bin320} (h : Inv S s) (g : SegClaims bin320) (nc : Nat) (c : Coins) (words : List (List Nat))
    {eqPi : List V} (hg : g.weights = hWeights nc c words eqPi)
    {πv : List BinExt320} (hpi : HoldsL S s eqPi πv) {τv : List BinExt320} (htau : HoldsL S s c.tauB τv)
    {x : List V} {xv : List BinExt320} (hx : HoldsL S s x xv) (hlen : ∀ ws ∈ words, ws.length = 1 + nc)
    (hw : ∀ ws ∈ words, ∀ w ∈ ws, w < 2 ^ (xv.length - 6))
    {beta : V} {β : BinExt320} (hb : Holds S s beta β) (most : Nat) (hm : most ≤ (xv.drop 6).length) :
    Spec S s (g.weightEval beta x) True (Val S s
      (prodL (F := bin320) (facs 0 (xv.take 6) 0) * wsum (F := bin320) πv (words.map fun ws => eqKj (ws.headD 0) (xv.drop 6) 0) +
      β * (prodL (F := bin320) (List.zipWith (fun a b => 1 + a + b) τv (xv.take 6)) *
        wsum (F := bin320) πv (words.map fun ws => sumBlocks (F := bin320) β (xv.drop 6) (blocks most ws.tail))))) := by
  rw [← host_weight β τv πv xv nc most hm words hlen]
  refine weightEval_spec g hb ?_
  rw [hg]
  exact hWeights_spec h nc c words hpi htau hx (fun ws hws => Nat.le_of_eq (hlen ws hws).symm) hw

-- A run that starts and ends inside aligned blocks, with a word out of order before it.
#guard blocks 5 [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] == [⟨0, 4⟩, ⟨0, 7⟩, ⟨3, 1⟩, ⟨1, 8⟩]

#assert_std_axioms block_value blocks_words runs_sum target_weight host_weight targetClaims_weightEval hostClaims_weightEval

end PanZk.Zkvm.TransparentRuns

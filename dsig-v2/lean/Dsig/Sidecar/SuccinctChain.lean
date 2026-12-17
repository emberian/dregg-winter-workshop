import Dsig.Sidecar.Succinct
import Dsig.Sidecar.ParityLink

/-!
# `Dsig.Sidecar.SuccinctChain` — the parity link's weights, folded in closed form

The parity link (`Dsig.Sidecar.ParityLink`) asks the sidecar's opening for one linear claim
`⟨W, V_D⟩ = u` whose weight at the committed slot of position `p` is `Σ_c γ_c lift β_0 βs p c`.
`linear_form.rs` keeps `W` as a `ChainTerm`: a row `ρ` (128 entries) and blocks of digit lists,
and `W(i) = ρ · (ops of i's digits, lowest digit first) e_0`, summed over the subcubes holding
`i`. This module states that representation over any commutative ring `F` and proves the fold the
verifier computes.

## Folding (`ChainTerm::fold_into`)

A digit (`Digit`) is `free z o` (either bit, with op lists `z` and `o`) or `fixed b ops` (only bit
`b`); an op (`LinOp`) is a linear map on vectors `ℕ → F`, and linearity is all that is used.
`runD ds j v` applies the ops of `j`'s digits to `v`, lowest first, and is `0` when a fixed digit
disagrees or `j` has bits past the digits. `blockVal ρ b i` is `W(i)` for one `ChainBlock`.

* `foldAll_runD`: folding `j ↦ ρ · runD ds j v` by `rs` (`|rs| ≤ |ds|`) is
  `i ↦ ρ · runD (ds.drop |rs|) i (foldD ds rs v)`, where `foldD` folds digit `t` by
  `Σ_bit eq(r_t, bit) · ops_t(bit)`.
* `foldAll_block_ge` (`|rs| ≥ e`, the low length) and `foldAll_block_lt` (`|rs| < e`): the two
  branches of `fold_into`, with the sums over the low and high subcubes where the Rust puts them.
* `foldAll_chain`: a chain term (a list of blocks) folds block by block.
-/

namespace Dsig.Sidecar.SuccinctChain

open Dsig.Sidecar.Succinct

set_option autoImplicit false

section generic

variable {F : Type} [Lean.Grind.CommRing F]

/-- A linear map on vectors `ℕ → F`. -/
def IsLin (f : (Nat → F) → (Nat → F)) : Prop :=
  ∀ (a b : F) (v w : Nat → F), f (fun x => a * v x + b * w x) = fun x => a * f v x + b * f w x

/-- One op of a chain digit (`linear_form::LiftOp`), given by its action. -/
structure LinOp (F : Type) [Lean.Grind.CommRing F] where
  app : (Nat → F) → (Nat → F)
  lin : IsLin app

/-- The ops in order. -/
def applySeq : List (LinOp F) → (Nat → F) → (Nat → F)
  | [], v => v
  | o :: os, v => applySeq os (o.app v)

/-- One binary digit of a chain term's index (`linear_form::Digit`). -/
inductive Digit (F : Type) [Lean.Grind.CommRing F] where
  /-- Either bit, with the ops of bit `0` and of bit `1`. -/
  | free (z o : List (LinOp F))
  /-- Only bit `b`, with its ops; the other bit weighs `0`. -/
  | fixed (b : Bool) (ops : List (LinOp F))

/-- The digit's ops at `bit` applied to `v`, or `0` if the digit does not allow `bit`. -/
def Digit.step : Digit F → Bool → (Nat → F) → (Nat → F)
  | .free z o, bit, v => applySeq (if bit then o else z) v
  | .fixed b ops, bit, v => if b = bit then applySeq ops v else fun _ => 0

/-- The ops of `j`'s digits applied to `v`, lowest digit first; `0` if a fixed digit disagrees or
`j` has bits above the digits. -/
def runD : List (Digit F) → Nat → (Nat → F) → (Nat → F)
  | [], j, v => if j = 0 then v else fun _ => 0
  | d :: ds, j, v => runD ds (j / 2) (d.step (j % 2 = 1) v)

/-- `e_0`. -/
def unit0 : Nat → F := fun a => if a = 0 then 1 else 0

/-- `ρ · v` over the 128 entries. -/
def dotRow (row v : Nat → F) : F := lsum (List.range 128) fun a => row a * v a

/-- `Σ_bit eq(r, bit) · ops(bit) v` (`LiftCache::fold_digit`). -/
def foldDigit (d : Digit F) (r : F) (v : Nat → F) : Nat → F :=
  fun x => (1 - r) * d.step false v x + r * d.step true v x

/-- Fold digit `t` by `r_t`, for the digits that have a challenge (`LiftCache::fold_all`). -/
def foldD : List (Digit F) → List F → (Nat → F) → (Nat → F)
  | d :: ds, r :: rs, v => foldD ds rs (foldDigit d r v)
  | _, _, v => v

/-- `Σ_{a ∈ l} g a`, entrywise. -/
def vsum {α : Type} (l : List α) (g : α → Nat → F) : Nat → F := fun x => lsum l fun a => g a x

/-! ### Linearity -/

theorem IsLin.zero {f : (Nat → F) → (Nat → F)} (hf : IsLin f) : f (fun _ => 0) = fun _ => 0 := by
  have e : (fun _ : Nat => (0 : F)) = fun x => (0 : F) * (fun _ : Nat => (0 : F)) x + 0 * (fun _ : Nat => (0 : F)) x := by
    funext x; grind
  calc f (fun _ => 0) = f (fun x => (0 : F) * (fun _ : Nat => (0 : F)) x + 0 * (fun _ : Nat => (0 : F)) x) := by rw [← e]
    _ = fun _ => 0 := by rw [hf]; funext x; grind

theorem IsLin.comp {f g : (Nat → F) → (Nat → F)} (hf : IsLin f) (hg : IsLin g) : IsLin (fun v => f (g v)) := by
  intro a b v w
  simp only
  rw [hg, hf]

theorem isLin_id : IsLin (fun v : Nat → F => v) := fun _ _ _ _ => rfl

theorem isLin_zero : IsLin (fun _ : Nat → F => fun _ : Nat => (0 : F)) := by
  intro a b v w; funext x; grind

theorem IsLin.map_vsum {α : Type} {f : (Nat → F) → (Nat → F)} (hf : IsLin f) (g : α → Nat → F) :
    ∀ l : List α, f (vsum l g) = vsum l fun a => f (g a)
  | [] => by
    have : vsum ([] : List α) g = fun _ => 0 := rfl
    rw [this, hf.zero]; rfl
  | a :: l => by
    have e : vsum (a :: l) g = fun x => 1 * g a x + 1 * vsum l g x := by
      funext x; simp only [vsum, lsum_cons]; grind
    rw [e, hf, IsLin.map_vsum hf g l]
    funext x; simp only [vsum, lsum_cons]; grind

theorem applySeq_lin : ∀ os : List (LinOp F), IsLin (applySeq os)
  | [] => isLin_id
  | o :: os => by
    have : applySeq (o :: os) = fun v => applySeq os (o.app v) := rfl
    rw [this]; exact (applySeq_lin os).comp o.lin

theorem step_lin (d : Digit F) (bit : Bool) : IsLin (d.step bit) := by
  cases d with
  | free z o => exact applySeq_lin _
  | fixed b ops =>
    by_cases h : b = bit
    · have : Digit.step (.fixed b ops) bit = applySeq ops := by funext v; simp [Digit.step, h]
      rw [this]; exact applySeq_lin ops
    · have : Digit.step (.fixed b ops) bit = fun _ => fun _ => (0 : F) := by funext v; simp [Digit.step, h]
      rw [this]; exact isLin_zero

theorem runD_lin : ∀ (ds : List (Digit F)) (j : Nat), IsLin (runD ds j)
  | [], j => by
    by_cases h : j = 0
    · have : runD ([] : List (Digit F)) j = fun v => v := by funext v; simp [runD, h]
      rw [this]; exact isLin_id
    · have : runD ([] : List (Digit F)) j = fun _ => fun _ => 0 := by funext v; simp [runD, h]
      rw [this]; exact isLin_zero
  | d :: ds, j => by
    have : runD (d :: ds) j = fun v => runD ds (j / 2) (d.step (j % 2 = 1) v) := rfl
    rw [this]; exact (runD_lin ds (j / 2)).comp (step_lin d _)

theorem foldDigit_lin (d : Digit F) (r : F) : IsLin (foldDigit d r) := by
  intro a b v w
  funext x
  simp only [foldDigit, step_lin d false a b v w, step_lin d true a b v w]
  grind

theorem foldD_lin : ∀ (ds : List (Digit F)) (rs : List F), IsLin (foldD ds rs)
  | [], _ => isLin_id
  | _ :: _, [] => isLin_id
  | d :: ds, r :: rs => by
    have : foldD (d :: ds) (r :: rs) = fun v => foldD ds rs (foldDigit d r v) := rfl
    rw [this]; exact (foldD_lin ds rs).comp (foldDigit_lin d r)

theorem dotRow_lin (row : Nat → F) (a b : F) (v w : Nat → F) :
    dotRow row (fun x => a * v x + b * w x) = a * dotRow row v + b * dotRow row w := by
  simp only [dotRow, lsum_mul_left, ← lsum_add]
  exact lsum_congr _ _ _ fun _ _ => by grind

theorem dotRow_vsum {α : Type} (row : Nat → F) (g : α → Nat → F) :
    ∀ l : List α, dotRow row (vsum l g) = lsum l fun a => dotRow row (g a)
  | [] => by simp only [dotRow, vsum, lsum_nil]; rw [lsum_congr _ (fun _ => (0 : F)) _ fun _ _ => by grind, lsum_zero]
  | a :: l => by
    have e : vsum (a :: l) g = fun x => 1 * g a x + 1 * vsum l g x := by
      funext x; simp only [vsum, lsum_cons]; grind
    rw [e, dotRow_lin, dotRow_vsum row g l, lsum_cons]
    grind

/-! ### Digits -/

theorem runD_append : ∀ (lo hi : List (Digit F)) (i : Nat) (v : Nat → F),
    runD (lo ++ hi) i v = runD hi (i / 2 ^ lo.length) (runD lo (i % 2 ^ lo.length) v)
  | [], hi, i, v => by simp [runD, Nat.mod_one]
  | d :: lo, hi, i, v => by
    simp only [List.cons_append, runD, List.length_cons]
    have e1 : i / 2 / 2 ^ lo.length = i / 2 ^ (lo.length + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    have e2 : i / 2 % 2 ^ lo.length = i % 2 ^ (lo.length + 1) / 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have e3 : i % 2 ^ (lo.length + 1) % 2 = i % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    rw [runD_append lo hi (i / 2) _, e1, e2]
    simp only [e3]

theorem foldD_append : ∀ (lo hi : List (Digit F)) (rs : List F) (v : Nat → F),
    foldD (lo ++ hi) rs v = foldD hi (rs.drop lo.length) (foldD lo (rs.take lo.length) v)
  | [], hi, rs, v => by simp [foldD]
  | d :: lo, hi, [], v => by cases hi <;> simp [foldD]
  | d :: lo, hi, r :: rs, v => by
    simp only [List.cons_append, foldD, List.length_cons, List.drop_succ_cons, List.take_succ_cons]
    exact foldD_append lo hi rs _

theorem foldD_take : ∀ (ds : List (Digit F)) (rs : List F) (v : Nat → F),
    foldD (ds.take rs.length) rs v = foldD ds rs v
  | [], _, _ => by simp [foldD]
  | _ :: _, [], _ => by simp [foldD]
  | d :: ds, r :: rs, v => by
    simp only [List.length_cons, List.take_succ_cons, foldD]
    exact foldD_take ds rs _

/-- **One digit list folds digit by digit.** -/
theorem foldAll_runD (row : Nat → F) : ∀ (rs : List F) (ds : List (Digit F)) (v : Nat → F),
    rs.length ≤ ds.length → ∀ i,
      foldAll rs (fun j => dotRow row (runD ds j v)) i = dotRow row (runD (ds.drop rs.length) i (foldD ds rs v))
  | [], ds, v, _, i => by cases ds <;> rfl
  | r :: rs, [], _, h, _ => by simp at h
  | r :: rs, d :: ds, v, h, i => by
    simp only [foldAll, List.length_cons, List.drop_succ_cons, foldD]
    have hw : foldW r (fun j => dotRow row (runD (d :: ds) j v)) =
        fun j => dotRow row (runD ds j (foldDigit d r v)) := by
      funext j
      have h0 : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
      have h1 : (2 * j + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
      have d0 : 2 * j / 2 = j := Nat.mul_div_cancel_left _ (by decide)
      have d1 : (2 * j + 1) / 2 = j := by omega
      simp only [foldW, runD, h0, h1, d0, d1]
      simp only [show decide ((0 : Nat) = 1) = false from rfl]
      have e : foldDigit d r v = fun x => (1 - r) * d.step false v x + r * d.step true v x := rfl
      rw [e, runD_lin ds j, dotRow_lin]
      grind
    rw [hw]
    exact foldAll_runD row rs ds _ (by simp at h; omega) i

/-- `foldAll` of a sum is the sum of the `foldAll`s. -/
theorem foldAll_lsum {α : Type} (g : α → Nat → F) (l : List α) (rs : List F) (i : Nat) :
    foldAll rs (fun j => lsum l fun a => g a j) i = lsum l fun a => foldAll rs (g a) i := by
  rw [foldAll_eq]
  have : ∀ x, eqIdx rs x * lsum l (fun a => g a (x + 2 ^ rs.length * i)) =
      lsum l fun a => eqIdx rs x * g a (x + 2 ^ rs.length * i) := fun x => lsum_mul_left _ _ _
  rw [lsum_congr _ _ _ fun x _ => this x, lsum_comm]
  exact lsum_congr _ _ _ fun a _ => (foldAll_eq rs (g a) i).symm

/-! ### Blocks and chain terms -/

/-- Indices `low | high << e` for every digit list of `low` and of `high` (`linear_form::ChainBlock`). -/
structure ChainBlock (F : Type) [Lean.Grind.CommRing F] where
  low : List (List (Digit F))
  high : List (List (Digit F))

/-- The low length `e` (`ChainBlock::low_len`). -/
def ChainBlock.lowLen (b : ChainBlock F) : Nat := (b.low.head?.map List.length).getD 0

/-- **The block's weight at `i`**: `ρ · (ops of i's digits) e_0` summed over the subcubes. -/
def blockVal (row : Nat → F) (b : ChainBlock F) (i : Nat) : F :=
  lsum b.low fun lo => lsum b.high fun hi =>
    dotRow row (runD hi (i / 2 ^ b.lowLen) (runD lo (i % 2 ^ b.lowLen) unit0))

/-- **A chain term's weight** (`linear_form::ChainTerm`): the sum over its blocks. -/
def chainVal (row : Nat → F) (bs : List (ChainBlock F)) (i : Nat) : F := lsum bs fun b => blockVal row b i

/-- The block's digit lists have the shape `ChainBlock::digits_ok` checks. -/
def ChainBlock.Ok (b : ChainBlock F) (L : Nat) : Prop :=
  (∀ lo ∈ b.low, lo.length = b.lowLen) ∧ ∀ hi ∈ b.high, hi.length + b.lowLen = L

theorem blockVal_eq (row : Nat → F) (b : ChainBlock F) (L : Nat) (hb : b.Ok L) (i : Nat) :
    blockVal row b i = lsum b.low fun lo => lsum b.high fun hi => dotRow row (runD (lo ++ hi) i unit0) :=
  lsum_congr _ _ _ fun lo hlo => lsum_congr _ _ _ fun hi _ => by rw [runD_append, hb.1 lo hlo]

theorem drop_append_ge {α : Type} : ∀ (lo hi : List α) (n : Nat), lo.length ≤ n →
    (lo ++ hi).drop n = hi.drop (n - lo.length)
  | [], hi, n, _ => by simp
  | _ :: lo, hi, 0, h => by simp at h
  | _ :: lo, hi, n + 1, h => by
    simp only [List.cons_append, List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right]
    exact drop_append_ge lo hi n (by simp at h; omega)

theorem foldD_append_short : ∀ (lo hi : List (Digit F)) (rs : List F) (v : Nat → F),
    rs.length ≤ lo.length → foldD (lo ++ hi) rs v = foldD lo rs v
  | [], hi, [], v, _ => by cases hi <;> rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, hi, [], v, _ => rfl
  | d :: lo, hi, r :: rs, v, h => by
    simp only [List.cons_append, foldD]
    exact foldD_append_short lo hi rs _ (by simp at h; omega)

theorem fold_pair_ge (row : Nat → F) (lo hi : List (Digit F)) (rs : List F) (e : Nat)
    (hlo : lo.length = e) (he : e ≤ rs.length) (hL : rs.length ≤ e + hi.length) (i : Nat) :
    foldAll rs (fun j => dotRow row (runD (lo ++ hi) j unit0)) i =
      dotRow row (runD (hi.drop (rs.length - e)) i
        (foldD (hi.take (rs.length - e)) (rs.drop e) (foldD lo (rs.take e) unit0))) := by
  rw [foldAll_runD row rs (lo ++ hi) unit0 (by simp; omega) i, drop_append_ge lo hi _ (by omega),
    foldD_append, hlo]
  have : rs.length - e = (rs.drop e).length := by simp
  rw [this, foldD_take]

theorem fold_pair_lt (row : Nat → F) (lo hi : List (Digit F)) (rs : List F) (e : Nat)
    (hlo : lo.length = e) (he : rs.length < e) (i : Nat) :
    foldAll rs (fun j => dotRow row (runD (lo ++ hi) j unit0)) i =
      dotRow row (runD hi (i / 2 ^ (e - rs.length))
        (runD (lo.drop rs.length) (i % 2 ^ (e - rs.length)) (foldD (lo.take rs.length) rs unit0))) := by
  rw [foldAll_runD row rs (lo ++ hi) unit0 (by simp; omega) i,
    List.drop_append_of_le_length (by omega), runD_append, List.length_drop, hlo,
    foldD_append_short _ _ _ _ (by omega), foldD_take]

/-- **A block folded by at least its low digits** (`|rs| ≥ e`, the first branch of
`ChainTerm::fold_into`): the low subcubes folded by the first `e` challenges and summed into one
vector, each high subcube's digits folded by the next `|rs| - e`, and the rest of `i`'s digits
applied. -/
theorem foldAll_block_ge (row : Nat → F) (b : ChainBlock F) (L : Nat) (hb : b.Ok L) (rs : List F)
    (he : b.lowLen ≤ rs.length) (hL : rs.length ≤ L) (i : Nat) :
    foldAll rs (blockVal row b) i =
      lsum b.high fun hi => dotRow row (runD (hi.drop (rs.length - b.lowLen)) i
        (foldD (hi.take (rs.length - b.lowLen)) (rs.drop b.lowLen)
          (vsum b.low fun lo => foldD lo (rs.take b.lowLen) unit0))) := by
  have hw : blockVal row b = fun j => lsum b.low fun lo => lsum b.high fun hi =>
      dotRow row (runD (lo ++ hi) j unit0) := funext (blockVal_eq row b L hb)
  rw [hw, foldAll_lsum]
  have step : ∀ lo ∈ b.low, foldAll rs (fun j => lsum b.high fun hi => dotRow row (runD (lo ++ hi) j unit0)) i =
      lsum b.high fun hi => dotRow row (runD (hi.drop (rs.length - b.lowLen)) i
        (foldD (hi.take (rs.length - b.lowLen)) (rs.drop b.lowLen) (foldD lo (rs.take b.lowLen) unit0))) := by
    intro lo hlo
    rw [foldAll_lsum]
    exact lsum_congr _ _ _ fun hi hhi =>
      fold_pair_ge row lo hi rs b.lowLen (hb.1 lo hlo) he (by have := hb.2 hi hhi; omega) i
  rw [lsum_congr _ _ _ step, lsum_comm]
  refine lsum_congr _ _ _ fun hi _ => ?_
  rw [(foldD_lin _ _).map_vsum, (runD_lin _ _).map_vsum, dotRow_vsum]

/-- **A block folded by fewer challenges than its low digits** (`|rs| < e`, the second branch of
`ChainTerm::fold_into`): each low subcube folded by `rs` and expanded over its remaining low
digits at `i mod 2^(e - |rs|)`, summed, and every high subcube expanded at `i / 2^(e - |rs|)`. -/
theorem foldAll_block_lt (row : Nat → F) (b : ChainBlock F) (L : Nat) (hb : b.Ok L) (rs : List F)
    (he : rs.length < b.lowLen) (i : Nat) :
    foldAll rs (blockVal row b) i =
      lsum b.high fun hi => dotRow row (runD hi (i / 2 ^ (b.lowLen - rs.length))
        (vsum b.low fun lo => runD (lo.drop rs.length) (i % 2 ^ (b.lowLen - rs.length))
          (foldD (lo.take rs.length) rs unit0))) := by
  have hw : blockVal row b = fun j => lsum b.low fun lo => lsum b.high fun hi =>
      dotRow row (runD (lo ++ hi) j unit0) := funext (blockVal_eq row b L hb)
  rw [hw, foldAll_lsum]
  have step : ∀ lo ∈ b.low, foldAll rs (fun j => lsum b.high fun hi => dotRow row (runD (lo ++ hi) j unit0)) i =
      lsum b.high fun hi => dotRow row (runD hi (i / 2 ^ (b.lowLen - rs.length))
        (runD (lo.drop rs.length) (i % 2 ^ (b.lowLen - rs.length)) (foldD (lo.take rs.length) rs unit0))) := by
    intro lo hlo
    rw [foldAll_lsum]
    exact lsum_congr _ _ _ fun hi _ => fold_pair_lt row lo hi rs b.lowLen (hb.1 lo hlo) he i
  rw [lsum_congr _ _ _ step, lsum_comm]
  refine lsum_congr _ _ _ fun hi _ => ?_
  rw [(runD_lin _ _).map_vsum, dotRow_vsum]

/-- **A chain term folds block by block.** -/
theorem foldAll_chain (row : Nat → F) (bs : List (ChainBlock F)) (rs : List F) (i : Nat) :
    foldAll rs (chainVal row bs) i = lsum bs fun b => foldAll rs (blockVal row b) i :=
  foldAll_lsum _ bs rs i

end generic

end Dsig.Sidecar.SuccinctChain

import Dsig.Sidecar.Succinct
import Dsig.Sidecar.ParityLink

/-!
# `Dsig.Sidecar.SuccinctChain` — the parity link's weights, folded in closed form

The parity link (`Dsig.Sidecar.ParityLink`) asks the sidecar's opening for one linear claim
`⟨W, V_D⟩ = u` whose weight at the committed slot of position `p` is `Σ_c γ_c lift β_0 βs p c`.
`linear_form.rs` keeps `W` as a `ChainTerm`: a row `ρ` (128 entries) and blocks of digit lists,
and `W(i) = ρ · (ops of i's digits, lowest digit first) e_0`, summed over the subcubes holding
`i`. This module states that representation over any commutative ring `F` and proves the two facts
the prover and verifier rely on: the fold the verifier computes, and that `chain_term`'s blocks
weigh each committed slot by the lift.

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

## The weights are the lift (`parity_link::chain_term`)

For the ops of `chain_term` (`liftOp`: `shiftOp d` for position digits `d < 7`, `mulOp` of
`β_{d-6}`, the 0/1 matrix of multiplication in the binary field, for `d ≥ 7`) and the row
`liftRow`, `ρ_a = Σ_c γ_c [bit c of β_0 z^a]`:

* `pos_weight`: `ρ` times the ops of position `p`'s `7 + k` digits applied to `e_0` is
  `Σ_c γ_c lift β_0 βs p c` (`ParityLink.BitRep.lift`, cast to `F`): the shifts build
  `e_{p mod 128}` and the multiplications are `chainLow`'s.
* `dyadic` is `parity_link::dyadic`'s loop; `dyadic_cover`: its aligned pieces cover `[a, b)`
  once.
* `chainBlock` is `chain_term`'s block for one region of `InputLayout` (`Succinct.Region`: slots
  `lo .. lo + 2^e` of the copies `c0 .. c0 + 2^m`, copy `c0 + c` at `base + x + 2^e c`; only the
  `n` committed copies are in `V_D`): `cubeDigits` subcubes of the region's linked slots on the
  low digits, and one high digit list (`regionHigh`): the `m` copy digits, all free, then the
  region's index fixed (`regionDigits`), with the ops of `c0`'s digits `m .. lc` prefixed to the
  first index digit and the ops of `lo`'s digits `e .. lb` to the whole list (`prefixD`). A
  region without linked slots gets no low subcubes, so its block weighs `0`, as the Rust's
  skipped region does.
* `chainBlock_weight`: the block weighs the committed slot of copy `c0 + c`'s slot `lo + u` by
  `Σ_c' γ_c' lift β_0 βs (2^lb (c0 + c) + lo + u) c'` when `ls ≤ lo + u < le`, and by `0`
  otherwise; `chainBlock_outside`: it weighs every slot outside its region by `0`.

The hypotheses of `chainBlock_weight` are the layout's shape, which `Succinct.regions_ok` gives
for every region of `InputLayout::new` and `ParityShape::new` establishes: the positions have
`lb + lc = 7 + k` digits, the region is aligned inside a block (`lo % 2^e = 0`,
`lo + 2^e ≤ 2^lb`), among the copies (`c0 % 2^m = 0`, `c0 + 2^m ≤ n ≤ 2^lc`) and in the committed
vector (`base % 2^(e + m) = 0`, `base < 2^L`, `e + m < L`).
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


def ChainBlock.digitsOk (b : ChainBlock F) (L : Nat) : Bool :=
  b.low.all (fun lo => decide (lo.length = b.lowLen)) &&
  b.high.all (fun hi => decide (hi.length + b.lowLen = L))

theorem ChainBlock.ok_of_digits {b : ChainBlock F} {L : Nat} (h : b.digitsOk L = true) : b.Ok L := by
  simpa only [ChainBlock.digitsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ChainBlock.Ok] using h

/-- Select the low or high fold only after validating the digit lengths. -/
theorem foldAll_checked (row : Nat → F) (b : ChainBlock F) (L : Nat) (h : b.digitsOk L = true)
    (rs : List F) (hL : rs.length ≤ L) (i : Nat) :
    foldAll rs (blockVal row b) i =
      if b.lowLen ≤ rs.length then
        lsum b.high fun hi => dotRow row (runD (hi.drop (rs.length - b.lowLen)) i
          (foldD (hi.take (rs.length - b.lowLen)) (rs.drop b.lowLen)
            (vsum b.low fun lo => foldD lo (rs.take b.lowLen) unit0)))
      else
        lsum b.high fun hi => dotRow row (runD hi (i / 2 ^ (b.lowLen - rs.length))
          (vsum b.low fun lo => runD (lo.drop rs.length) (i % 2 ^ (b.lowLen - rs.length))
            (foldD (lo.take rs.length) rs unit0))) := by
  split
  · exact foldAll_block_ge row b L (ChainBlock.ok_of_digits h) rs (by assumption) hL i
  · exact foldAll_block_lt row b L (ChainBlock.ok_of_digits h) rs (by omega) i

end generic


/-! ## Ops on bits -/

section bitops

variable {F : Type} [Lean.Grind.CommRing F]

theorem applySeq_append : ∀ (a b : List (LinOp F)) (v : Nat → F), applySeq (a ++ b) v = applySeq b (applySeq a v)
  | [], _, _ => rfl
  | o :: a, b, v => applySeq_append a b (o.app v)

theorem dotRow_zero (row : Nat → F) : dotRow row (fun _ => 0) = 0 := by
  simp only [dotRow]
  rw [lsum_congr _ (fun _ => (0 : F)) _ fun _ _ => by grind, lsum_zero]

/-- The ops `op (s + t)` of the set bits `t < n` of `x`, lowest first. -/
def bitOps (op : Nat → LinOp F) : Nat → Nat → Nat → List (LinOp F)
  | _, 0, _ => []
  | s, n + 1, x => (if x % 2 = 1 then [op s] else []) ++ bitOps op (s + 1) n (x / 2)

theorem bitOps_add (op : Nat → LinOp F) : ∀ (s n m x : Nat),
    bitOps op s (n + m) x = bitOps op s n x ++ bitOps op (s + n) m (x / 2 ^ n)
  | s, 0, m, x => by simp [bitOps]
  | s, n + 1, m, x => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [bitOps, List.append_assoc]
    rw [bitOps_add op (s + 1) n m (x / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ',
      show s + 1 + n = s + (n + 1) by omega]

theorem bitOps_mod (op : Nat → LinOp F) : ∀ (s n x : Nat), bitOps op s n x = bitOps op s n (x % 2 ^ n)
  | _, 0, _ => rfl
  | s, n + 1, x => by
    have e3 : x % 2 ^ (n + 1) % 2 = x % 2 := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    have e2 : x % 2 ^ (n + 1) / 2 = x / 2 % 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    simp only [bitOps, e3, e2]
    rw [← bitOps_mod op (s + 1) n (x / 2)]

theorem bitOps_shift (op : Nat → LinOp F) (k : Nat) : ∀ (s n x : Nat),
    bitOps (fun t => op (t + k)) s n x = bitOps op (s + k) n x
  | _, 0, _ => rfl
  | s, n + 1, x => by
    simp only [bitOps]
    rw [bitOps_shift op k (s + 1) n (x / 2), show s + 1 + k = s + k + 1 by omega]

/-- `e_y`. -/
def eV (y : Nat) : Nat → F := fun a => if a = y then 1 else 0

/-- `v'[a + 2^d] = v[a]` (`LiftOp::Shift`). -/
def shiftOp (d : Nat) : LinOp F where
  app v a := if 2 ^ d ≤ a ∧ a < 128 then v (a - 2 ^ d) else 0
  lin := by intro a b v w; funext x; simp only; split <;> grind

theorem shift_eV (d y : Nat) (h : y + 2 ^ d < 128) :
    (shiftOp (F := F) d).app (eV y) = eV (y + 2 ^ d) := by
  funext a
  simp only [shiftOp, eV]
  by_cases h1 : a = y + 2 ^ d
  · subst h1
    simp only [show 2 ^ d ≤ y + 2 ^ d by omega, h, and_self, ↓reduceIte, show y + 2 ^ d - 2 ^ d = y by omega]
  · by_cases h2 : 2 ^ d ≤ a ∧ a < 128
    · simp only [h2, and_self, ↓reduceIte, h1, show a - 2 ^ d ≠ y by omega]
    · simp only [h2, ↓reduceIte, h1]

end bitops

/-! ## The weights are the lift -/

section lift

open Dsig.Sidecar.ParityLink (BitRep fsum unit)

attribute [local instance] Lean.Grind.Semiring.natCast

variable {F : Type} [Lean.Grind.CommRing F] {G : Type} [Lean.Grind.Field G] (R : BitRep G)

/-- The integer vector `v` in `F`. -/
def castV (v : Nat → Nat) : Nat → F := fun a => (v a : F)

theorem castV_unit (y : Nat) : castV (F := F) (unit y) = eV y := by
  funext a
  simp only [castV, unit, eV]
  split
  · exact Lean.Grind.Semiring.natCast_one
  · exact Lean.Grind.Semiring.natCast_zero

theorem natCast_fsum (f : Nat → Nat) : ∀ n, ((fsum n f : Nat) : F) = lsum (List.range n) fun i => (f i : F)
  | 0 => by simp only [fsum, List.range_zero, lsum_nil]; exact Lean.Grind.Semiring.natCast_zero
  | n + 1 => by
    simp only [fsum]
    rw [Lean.Grind.Semiring.natCast_add, natCast_fsum f n, lsum_range_succ]

/-- The 0/1 matrix of multiplication by `g`, over `F` (`LiftOp::Mul`): column `a` holds the bits of
`g z^a`. -/
def mulOp (g : G) : LinOp F where
  app v c := lsum (List.range 128) fun a => ((R.mat g c a : Nat) : F) * v a
  lin := by
    intro a b v w; funext c; simp only
    rw [lsum_mul_left, lsum_mul_left, ← lsum_add]
    exact lsum_congr _ _ _ fun _ _ => by grind

theorem mulOp_castV (g : G) (v : Nat → Nat) : (mulOp (F := F) R g).app (castV v) = castV (R.liftVec g v) := by
  funext c
  simp only [mulOp, castV, BitRep.liftVec]
  rw [natCast_fsum]
  exact lsum_congr _ _ _ fun a _ => (Lean.Grind.Semiring.natCast_mul _ _).symm

/-- `parity_link::chain_term`'s op at position digit `d`: `Shift d` below 7, else multiplication
by `β_{d-6}` (`βs[d-7]`, `βs` the challenges after `β_0`). -/
def liftOp (βs : List G) (d : Nat) : LinOp F := if d < 7 then shiftOp d else mulOp R (βs.getD (d - 7) 0)

/-- `ρ_a = Σ_c γ_c [bit c of β_0 z^a]` (`chain_term`'s row). -/
def liftRow (β0 : G) (γ : Nat → F) : Nat → F :=
  fun a => lsum (List.range 128) fun c => γ c * ((R.mat β0 c a : Nat) : F)

/-- The low seven position digits build `e_ℓ` from `e_0` by shifts. -/
theorem low_bits_eV (βs : List G) : ∀ (T s x y : Nat), s + T ≤ 7 → y < 2 ^ s →
    applySeq (bitOps (liftOp (F := F) R βs) s T x) (eV y) = eV (y + 2 ^ s * (x % 2 ^ T))
  | 0, s, x, y, _, _ => by simp [bitOps, applySeq, Nat.mod_one]
  | T + 1, s, x, y, h, hy => by
    simp only [bitOps, applySeq_append]
    have hs : s < 7 := by omega
    have hop : liftOp (F := F) R βs s = shiftOp s := by simp [liftOp, hs]
    have h2 : 2 ^ (s + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [Nat.pow_succ]
    have step : applySeq (if x % 2 = 1 then [liftOp (F := F) R βs s] else []) (eV y) =
        eV (y + 2 ^ s * (x % 2)) := by
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [h0, applySeq]
      · simp only [h1, ↓reduceIte, applySeq, hop]
        rw [shift_eV s y (by rw [hp1] at h2; simp at h2; omega), Nat.mul_one]
    have hy' : y + 2 ^ s * (x % 2) < 2 ^ (s + 1) := by
      have : x % 2 ≤ 1 := by omega
      have := Nat.mul_le_mul_left (2 ^ s) this
      omega
    rw [step, low_bits_eV βs T (s + 1) (x / 2) _ (by omega) hy']
    congr 1
    rw [hp1, Nat.pow_succ', Nat.mod_mul]
    grind

/-- The position digits from 7 on apply the multiplications of `chainLow`. -/
theorem high_bits (βs : List G) : ∀ (n t j : Nat) (v : Nat → Nat), t + n = βs.length → j < 2 ^ n →
    applySeq (bitOps (liftOp (F := F) R βs) (7 + t) n j) (castV v) = castV (R.chainLow (βs.drop t) j v)
  | 0, t, j, v, ht, hj => by
    have : j = 0 := by simpa using hj
    subst this
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | n + 1, t, j, v, ht, hj => by
    have htl : t < βs.length := by omega
    rw [List.drop_eq_getElem_cons htl]
    simp only [bitOps, applySeq_append, BitRep.chainLow]
    have hop : liftOp (F := F) R βs (7 + t) = mulOp R βs[t] := by
      simp only [liftOp, show ¬ 7 + t < 7 by omega, ↓reduceIte, show 7 + t - 7 = t by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some]
    have hj2 : j / 2 < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp only [h0, Nat.zero_ne_one, ↓reduceIte, applySeq]
      rw [show 7 + t + 1 = 7 + (t + 1) by omega]
      exact high_bits βs n (t + 1) (j / 2) v (by omega) hj2
    · simp only [h1, ↓reduceIte, applySeq, hop, mulOp_castV]
      rw [show 7 + t + 1 = 7 + (t + 1) by omega]
      exact high_bits βs n (t + 1) (j / 2) _ (by omega) hj2

/-- **The ops of a position's digits give the lift**: the row times the ops of `p`'s `7 + k`
digits applied to `e_0` is `Σ_c γ_c lift β_0 βs p c`. -/
theorem pos_weight (β0 : G) (βs : List G) (γ : Nat → F) (p : Nat) (hp : p < 2 ^ (7 + βs.length)) :
    dotRow (liftRow R β0 γ) (applySeq (bitOps (liftOp R βs) 0 (7 + βs.length) p) unit0) =
      lsum (List.range 128) fun c => γ c * ((R.lift β0 βs p c : Nat) : F) := by
  rw [bitOps_add, applySeq_append]
  have h1 : applySeq (bitOps (liftOp (F := F) R βs) 0 7 p) unit0 = eV (p % 128) := by
    rw [show (unit0 : Nat → F) = eV 0 from rfl]
    have := low_bits_eV (F := F) R βs 7 0 p 0 (by decide) (by decide)
    simpa using this
  have hj : p / 2 ^ 7 < 2 ^ βs.length := by
    rw [Nat.pow_add] at hp
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 7)).2 (by rw [Nat.mul_comm]; exact hp)
  rw [h1, show (0 : Nat) + 7 = 7 + 0 from rfl, ← castV_unit,
    high_bits R βs βs.length 0 (p / 2 ^ 7) _ (by omega) hj, List.drop_zero]
  simp only [dotRow, liftRow, castV, BitRep.lift, show (2 : Nat) ^ 7 = 128 from rfl]
  rw [lsum_congr _ _ _ fun a _ => lsum_mul_right _ _ _, lsum_comm]
  refine lsum_congr _ _ _ fun c _ => ?_
  simp only [BitRep.liftVec]
  rw [natCast_fsum, lsum_mul_left]
  exact lsum_congr _ _ _ fun a _ => by rw [Lean.Grind.Semiring.natCast_mul]; grind

/-! ### The digit lists of `chain_term` -/

/-- The digits of the subcube `val .. val + 2^f` over `bits` digits, `op t` at digit `t`
(`parity_link::cube_digits`). -/
def cubeDigits (val f bits : Nat) (op : Nat → LinOp F) : List (Digit F) :=
  (List.range bits).map fun t =>
    if t < f then .free [] [op t] else if val / 2 ^ t % 2 = 1 then .fixed true [op t] else .fixed false []

theorem cubeDigits_length (val f bits : Nat) (op : Nat → LinOp F) : (cubeDigits val f bits op).length = bits := by
  simp [cubeDigits]

theorem cubeDigits_succ (val f bits : Nat) (op : Nat → LinOp F) :
    cubeDigits val f (bits + 1) op =
      (if 0 < f then .free [] [op 0] else if val % 2 = 1 then .fixed true [op 0] else .fixed false []) ::
        cubeDigits (val / 2) (f - 1) bits (fun t => op (t + 1)) := by
  simp only [cubeDigits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro t _
    have e1 : (t + 1 < f) ↔ (t < f - 1) := by omega
    have e2 : val / 2 ^ (t + 1) = val / 2 / 2 ^ t := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    simp only [Function.comp, Nat.succ_eq_add_one, e1, e2]

theorem runD_zero (ds : List (Digit F)) (j : Nat) : runD ds j (fun _ => 0) = fun _ => 0 := (runD_lin ds j).zero

/-- **A subcube's digits**: index `x` is in the subcube when its digits from `f` on are `val`'s,
and then its digits' ops are applied. -/
theorem runD_cube : ∀ (bits val f x : Nat) (op : Nat → LinOp F) (v : Nat → F), f ≤ bits → val < 2 ^ bits →
    x < 2 ^ bits →
    runD (cubeDigits val f bits op) x v = if x / 2 ^ f = val / 2 ^ f then applySeq (bitOps op 0 bits x) v else fun _ => 0
  | 0, val, f, x, op, v, hf, hv, hx => by
    have h1 : val = 0 := by simpa using hv
    have h2 : x = 0 := by simpa using hx
    have h3 : f = 0 := by omega
    subst h1 h2 h3
    simp [cubeDigits, runD, bitOps, applySeq]
  | bits + 1, val, f, x, op, v, hf, hv, hx => by
    rw [cubeDigits_succ]
    have hv2 : val / 2 < 2 ^ bits := by rw [Nat.pow_succ] at hv; omega
    have hx2 : x / 2 < 2 ^ bits := by rw [Nat.pow_succ] at hx; omega
    have ih := fun w => runD_cube bits (val / 2) (f - 1) (x / 2) (fun t => op (t + 1)) w (by omega) hv2 hx2
    have hb : bitOps op 0 (bits + 1) x =
        (if x % 2 = 1 then [op 0] else []) ++ bitOps (fun t => op (t + 1)) 0 bits (x / 2) := by
      rw [bitOps_shift]; rfl
    rw [hb, applySeq_append]
    simp only [runD]
    rw [ih]
    by_cases hf0 : 0 < f
    · simp only [hf0, ↓reduceIte, Digit.step]
      have e : x / 2 / 2 ^ (f - 1) = x / 2 ^ f ∧ val / 2 / 2 ^ (f - 1) = val / 2 ^ f := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.succ_eq_add_one,
          Nat.sub_add_cancel hf0]
        exact ⟨rfl, rfl⟩
      rw [e.1, e.2]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    · have hf0' : f = 0 := by omega
      subst hf0'
      have hxv : x = val ↔ x % 2 = val % 2 ∧ x / 2 = val / 2 := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.pow_zero, Nat.div_one, Nat.zero_sub]
      rcases Nat.mod_two_eq_zero_or_one val with hv' | hv' <;>
        rcases Nat.mod_two_eq_zero_or_one x with hx' | hx' <;>
        by_cases hq : x / 2 = val / 2 <;>
        simp [hv', hx', hq, hxv, Digit.step, applySeq,
          (applySeq_lin (bitOps (fun t => op (t + 1)) 0 bits (val / 2))).zero]

/-- Digits that hold only the bits of `q` (`chain_term`'s region index). -/
def regionDigits (m q : Nat) : List (Digit F) := (List.range m).map fun t => .fixed (q / 2 ^ t % 2 = 1) []

theorem runD_region : ∀ (m q j : Nat) (v : Nat → F), q < 2 ^ m →
    runD (regionDigits m q) j v = if j = q then v else fun _ => 0
  | 0, q, j, v, hq => by
    have : q = 0 := by simpa using hq
    subst this; rfl
  | m + 1, q, j, v, hq => by
    have hs : regionDigits (F := F) (m + 1) q = .fixed (q % 2 = 1) [] :: regionDigits m (q / 2) := by
      simp only [regionDigits, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro t _
        simp only [Function.comp, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    have hq2 : q / 2 < 2 ^ m := by rw [Nat.pow_succ] at hq; omega
    rw [hs]
    simp only [runD, Digit.step]
    have hjq : j = q ↔ j % 2 = q % 2 ∧ j / 2 = q / 2 := by omega
    by_cases hb : decide (q % 2 = 1) = decide (j % 2 = 1)
    · simp only [hb, ↓reduceIte, applySeq]
      rw [runD_region m (q / 2) (j / 2) v hq2]
      have : j % 2 = q % 2 := by
        rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;>
          simp [h, h'] at hb ⊢
      by_cases h : j / 2 = q / 2 <;> simp [h, hjq, this]
    · simp only [hb, ↓reduceIte, runD_zero]
      have : ¬ j % 2 = q % 2 := fun h => hb (by rw [h])
      simp [hjq, this]

/-- Prefix the ops of the first digit by `mid` (`chain_term`'s `prefix`). -/
def prefixD (mid : List (LinOp F)) : List (Digit F) → List (Digit F)
  | [] => []
  | .free z o :: ds => .free (mid ++ z) (mid ++ o) :: ds
  | .fixed b ops :: ds => .fixed b (mid ++ ops) :: ds

theorem runD_prefix (mid : List (LinOp F)) (d : Digit F) (ds : List (Digit F)) (j : Nat) (v : Nat → F) :
    runD (prefixD mid (d :: ds)) j v = runD (d :: ds) j (applySeq mid v) := by
  cases d with
  | free z o =>
    simp only [prefixD, runD, Digit.step]
    split <;> rw [applySeq_append]
  | fixed b ops =>
    simp only [prefixD, runD, Digit.step]
    split <;> simp [applySeq_append]

/-! ### Aligned pieces of an interval (`parity_link::dyadic`) -/

/-- Trailing zeros. -/
def tz (a : Nat) : Nat := if a ≠ 0 ∧ a % 2 = 0 then tz (a / 2) + 1 else 0
termination_by a
decreasing_by omega

/-- The largest `f ≤ f0` with `a + 2^f ≤ b` (or `0`). -/
def down (a b : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => if a + 2 ^ (f + 1) ≤ b then f + 1 else down a b f

/-- `dyadic`'s loop, with fuel. -/
def dyadicGo (b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, a =>
    if a < b then (a, down a b (if a = 0 then 63 else tz a)) :: dyadicGo b fuel (a + 2 ^ down a b (if a = 0 then 63 else tz a))
    else []

/-- Aligned blocks `(start, free bits)` covering `[a, b)`. -/
def dyadic (a b : Nat) : List (Nat × Nat) := dyadicGo b (b - a) a

theorem tz_dvd : ∀ a, 2 ^ tz a ∣ a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [tz]
    split
    · rename_i h
      have := ih (a / 2) (by omega)
      obtain ⟨k, hk⟩ := this
      refine ⟨k, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc, ← hk]
      omega
    · exact Nat.one_dvd a

theorem down_le (a b : Nat) : ∀ f, down a b f ≤ f
  | 0 => Nat.le_refl _
  | f + 1 => by
    simp only [down]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (down_le a b f)

theorem down_fits (a b : Nat) (h : a < b) : ∀ f, a + 2 ^ down a b f ≤ b
  | 0 => by simp [down]; omega
  | f + 1 => by
    simp only [down]
    split
    · assumption
    · exact down_fits a b h f

theorem piece_aligned (a b : Nat) : a % 2 ^ down a b (if a = 0 then 63 else tz a) = 0 := by
  by_cases h : a = 0
  · subst h; simp
  · simp only [h, ↓reduceIte]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (down_le a b _)) (tz_dvd a))

theorem mem_dyadicGo (b : Nat) : ∀ (fuel a : Nat) (pc : Nat × Nat), pc ∈ dyadicGo b fuel a →
    pc.1 % 2 ^ pc.2 = 0 ∧ pc.1 + 2 ^ pc.2 ≤ b ∧ a ≤ pc.1
  | 0, _, _, h => by simp [dyadicGo] at h
  | fuel + 1, a, pc, h => by
    simp only [dyadicGo] at h
    split at h
    · rename_i hab
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨piece_aligned a b, down_fits a b hab _, Nat.le_refl _⟩
      · obtain ⟨h1, h2, h3⟩ := mem_dyadicGo b fuel _ pc h
        exact ⟨h1, h2, Nat.le_trans (Nat.le_add_right _ _) h3⟩
    · simp at h

/-- In an aligned piece: `x / 2^f = a / 2^f` exactly when `a ≤ x < a + 2^f`. -/
theorem div_eq_iff_mem (a f x : Nat) (ha : a % 2 ^ f = 0) :
    x / 2 ^ f = a / 2 ^ f ↔ a ≤ x ∧ x < a + 2 ^ f := by
  obtain ⟨q, rfl⟩ : ∃ q, a = 2 ^ f * q := ⟨a / 2 ^ f, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)).symm⟩
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos f)]
  have hp := Nat.two_pow_pos f
  constructor
  · intro h
    have h1 := Nat.div_mul_le_self x (2 ^ f)
    have h2 := Nat.lt_mul_div_succ x hp
    rw [h] at h1 h2
    rw [Nat.mul_comm] at h1
    rw [Nat.mul_succ] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1) (by rw [Nat.succ_mul, Nat.mul_comm]; exact h2)

/-- **The pieces cover `[a, b)` once.** -/
theorem dyadicGo_cover (b x : Nat) : ∀ (fuel a : Nat), b - a ≤ fuel →
    lsum (dyadicGo b fuel a) (fun pc => if x / 2 ^ pc.2 = pc.1 / 2 ^ pc.2 then (1 : F) else 0) =
      if a ≤ x ∧ x < b then 1 else 0
  | 0, a, h => by
    simp only [dyadicGo, lsum_nil]
    split
    · omega
    · rfl
  | fuel + 1, a, h => by
    simp only [dyadicGo]
    split
    · rename_i hab
      have hf := down_fits a b hab (if a = 0 then 63 else tz a)
      have hp := Nat.two_pow_pos (down a b (if a = 0 then 63 else tz a))
      rw [lsum_cons, dyadicGo_cover b x fuel _ (by omega)]
      simp only
      have hiff := div_eq_iff_mem a _ x (piece_aligned a b)
      by_cases h1 : x / 2 ^ down a b (if a = 0 then 63 else tz a) = a / 2 ^ down a b (if a = 0 then 63 else tz a)
      · have h1' := hiff.1 h1
        have h2 : ¬ (a + 2 ^ down a b (if a = 0 then 63 else tz a) ≤ x ∧ x < b) := by omega
        have h3 : a ≤ x ∧ x < b := by omega
        simp only [h1, h3, ↓reduceIte]
        grind
      · have h1' := mt hiff.2 h1
        by_cases h2 : a + 2 ^ down a b (if a = 0 then 63 else tz a) ≤ x ∧ x < b
        · have h3 : a ≤ x ∧ x < b := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          grind
        · have h3 : ¬ (a ≤ x ∧ x < b) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          grind
    · simp only [lsum_nil]
      split
      · omega
      · rfl

theorem dyadic_cover (a b x : Nat) :
    lsum (dyadic a b) (fun pc => if x / 2 ^ pc.2 = pc.1 / 2 ^ pc.2 then (1 : F) else 0) =
      if a ≤ x ∧ x < b then 1 else 0 :=
  dyadicGo_cover b x (b - a) a (Nat.le_refl _)

theorem mem_dyadic (a b : Nat) (pc : Nat × Nat) (h : pc ∈ dyadic a b) :
    pc.1 % 2 ^ pc.2 = 0 ∧ pc.1 + 2 ^ pc.2 ≤ b :=
  let ⟨h1, h2, _⟩ := mem_dyadicGo b (b - a) a pc h
  ⟨h1, h2⟩

theorem dyadic_ne_nil (a b : Nat) (h : a < b) : dyadic a b ≠ [] := by
  simp only [dyadic]
  obtain ⟨f, hf⟩ : ∃ f, b - a = f + 1 := ⟨b - a - 1, by omega⟩
  rw [hf]
  simp [dyadicGo, h]

/-! ### `chain_term`'s block of one region -/

/-- The high digits of region `r`'s block: the `m` copy digits of the group `c0 .. c0 + 2^m` (all
free, ops `liftOp (lb + t)`), then the region's index fixed, the ops of `c0`'s digits `m .. lc`
prefixed to the first index digit, and the ops of `lo`'s digits `e .. lb` prefixed to the whole
list. -/
def regionHigh (βs : List G) (L lb lc : Nat) (r : Region) : List (Digit F) :=
  prefixD (bitOps (liftOp R βs) r.e (lb - r.e) (r.lo / 2 ^ r.e))
    (cubeDigits 0 r.m r.m (fun t => liftOp R βs (t + lb)) ++
      prefixD (bitOps (fun t => liftOp R βs (t + lb)) r.m (lc - r.m) (r.c0 / 2 ^ r.m))
        (regionDigits (L - (r.e + r.m)) (r.base / 2 ^ (r.e + r.m))))

/-- **The block of one input region** (`parity_link::chain_term`): region `r`
(`Succinct.Region`, `InputLayout`'s) holds slots `lo .. lo + 2^e` of the copies `c0 .. c0 + 2^m`,
copy `c0 + c`'s slot `lo + u` at `base + u + 2^e c`, in `2^L` committed slots; copy `c` sits at
position `2^lb c`, `lc` copy bits, linked slots `ls .. le`. The low subcubes cover the region's
linked slots; the one high digit list is `regionHigh`. The ops apply in the order of the digits of
the position `2^lb (c0 + c) + lo + u`, lowest first: `u`'s, `lo`'s, `c`'s, `c0`'s. -/
def chainBlock (βs : List G) (L lb lc ls le : Nat) (r : Region) : ChainBlock F where
  low := (dyadic (max ls r.lo - r.lo) (min le (r.lo + 2 ^ r.e) - r.lo)).map fun pc =>
    cubeDigits pc.1 pc.2 r.e (liftOp R βs)
  high := [regionHigh R βs L lb lc r]

theorem lsum_ite_one {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (X : F) :
    lsum l (fun a => if P a then X else 0) = lsum l (fun a => if P a then (1 : F) else 0) * X := by
  rw [lsum_mul_right]
  exact lsum_congr _ _ _ fun a _ => by split <;> grind

/-- **The high digits at an index of the region**: at `c + 2^m Q` (`c < 2^m`, `Q` the region's
index) they apply the ops of `lo`'s digits, then of `c`'s, then of `c0`'s; at any other index above
the copy digits they give `0`. -/
theorem runD_regionHigh (βs : List G) (L lb lc : Nat) (r : Region) (c j : Nat) (v : Nat → F)
    (hbL : r.base < 2 ^ L) (hL : r.e + r.m < L) (hc : c < 2 ^ r.m) :
    runD (regionHigh R βs L lb lc r) (c + 2 ^ r.m * j) v =
      if j = r.base / 2 ^ (r.e + r.m) then
        applySeq (bitOps (fun t => liftOp R βs (t + lb)) r.m (lc - r.m) (r.c0 / 2 ^ r.m))
          (applySeq (bitOps (fun t => liftOp R βs (t + lb)) 0 r.m c)
            (applySeq (bitOps (liftOp R βs) r.e (lb - r.e) (r.lo / 2 ^ r.e)) v))
      else fun _ => 0 := by
  have hQL : r.base / 2 ^ (r.e + r.m) < 2 ^ (L - (r.e + r.m)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hL)]; exact hbL
  have hidx : regionDigits (F := F) (L - (r.e + r.m)) (r.base / 2 ^ (r.e + r.m)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [regionDigits] at this
    omega
  obtain ⟨d', ds', hd'⟩ := List.exists_cons_of_ne_nil hidx
  have hne : cubeDigits (F := F) 0 r.m r.m (fun t => liftOp R βs (t + lb)) ++
      prefixD (bitOps (fun t => liftOp R βs (t + lb)) r.m (lc - r.m) (r.c0 / 2 ^ r.m))
        (regionDigits (L - (r.e + r.m)) (r.base / 2 ^ (r.e + r.m))) ≠ [] := by
    rw [hd']
    cases d' <;> simp [prefixD]
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hne
  have hm : (c + 2 ^ r.m * j) % 2 ^ r.m = c := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hdv : (c + 2 ^ r.m * j) / 2 ^ r.m = j := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.zero_add]
  unfold regionHigh
  rw [hd, runD_prefix, ← hd, runD_append, cubeDigits_length, hm, hdv,
    runD_cube r.m 0 r.m c _ _ (Nat.le_refl _) (Nat.two_pow_pos _) hc, Nat.div_eq_of_lt hc, Nat.zero_div]
  simp only [↓reduceIte]
  rw [hd', runD_prefix, ← hd', runD_region _ _ _ _ hQL]

/-- **`chain_term` weighs every slot of its region by the lift.** At the committed slot
`base + u + 2^e c` of copy `c0 + c`'s slot `lo + u` (`c < 2^m`), the block weighs
`Σ_c' γ_c' lift β_0 βs p c'` with `p = 2^lb (c0 + c) + lo + u` when `ls ≤ lo + u < le`, and `0`
otherwise. The hypotheses are the region's shape, which `Succinct.regions_ok` gives for every
region of `InputLayout::new` (with `n ≤ 2^lc`, `ParityShape::new`), and the position's width
`lb + lc = 7 + k` (`ParityShape::new`). -/
theorem chainBlock_weight (β0 : G) (βs : List G) (γ : Nat → F) (L lb lc ls le : Nat) (r : Region) (u c : Nat)
    (hk : lb + lc = 7 + βs.length) (he : r.e ≤ lb) (hlo : r.lo % 2 ^ r.e = 0) (hlob : r.lo + 2 ^ r.e ≤ 2 ^ lb)
    (hm : r.m ≤ lc) (hc0 : r.c0 % 2 ^ r.m = 0) (hc0n : r.c0 + 2 ^ r.m ≤ 2 ^ lc)
    (hbase : r.base % 2 ^ (r.e + r.m) = 0) (hbL : r.base < 2 ^ L) (hL : r.e + r.m < L)
    (hu : u < 2 ^ r.e) (hc : c < 2 ^ r.m) :
    blockVal (liftRow R β0 γ) (chainBlock R βs L lb lc ls le r) (r.base + u + 2 ^ r.e * c) =
      if ls ≤ r.lo + u ∧ r.lo + u < le then
        lsum (List.range 128) fun c' => γ c' * ((R.lift β0 βs (2 ^ lb * (r.c0 + c) + r.lo + u) c' : Nat) : F)
      else 0 := by
  -- the index
  have hQ : r.base = 2 ^ (r.e + r.m) * (r.base / 2 ^ (r.e + r.m)) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hbase)).symm
  generalize hQd : r.base / 2 ^ (r.e + r.m) = Q at hQ
  have hidx : r.base + u + 2 ^ r.e * c = u + 2 ^ r.e * (c + 2 ^ r.m * Q) := by
    rw [hQ, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]; omega
  have hmodi : (u + 2 ^ r.e * (c + 2 ^ r.m * Q)) % 2 ^ r.e = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hdivi : (u + 2 ^ r.e * (c + 2 ^ r.m * Q)) / 2 ^ r.e = c + 2 ^ r.m * Q := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, Nat.zero_add]
  -- the position
  generalize hlq : r.lo / 2 ^ r.e = q0
  have hlo' : r.lo = 2 ^ r.e * q0 := by rw [← hlq]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlo)).symm
  generalize hcq : r.c0 / 2 ^ r.m = q1
  have hc0' : r.c0 = 2 ^ r.m * q1 := by rw [← hcq]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc0)).symm
  have hlb : 2 ^ lb = 2 ^ r.e * 2 ^ (lb - r.e) := by rw [← Nat.pow_add, Nat.add_sub_cancel' he]
  have hq0 : q0 < 2 ^ (lb - r.e) := by
    have : 2 ^ r.e * (q0 + 1) ≤ 2 ^ r.e * 2 ^ (lb - r.e) := by rw [Nat.mul_succ, ← hlb, ← hlo']; exact hlob
    have := Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos r.e)
    omega
  generalize hC : r.c0 + c = C
  have hCl : C < 2 ^ lc := by omega
  have hCm : C % 2 ^ r.m = c := by rw [← hC, hc0', Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hCd : C / 2 ^ r.m = q1 := by
    rw [← hC, hc0', Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.zero_add]
  generalize hp : 2 ^ lb * C + r.lo + u = p
  have hpx : p = u + 2 ^ r.e * (q0 + 2 ^ (lb - r.e) * C) := by
    rw [← hp, hlo', hlb, Nat.mul_add, Nat.mul_assoc]; omega
  have hpk : p < 2 ^ (7 + βs.length) := by
    rw [← hk, Nat.pow_add, ← hp]
    have h1 : r.lo + u < 2 ^ lb := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ lb) (show C + 1 ≤ 2 ^ lc by omega)
    rw [Nat.mul_succ] at h2
    omega
  -- the ops of the position's digits
  let op := liftOp (F := F) R βs
  have hops : ∀ w : Nat → F, applySeq (bitOps (fun t => op (t + lb)) r.m (lc - r.m) q1)
      (applySeq (bitOps (fun t => op (t + lb)) 0 r.m c)
        (applySeq (bitOps op r.e (lb - r.e) q0) (applySeq (bitOps op 0 r.e u) w))) =
        applySeq (bitOps op 0 (7 + βs.length) p) w := by
    intro w
    have b1 := bitOps_add op 0 r.e ((lb - r.e) + lc) p
    have b2 := bitOps_add op r.e (lb - r.e) lc (p / 2 ^ r.e)
    have b3 := bitOps_add op lb r.m (lc - r.m) (p / 2 ^ r.e / 2 ^ (lb - r.e))
    rw [show r.e + ((lb - r.e) + lc) = 7 + βs.length by omega, Nat.zero_add] at b1
    rw [show r.e + (lb - r.e) = lb by omega] at b2
    rw [Nat.add_sub_cancel' hm] at b3
    have h1 : p % 2 ^ r.e = u := by rw [hpx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    have h2 : p / 2 ^ r.e = q0 + 2 ^ (lb - r.e) * C := by
      rw [hpx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, Nat.zero_add]
    have h3 : (q0 + 2 ^ (lb - r.e) * C) % 2 ^ (lb - r.e) = q0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0]
    have h4 : (q0 + 2 ^ (lb - r.e) * C) / 2 ^ (lb - r.e) = C := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hq0, Nat.zero_add]
    rw [b1, b2, b3, h2, h4, hCd, bitOps_mod op 0 r.e p, h1,
      bitOps_mod op r.e (lb - r.e) (q0 + 2 ^ (lb - r.e) * C), h3, bitOps_mod op lb r.m C, hCm]
    simp only [applySeq_append]
    rw [bitOps_shift, bitOps_shift, Nat.zero_add, Nat.add_comm r.m lb]
  have hW := pos_weight R β0 βs γ p hpk
  generalize hWd : lsum (List.range 128) (fun c' => γ c' * ((R.lift β0 βs p c' : Nat) : F)) = W at hW
  -- the block
  obtain ⟨a, ha⟩ : ∃ a, a = max ls r.lo - r.lo := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min le (r.lo + 2 ^ r.e) - r.lo := ⟨_, rfl⟩
  have hb2 : b ≤ 2 ^ r.e := by omega
  have hab : (a ≤ u ∧ u < b) ↔ (ls ≤ r.lo + u ∧ r.lo + u < le) := by omega
  by_cases hlow : dyadic a b = []
  · have : ¬ (a ≤ u ∧ u < b) := fun h => dyadic_ne_nil a b (by omega) hlow
    simp only [blockVal, chainBlock, ← ha, ← hb, hlow, List.map_nil, lsum_nil]
    have h' : ¬ (ls ≤ r.lo + u ∧ r.lo + u < le) := fun h => this (hab.2 h)
    simp only [h', ↓reduceIte]
  have hlen : (chainBlock (F := F) R βs L lb lc ls le r).lowLen = r.e := by
    obtain ⟨pc, rest, hpc⟩ := List.exists_cons_of_ne_nil hlow
    simp [ChainBlock.lowLen, chainBlock, ← ha, ← hb, hpc, cubeDigits_length]
  have term : ∀ pc ∈ dyadic a b,
      dotRow (liftRow R β0 γ) (runD (regionHigh R βs L lb lc r) (c + 2 ^ r.m * Q)
        (runD (cubeDigits pc.1 pc.2 r.e op) u unit0)) =
      (if u / 2 ^ pc.2 = pc.1 / 2 ^ pc.2 then (1 : F) else 0) * W := by
    intro pc hpc
    obtain ⟨_, h2⟩ := mem_dyadic a b pc hpc
    have hf : pc.2 ≤ r.e := by
      have : 2 ^ pc.2 ≤ 2 ^ r.e := by omega
      exact (Nat.pow_le_pow_iff_right (by decide)).1 this
    rw [runD_regionHigh R βs L lb lc r c Q _ hbL hL hc, ← hQd, hlq, hcq,
      runD_cube r.e pc.1 pc.2 u op unit0 hf (by omega) hu]
    simp only [↓reduceIte]
    have z1 : ∀ l : List (LinOp F), applySeq l (fun _ => 0) = fun _ => 0 := fun l => (applySeq_lin l).zero
    by_cases h1 : u / 2 ^ pc.2 = pc.1 / 2 ^ pc.2 <;> simp only [h1, ↓reduceIte, z1, dotRow_zero] <;> grind
  simp only [blockVal, hlen]
  rw [hidx, hmodi, hdivi]
  simp only [chainBlock, ← ha, ← hb, lsum_map, lsum_cons, lsum_nil]
  rw [lsum_congr _ (fun pc => (if u / 2 ^ pc.2 = pc.1 / 2 ^ pc.2 then (1 : F) else 0) * W) _
    fun pc hpc => by rw [term pc hpc]; grind]
  rw [← lsum_mul_right, dyadic_cover]
  by_cases h1 : a ≤ u ∧ u < b
  · simp only [h1, (hab.1 h1), and_self, ↓reduceIte]
    rw [← hWd, ← hp, ← hC]; grind
  · have h3 : ¬ (ls ≤ r.lo + u ∧ r.lo + u < le) := fun h => h1 (hab.2 h)
    simp only [h1, h3, ↓reduceIte]; grind

/-- **Outside its region the block weighs `0`**: at an index whose bits above the region's
`2^(e + m)` slots are not the region's index. -/
theorem chainBlock_outside (β0 : G) (βs : List G) (γ : Nat → F) (L lb lc ls le : Nat) (r : Region) (i : Nat)
    (hbL : r.base < 2 ^ L) (hL : r.e + r.m < L)
    (hi : i / 2 ^ (r.e + r.m) ≠ r.base / 2 ^ (r.e + r.m)) :
    blockVal (liftRow R β0 γ) (chainBlock R βs L lb lc ls le r) i = 0 := by
  by_cases hlow : dyadic (max ls r.lo - r.lo) (min le (r.lo + 2 ^ r.e) - r.lo) = []
  · simp only [blockVal, chainBlock, hlow, List.map_nil, lsum_nil]
  have hlen : (chainBlock (F := F) R βs L lb lc ls le r).lowLen = r.e := by
    obtain ⟨pc, rest, hpc⟩ := List.exists_cons_of_ne_nil hlow
    simp [ChainBlock.lowLen, chainBlock, hpc, cubeDigits_length]
  simp only [blockVal, hlen]
  simp only [chainBlock, lsum_map, lsum_cons, lsum_nil]
  rw [lsum_congr _ (fun _ => (0 : F)) _ fun pc _ => ?_, lsum_zero]
  have hj : i / 2 ^ r.e = i / 2 ^ r.e % 2 ^ r.m + 2 ^ r.m * (i / 2 ^ (r.e + r.m)) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  rw [hj, runD_regionHigh R βs L lb lc r _ _ _ hbL hL (Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp only [hi, ↓reduceIte, dotRow_zero]
  grind

end lift

end Dsig.Sidecar.SuccinctChain

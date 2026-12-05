import Hfhss.StreamReinsPire

/-!
# Scale-deferred `RMSNorm` (`crates/dark-pouw/src/deferred_rmsnorm.rs`)

`RMSNorm(u) = (u / rms u) ⊙ γ`, the Bonsai rotation `u ↦ H_1024 (signs ⊙ u) / 32` and the next projection `W` are
linear apart from the scalar `rms u`. For a linear `L`, `L (r • v) = r • L v`, so the stage
`out = L (u / rms u)` equals `L u / rms u`: the linear part can be evaluated on the *unnormalized* `u` and rescaled
by one scalar (`deferred_exact`, `deferred_out`).

The residual `u = h + W_o a` is linear in the pair `(h, a)`, and the composition of two linear maps is the linear map
of the matrix product (`lin_comp`, `fuse_residual`): evaluating `o_proj → RMSNorm → H → gate|up` in one server step
means evaluating the product matrix `W_o · (diag γ · H · signs) · W_gate` on `a`. `fused_entry` states the entry of
that product; the Rust module measures its size against the `int8` weight range, which is what decides whether a
fused hop exists (`hop_count`).
-/

namespace Hfhss.DeferredRmsNorm

open Hfhss Hfhss.StreamReinsPire Lean.Grind

variable {R : Type} [CommRing R]

/-- `(u M)_j = sum_{i < n} u_i M_{i j}`. -/
def lin (n : Nat) (M : Nat → Nat → R) (u : Nat → R) (j : Nat) : R := sumTo (fun i => u i * M i j) n

theorem lin_smul (n : Nat) (M : Nat → Nat → R) (r : R) (u : Nat → R) (j : Nat) :
    lin n M (fun i => r * u i) j = r * lin n M u j := by
  unfold lin
  rw [mul_sumTo']
  exact sumTo_congr _ _ n (fun i _ => by grind)

theorem lin_add (n : Nat) (M : Nat → Nat → R) (u v : Nat → R) (j : Nat) :
    lin n M (fun i => u i + v i) j = lin n M u j + lin n M v j := by
  unfold lin
  rw [← sumTo_add]
  exact sumTo_congr _ _ n (fun i _ => by grind)

/-- **`deferred_exact`**: if `u = r • v` (`v` the normalized vector), the unnormalized evaluation is `r` times the
normalized one, for every linear stage. -/
theorem deferred_exact (n : Nat) (M : Nat → Nat → R) (r : R) (u v : Nat → R) (huv : ∀ i, u i = r * v i) (j : Nat) :
    lin n M u j = r * lin n M v j := by
  have : lin n M u j = lin n M (fun i => r * v i) j := by
    unfold lin; exact sumTo_congr _ _ n (fun i _ => by rw [huv i])
  rw [this, lin_smul]

/-- **`deferred_out`**: when `r` is cancellable (a unit of the field the scalar lives in), the normalized stage output
is recovered from the unnormalized one: `lin M v j` is the unique `x` with `r * x = lin M u j`. -/
theorem deferred_out (n : Nat) (M : Nat → Nat → R) (r : R) (u v : Nat → R) (huv : ∀ i, u i = r * v i)
    (hcancel : ∀ x y, r * x = r * y → x = y) (j : Nat) (x : R) (hx : r * x = lin n M u j) : x = lin n M v j := by
  apply hcancel
  rw [hx, deferred_exact n M r u v huv]

/-- Matrix product `(A B)_{i k} = sum_{j < m} A_{i j} B_{j k}`. -/
def matmul (m : Nat) (A B : Nat → Nat → R) (i k : Nat) : R := sumTo (fun j => A i j * B j k) m

/-- **`lin_comp`**: two stages evaluated one after the other equal the stage of the product matrix. -/
theorem lin_comp (n m : Nat) (A B : Nat → Nat → R) (u : Nat → R) (k : Nat) :
    lin m B (lin n A u) k = lin n (matmul m A B) u k := by
  unfold lin matmul
  have h1 : ∀ j, sumTo (fun i => u i * A i j) n * B j k = sumTo (fun i => u i * (A i j * B j k)) n := by
    intro j
    rw [← sumTo_mul_right]
    exact sumTo_congr _ _ n (fun i _ => by grind)
  rw [sumTo_congr _ _ m (fun j _ => by rw [h1 j])]
  rw [sumTo_comm m n (fun j i => u i * (A i j * B j k))]
  exact sumTo_congr _ _ n (fun i _ => (mul_sumTo' (u i) (fun j => A i j * B j k) m).symm)

/-- **`fuse_residual`**: `W_next (h + W_o a) = W_next h + (W_o W_next) a`: the next projection of the residual sum
needs `a` through the product matrix and `h` through `W_next` alone. -/
theorem fuse_residual (n m : Nat) (Wo : Nat → Nat → R) (Wn : Nat → Nat → R) (a h : Nat → R) (k : Nat) :
    lin m Wn (fun j => h j + lin n Wo a j) k = lin m Wn h k + lin n (matmul m Wo Wn) a k := by
  have := lin_add m Wn h (lin n Wo a) k
  rw [this, lin_comp]

/-- Entry of the fused matrix as a finite sum of products: the quantity the Rust module bounds. -/
theorem fused_entry (m : Nat) (A B : Nat → Nat → R) (i k : Nat) :
    matmul m A B i k = sumTo (fun j => A i j * B j k) m := rfl

/-- Server-to-client round trips per layer: each linear stage is one hop, and a fused pair of stages is one. -/
def hop_count (fusedPairs : Nat) : Nat := 4 - 2 * fusedPairs

theorem unfused_hops : hop_count 0 = 4 := rfl
theorem fused_hops : hop_count 1 = 2 := rfl

end Hfhss.DeferredRmsNorm

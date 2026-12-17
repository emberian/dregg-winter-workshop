/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/SwitchChoice.lean.

Two pin decisions are made separately before the remaining connections
are scheduled. Every job needs one common slot at its two endpoints.
All jobs are mandatory. The two slots are the two Bool values.

The jobs AX and BY have slots a and b. Start three wires at X, R1, R2.
Three successive banks of three jobs connect the wires by P(x), Q(y),
P(x). End wire 0 connects to B through two more jobs, end wire 2 to Y
through one. All intermediate resources are distinct. Total 14 jobs.
Each permutation is a matching; the only constraints are clashes of
successive edges at each junction. No endpoint ever has degree above two.
-/
namespace SwitchChoice

abbrev W := Fin 3
abbrev Bank := W → Bool

def P (x : Bool) (i : W) : W :=
  if !x then i else if i = 0 then 1 else if i = 1 then 0 else 2

def Q (y : Bool) (i : W) : W :=
  if !y then i else if i = 1 then 2 else if i = 2 then 1 else 0

theorem permutations : ∀ b i, P b (P b i) = i ∧ Q b (Q b i) = i := by decide

-- u,v,w indexed by their input wire. The final two jobs to B have
-- colors c,d and the job to Y color e. Each inequality is a shared port.
def Fits (x y a b : Bool) : Prop :=
  ∃ (u v w : Bank) (c d e : Bool),
    u 0 ≠ a ∧
    (∀ i, u i ≠ v (P x i)) ∧
    (∀ i, v i ≠ w (Q y i)) ∧
    w (P x 0) ≠ c ∧ c ≠ d ∧ d ≠ b ∧
    w (P x 2) ≠ e ∧ e ≠ b

private theorem flip {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem wire : ∀ x y,
    Q y (P x 0) = P x (if x && y then 2 else 0) := by decide

theorem forced (x y a b : Bool) :
    Fits x y a b ↔ (a ^^ b) = (x && y) := by
  constructor
  · rintro ⟨u,v,w,c,d,e,ha,h₁,h₂,hc,hcd,hd,he,heb⟩
    have first := h₁ 0
    have second := h₂ (P x 0)
    have path : (!a) = w (Q y (P x 0)) := by
      rw [← flip ha, flip first, flip second, Bool.not_not]
    rw [wire] at path
    by_cases h : (x && y) = true
    · rw [ite_eq_left h, flip he, flip heb, Bool.not_not] at path
      rw [← path,h]
      cases a <;> decide
    · have hs : (x && y) = false := by simpa using h
      rw [ite_eq_right h, flip hc, flip hcd, flip hd, Bool.not_not] at path
      rw [hs]
      cases a <;> cases b <;> simp_all
  · intro parity
    let tail : Bank := fun i => if i = 0 then !b else b
    let w : Bank := fun i => tail (P x i)
    let v : Bank := fun i => !(w (Q y i))
    let u : Bank := fun i => !(v (P x i))
    refine ⟨u,v,w,b,!b,!b,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · cases x <;> cases y <;> cases a <;> cases b <;>
        simp [u,v,w,tail,P,Q] at parity ⊢
    · intro i; simp [u]
    · intro i; simp [v]
    · simp [w, (permutations x 0).1, tail]
    · simp
    · simp
    · simp [w, (permutations x 2).1, tail]
    · simp

-- Fix any common coins. Each scheduler sees only its own switch.
-- Averaging pointwise over coins independent of uniform x,y preserves 3/4.
def ok (x y a b : Bool) : Nat := if (a ^^ b) = (x && y) then 1 else 0

theorem classical_bound : ∀ a₀ a₁ b₀ b₁,
    ok false false a₀ b₀ + ok false true a₀ b₁ +
    ok true false a₁ b₀ + ok true true a₁ b₁ ≤ 3 := by decide

/-- Shared and private randomness. Each entry of `coins` is one equally
likely outcome of all coins, fixing the strategies (a₀, a₁, b₀, b₁). Over
uniform inputs the success count is at most three quarters of all trials. -/
theorem shared_bound (coins : List (Bool × Bool × Bool × Bool)) :
    (coins.map fun c => ok false false c.1 c.2.2.1 + ok false true c.1 c.2.2.2 +
      ok true false c.2.1 c.2.2.1 + ok true true c.2.1 c.2.2.2).sum ≤ 3 * coins.length := by
  induction coins with
  | nil => simp
  | cons c cs ih =>
    have h := classical_bound c.1 c.2.1 c.2.2.1 c.2.2.2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

-- With one ideal 1-of-2 transfer, the first scheduler uses private coin
-- r and offers r and r XOR x. The second takes the entry indexed by y.
-- Uniform r makes either answer alone uniform for every fixed input pair.
def receive (x y r : Bool) := if y then r ^^ x else r

theorem coordinated (x y r : Bool) : Fits x y r (receive x y r) := by
  rw [forced]
  cases x <;> cases y <;> cases r <;> decide

theorem uniform_marginal : ∀ x y, receive x y false ≠ receive x y true := by decide

end SwitchChoice

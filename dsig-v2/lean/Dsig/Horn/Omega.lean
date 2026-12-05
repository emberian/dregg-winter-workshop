import Dsig.Horn.ParityDescriptor

/-! # ω-regular properties of Kripke structures through parity certificates

LTL and CTL* properties reach the Horn layer through automata. The translation from a formula to
an automaton stays outside: these theorems are about the automaton given, and the certificate is a
progress measure on a product game (`Dsig.Horn.Parity.parityDescriptor_sound`).

* `allPaths_accepted_of_eveWins` (**`A φ`**): `D` is a deterministic parity automaton reading the
  letter of each world. On the product of `M` and `D`, owned by Adam, Eve wins from `(w₀, q₀)`. So
  for every infinite path of `M` from `w₀`, `D`'s run on its letters satisfies `D`'s parity
  condition.
* `somePath_accepted_of_eveWins` (**`E φ`**): `B` is a nondeterministic Büchi automaton. On the
  product owned by Eve, where she picks both the next world and `B`'s transition, Eve wins from
  `(w₀, q₀)`. So some infinite path of `M` from `w₀` has a run of `B` on its letters that visits
  accepting states infinitely often.

Product positions are `w * Q + q` for a world `w` and an automaton state `q < Q`.

`eve_owned_dpa_product_accepts_false_universal`: the universal theorem needs the product owned by
Adam. Owned by Eve, the product of a structure and "letter 0 recurs" is won although one path
violates the property. -/
namespace Dsig.Horn.Omega

open Dsig.Horn.Parity
open Dsig.Horn.Ctl (Kripke)

set_option autoImplicit false

/-- A deterministic parity automaton with `Q` states over letters `Nat`. -/
structure Dpa where
  Q : Nat
  init : Nat
  step : Nat → Nat → Nat
  prio : Nat → Nat

/-- A nondeterministic Büchi automaton with `Q` states. -/
structure Nba where
  Q : Nat
  init : Nat
  step : Nat → Nat → List Nat
  accepting : Nat → Bool

def enc (Q w q : Nat) : Nat := w * Q + q

theorem enc_inj {Q w q w' q' : Nat} (hq : q < Q) (hq' : q' < Q) (h : enc Q w q = enc Q w' q') :
    w = w' ∧ q = q' := by
  unfold enc at h
  have h1 : (w * Q + q) / Q = w := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]
  have h2 : (w' * Q + q') / Q = w' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq', Nat.zero_add]
  have hw : w = w' := by rw [← h1, ← h2, h]
  subst hw
  exact ⟨rfl, by omega⟩

/-- The run of `D` on the letters of a path, reading each world's letter as it leaves it. -/
def run (D : Dpa) (letter : Nat → Nat) (π : Nat → Nat) : Nat → Nat
  | 0 => D.init
  | n + 1 => D.step (run D letter π n) (letter (π n))

/-- `D` accepts the run: some even priority recurs and no larger one does. -/
def DpaAccepts (D : Dpa) (ρ : Nat → Nat) : Prop :=
  ∃ p, p % 2 = 0 ∧ (∀ n, ∃ m, n ≤ m ∧ D.prio (ρ m) = p) ∧
    ∀ p', p < p' → ¬ ∀ n, ∃ m, n ≤ m ∧ D.prio (ρ m) = p'

/-- Adam moves along `M`; the automaton component follows `D` on the letter of the world left. -/
def dpaProduct (M : Kripke) (letter : Nat → Nat) (D : Dpa) : Game where
  positions := M.worlds * D.Q
  eve := fun _ => false
  prio := fun x => D.prio (x % D.Q)
  succs := fun x => (M.succs (x / D.Q)).map fun u => enc D.Q u (D.step (x % D.Q) (letter (x / D.Q)))

theorem enc_div {Q w q : Nat} (hq : q < Q) : enc Q w q / Q = w := by
  unfold enc
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]

theorem enc_mod {Q w q : Nat} (hq : q < Q) : enc Q w q % Q = q := by
  unfold enc
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

/-- **`A φ` through a deterministic parity automaton.** -/
theorem allPaths_accepted_of_eveWins {M : Kripke} {letter : Nat → Nat} {D : Dpa}
    (hstep : ∀ q a, q < D.Q → D.step q a < D.Q) (hinit : D.init < D.Q) {w₀ : Nat}
    (h : EveWins (dpaProduct M letter D) (enc D.Q w₀ D.init))
    (π : Nat → Nat) (h0 : π 0 = w₀) (hpath : ∀ n, π (n + 1) ∈ M.succs (π n)) :
    DpaAccepts D (run D letter π) := by
  obtain ⟨σ, -, hwin⟩ := h
  have hrun : ∀ n, run D letter π n < D.Q := fun n => by
    induction n with
    | zero => exact hinit
    | succ n ih => exact hstep _ _ ih
  let x : Nat → Nat := fun n => enc D.Q (π n) (run D letter π n)
  have hplay : IsPlay (dpaProduct M letter D) σ (enc D.Q w₀ D.init) x := by
    refine ⟨by simp [x, h0, run], fun n => ⟨?_, fun h => by cases h⟩⟩
    simp only [dpaProduct, x, enc_div (hrun n), enc_mod (hrun n)]
    exact List.mem_map.2 ⟨π (n + 1), hpath n, rfl⟩
  obtain ⟨p, hp, hinf, hmax⟩ := hwin x hplay
  have hprio : ∀ n, (dpaProduct M letter D).prio (x n) = D.prio (run D letter π n) := fun n => by
    simp [dpaProduct, x, enc_mod (hrun n)]
  refine ⟨p, hp, fun n => ?_, fun p' hpp' hinf' => hmax p' hpp' fun n => ?_⟩
  · obtain ⟨m, hm, h⟩ := hinf n
    exact ⟨m, hm, by rw [← hprio]; exact h⟩
  · obtain ⟨m, hm, h⟩ := hinf' n
    exact ⟨m, hm, by rw [hprio]; exact h⟩

/-- Eve moves along `M` and picks `B`'s transition on the letter of the world left; priority 2 at
accepting states, 1 elsewhere. -/
def nbaProduct (M : Kripke) (letter : Nat → Nat) (B : Nba) : Game where
  positions := M.worlds * B.Q
  eve := fun _ => true
  prio := fun x => if B.accepting (x % B.Q) then 2 else 1
  succs := fun x => (M.succs (x / B.Q)).flatMap fun u =>
    (B.step (x % B.Q) (letter (x / B.Q))).map fun q' => enc B.Q u q'

/-- **`E φ` through a nondeterministic Büchi automaton.** -/
theorem somePath_accepted_of_eveWins {M : Kripke} {letter : Nat → Nat} {B : Nba}
    (hstep : ∀ q a q', q < B.Q → q' ∈ B.step q a → q' < B.Q) (hinit : B.init < B.Q) {w₀ : Nat}
    (h : EveWins (nbaProduct M letter B) (enc B.Q w₀ B.init)) :
    ∃ π ρ : Nat → Nat, π 0 = w₀ ∧ ρ 0 = B.init ∧
      (∀ n, π (n + 1) ∈ M.succs (π n) ∧ ρ (n + 1) ∈ B.step (ρ n) (letter (π n))) ∧
      ∀ n, ∃ m, n ≤ m ∧ B.accepting (ρ m) = true := by
  obtain ⟨σ, hvalid, hwin⟩ := h
  let G := nbaProduct M letter B
  let x : Nat → Nat := fun n => Nat.repeat σ n (enc B.Q w₀ B.init)
  have hreach : ∀ n, Reach G σ (enc B.Q w₀ B.init) (x n) := by
    intro n
    induction n with
    | zero => exact Reach.refl
    | succ n ih => exact Reach.step ih (hvalid _ ih rfl) (fun _ => rfl)
  have hmove : ∀ n, x (n + 1) ∈ G.succs (x n) := fun n => hvalid _ (hreach n) rfl
  -- every reached position has an automaton component below `Q`
  have hq : ∀ n, x n % B.Q < B.Q ∧ x n = enc B.Q (x n / B.Q) (x n % B.Q) := by
    intro n
    have hQ : 0 < B.Q := by omega
    exact ⟨Nat.mod_lt _ hQ, by unfold enc; exact (Nat.div_add_mod' _ _).symm⟩
  refine ⟨fun n => x n / B.Q, fun n => x n % B.Q, ?_, ?_, fun n => ?_, fun n => ?_⟩
  · show enc B.Q w₀ B.init / B.Q = w₀
    exact enc_div hinit
  · show enc B.Q w₀ B.init % B.Q = B.init
    exact enc_mod hinit
  · have hm := hmove n
    simp only [G, nbaProduct, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨u, hu, q', hq', he⟩ := hm
    have hq'lt := hstep _ _ _ (hq n).1 hq'
    show x (n + 1) / B.Q ∈ M.succs (x n / B.Q) ∧ x (n + 1) % B.Q ∈ B.step (x n % B.Q) (letter (x n / B.Q))
    rw [← he, enc_div hq'lt, enc_mod hq'lt]
    exact ⟨hu, hq'⟩
  · have hplay : IsPlay G σ (enc B.Q w₀ B.init) x := ⟨rfl, fun n => ⟨hmove n, fun _ => rfl⟩⟩
    obtain ⟨m, hm, h2⟩ := recurs_of_parityWin (fun v => by simp only [nbaProduct]; split <;> simp)
      (hwin x hplay) n
    refine ⟨m, hm, ?_⟩
    simp only [nbaProduct] at h2
    split at h2
    · assumption
    · cases h2

/-! ## Ownership matters -/

/-- `0 → 0, 1` and `1 → 1`; the letter of a world is the world. -/
def forkLoop : Kripke where
  worlds := 2
  props := 0
  succs w := if w = 0 then [0, 1] else [1]
  label _ _ := false

/-- "Letter 0 recurs": the state is the last letter read, priority 2 after a 0 and 1 after a 1. -/
def gf0 : Dpa where
  Q := 2
  init := 0
  step _ a := if a = 0 then 0 else 1
  prio q := if q = 0 then 2 else 1

/-- The same product owned by Eve. -/
def dpaProductEve (M : Kripke) (letter : Nat → Nat) (D : Dpa) : Game :=
  { dpaProduct M letter D with eve := fun _ => true }

theorem gf0_fails_on_some_path :
    ¬ ∀ π : Nat → Nat, π 0 = 0 → (∀ n, π (n + 1) ∈ forkLoop.succs (π n)) → DpaAccepts gf0 (run gf0 id π) := by
  intro h
  let π : Nat → Nat := fun n => if n = 0 then 0 else 1
  have hpath : ∀ n, π (n + 1) ∈ forkLoop.succs (π n) := fun n => by
    cases n <;> simp [π, forkLoop]
  obtain ⟨p, hp, hinf, -⟩ := h π rfl hpath
  have hlate : ∀ m, run gf0 id π (m + 2) = 1 := fun m => by
    show gf0.step _ (π (m + 1)) = 1
    simp [gf0, π]
  obtain ⟨m, hm, hmp⟩ := hinf 2
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [hlate] at hmp
  simp [gf0] at hmp
  omega

/-- Owned by Eve, the product of `forkLoop` and `gf0` is won by staying at world 0, though one path
of `forkLoop` is rejected; owned by Adam (the real `dpaProduct`), Eve does not win it. -/
theorem eve_owned_dpa_product_accepts_false_universal :
    EveWins (dpaProductEve forkLoop id gf0) (enc 2 0 0) ∧
      ¬ EveWins (dpaProduct forkLoop id gf0) (enc 2 0 0) := by
  have hreach : ∀ v, Reach (dpaProductEve forkLoop id gf0) (fun _ => 0) (enc 2 0 0) v → v = 0 := by
    intro v hv
    induction hv with
    | refl => rfl
    | step _ _ hσ _ => exact hσ rfl
  refine ⟨⟨fun _ => 0, fun v hv _ => by
      rw [hreach v hv]; decide, fun π hπ => ?_⟩,
    fun h => gf0_fails_on_some_path fun π h0 hp =>
      allPaths_accepted_of_eveWins (fun q a _ => by simp only [gf0]; split <;> omega) (by decide) h π h0 hp⟩
  -- every play stays at position 0, of priority 2
  obtain ⟨h0, hstep⟩ := hπ
  have hz : ∀ n, π n = 0 := fun n => by
    induction n with
    | zero => exact h0
    | succ n _ => exact (hstep n).2 rfl
  refine ⟨2, rfl, fun n => ⟨n, Nat.le_refl _, by simp [hz, dpaProductEve, dpaProduct, gf0]⟩,
    fun q' hq' hinf => ?_⟩
  obtain ⟨m, -, hm⟩ := hinf 0
  simp [hz, dpaProductEve, dpaProduct, gf0] at hm
  omega

end Dsig.Horn.Omega

import Dsig.Horn.Parity
import Dsig.Horn.Ctl

/-! # Parity, Büchi and fairness certificates through the greatest-fixpoint descriptor

`parityDescriptor_sound`: a satisfying assignment of `gfpDescriptor (parityCircuit d …)`, whose
public EDB rows lie in the honest encoding of a game `G` (with the comparison table up to `N`)
and whose public goal is `eveWins(v₀)`, means Eve wins the parity game from `v₀`. It is
`Dsig.Horn.hornGfpDescriptor_sound` followed by `parityProgram_sound`.

Fairness on a Kripke structure is a one-player parity game with `d = 1` (priority 2 at fair
worlds, 1 elsewhere):

* `fairEG_of_eveWins`: from an Eve-owned game whose moves leave only `p`-worlds, an infinite path
  along which `p` holds and `F` recurs (fair `EG p`; with `p = ⊤`, Büchi non-emptiness).
* `allFair_of_eveWins`: from an Adam-owned game, every infinite path visits `F` infinitely often
  (`AGF F`). Paths that reach a world without successors are not counterexamples: they are
  finite, and the game gives Adam no move there.

Negative results, each a weakening that accepts a game Eve loses (a single `p = 1` self-loop,
whose only play sees priority 1 forever):

* `parity_odd_priority_compared_nonstrictly_accepts_losing_loop`: `parityProgramWith` with the
  non-strict disjunct added at odd priorities (`disjunctsNonstrict`), nothing else changed.
* `parity_forged_lt_fact_accepts_losing_loop`: the real program, with `lt(0, 0)` added to the
  EDB. -/
namespace Dsig.Horn.Parity

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Ir Dsig.Piop
open Dsig.Horn (PostFixed GfpDerives)

set_option autoImplicit false

def parityCircuit (d logRows logRange : Nat) : DatalogCircuit :=
  Dsig.Horn.circuitOf (Dsig.Horn.canonProgram (parityProgram d)) logRows logRange

/-- **Soundness of a parity certificate.** -/
theorem parityDescriptor_sound (d : Nat) (G : Game) (N logRows logRange : Nat)
    (hwf : (parityCircuit d logRows logRange).wf = true) (pub w : TableAssignment)
    (h : Sat (Dsig.Horn.gfpDescriptor (parityCircuit d logRows logRange)) pub w)
    (hedb : ∀ f ∈ edbFacts (parityCircuit d logRows logRange) pub, f ∈ gameEdb d G N) (v₀ : Nat)
    (hgoal : goalFact (parityCircuit d logRows logRange) pub = goalOf d v₀) :
    EveWins G v₀ := by
  obtain ⟨S, hS, hg⟩ := Dsig.Horn.hornGfpDescriptor_sound _ logRows logRange hwf pub w h
  rw [← parityCircuit, hgoal] at hg
  exact parityProgram_sound hedb hS hg

/-! ## Fairness on a Kripke structure -/

open Dsig.Horn.Ctl (Kripke)

/-- Eve moves along `M`, only out of `p`-worlds; priority 2 at `F`-worlds, 1 elsewhere. -/
def fairEGGame (M : Kripke) (p F : Nat → Bool) : Game :=
  { positions := M.worlds, eve := fun _ => true, prio := fun w => if F w then 2 else 1,
    succs := fun w => if p w then M.succs w else [] }

/-- Adam moves along `M`; priority 2 at `F`-worlds, 1 elsewhere. -/
def allFairGame (M : Kripke) (F : Nat → Bool) : Game :=
  { positions := M.worlds, eve := fun _ => false, prio := fun w => if F w then 2 else 1,
    succs := M.succs }

/-- On a game with priorities 1 and 2 only, the parity condition is "2 recurs". -/
theorem recurs_of_parityWin {G : Game} (hprio : ∀ v, G.prio v = 1 ∨ G.prio v = 2) {π : Nat → Nat}
    (h : ParityWin G π) : ∀ n, ∃ m, n ≤ m ∧ G.prio (π m) = 2 := by
  obtain ⟨q, hq, hinf, -⟩ := h
  intro n
  obtain ⟨m, hm, hmq⟩ := hinf n
  refine ⟨m, hm, ?_⟩
  rcases hprio (π m) with h1 | h2
  · rw [h1] at hmq; subst hmq; simp at hq
  · exact h2

/-- **Fair `EG`.** If Eve wins `fairEGGame M p F` from `w`, some infinite path from `w` stays in
`p`-worlds and visits `F` infinitely often. -/
theorem fairEG_of_eveWins {M : Kripke} {p F : Nat → Bool} {w : Nat} (h : EveWins (fairEGGame M p F) w) :
    ∃ π : Nat → Nat, π 0 = w ∧ (∀ n, π (n + 1) ∈ M.succs (π n) ∧ p (π n) = true) ∧
      ∀ n, ∃ m, n ≤ m ∧ F (π m) = true := by
  obtain ⟨σ, hvalid, hwin⟩ := h
  let π : Nat → Nat := fun n => Nat.repeat σ n w
  have hreach : ∀ n, Reach (fairEGGame M p F) σ w (π n) := by
    intro n
    induction n with
    | zero => exact Reach.refl
    | succ n ih => exact Reach.step ih (hvalid _ ih rfl) (fun _ => rfl)
  have hmove : ∀ n, π (n + 1) ∈ (fairEGGame M p F).succs (π n) := fun n => hvalid _ (hreach n) rfl
  have hp : ∀ n, p (π n) = true := fun n => by
    have := hmove n
    simp only [fairEGGame] at this
    split at this
    · assumption
    · cases this
  refine ⟨π, rfl, fun n => ⟨?_, hp n⟩, fun n => ?_⟩
  · have := hmove n
    simp only [fairEGGame, hp n, ↓reduceIte] at this
    exact this
  · have hplay : IsPlay (fairEGGame M p F) σ w π := ⟨rfl, fun n => ⟨hmove n, fun _ => rfl⟩⟩
    obtain ⟨m, hm, h2⟩ := recurs_of_parityWin (fun v => by simp only [fairEGGame]; split <;> simp)
      (hwin π hplay) n
    refine ⟨m, hm, ?_⟩
    simp only [fairEGGame] at h2
    split at h2
    · assumption
    · cases h2

/-- **`AGF F`.** If Eve wins `allFairGame M F` from `w`, every infinite path from `w` visits `F`
infinitely often. -/
theorem allFair_of_eveWins {M : Kripke} {F : Nat → Bool} {w : Nat} (h : EveWins (allFairGame M F) w)
    (π : Nat → Nat) (h0 : π 0 = w) (hpath : ∀ n, π (n + 1) ∈ M.succs (π n)) :
    ∀ n, ∃ m, n ≤ m ∧ F (π m) = true := by
  obtain ⟨σ, -, hwin⟩ := h
  have hplay : IsPlay (allFairGame M F) σ w π := ⟨h0, fun n => ⟨hpath n, fun h => by cases h⟩⟩
  intro n
  obtain ⟨m, hm, h2⟩ := recurs_of_parityWin (fun v => by simp only [allFairGame]; split <;> simp)
    (hwin π hplay) n
  refine ⟨m, hm, ?_⟩
  simp only [allFairGame] at h2
  split at h2
  · assumption
  · cases h2

/-! ## Negative results -/

/-- One Eve position of priority 1 with a self-loop. -/
def oddLoop : Game := { positions := 1, eve := fun _ => true, prio := fun _ => 1, succs := fun _ => [0] }

theorem oddLoop_eve_loses : ¬ EveWins oddLoop 0 := by
  rintro ⟨σ, hvalid, hwin⟩
  have hσ : σ 0 = 0 := by
    have := hvalid 0 Reach.refl rfl
    simpa [oddLoop] using this
  have hplay : IsPlay oddLoop σ 0 (fun _ => 0) := ⟨rfl, fun _ => ⟨by simp [oddLoop], fun _ => hσ.symm⟩⟩
  obtain ⟨q, hq, hinf, -⟩ := hwin _ hplay
  obtain ⟨m, -, hm⟩ := hinf 0
  simp [oddLoop] at hm
  omega

theorem oddLoop_rejected (N : Nat) :
    ¬ GfpDerives (parityProgram 1) (gameEdb 1 oddLoop N) (goalOf 1 0) :=
  fun ⟨_, hS, hg⟩ => oddLoop_eve_loses (parityProgram_sound (fun _ h => h) hS hg)

/-- The comparison without strictness at odd priorities: every priority also gets the "equal on
the compared prefix" disjunct. Nothing else of `parityProgram` changes. -/
def disjunctsNonstrict (d p : Nat) : List (Option Nat) :=
  disjuncts d p ++ (if p % 2 = 1 then [none] else [])

theorem oddLoop_edb : gameEdb 1 oddLoop 1 =
    [mk 4 posRel [0, 1, 1], mk 4 moveRel [0, 0, 1, 0], mk 4 degRel [0, 1], mk 4 numRel [0]] := by
  decide

theorem parity_odd_priority_compared_nonstrictly_accepts_losing_loop :
    GfpDerives (parityProgramWith 1 (disjunctsNonstrict 1)) (gameEdb 1 oddLoop 1) (goalOf 1 0) ∧
      ¬ GfpDerives (parityProgram 1) (gameEdb 1 oddLoop 1) (goalOf 1 0) := by
  refine ⟨⟨fun f => f ∈ gameEdb 1 oddLoop 1 ∨ f = winFact 1 0 [0] ∨ f = goalOf 1 0, ?_,
    Or.inr (Or.inr rfl)⟩, oddLoop_rejected 1⟩
  rintro f (hf | rfl | rfl)
  · exact Or.inl hf
  · refine Or.inr ⟨eveRule 1 1 none, by decide, fun i => if i = 2 then 1 else 0, by decide,
      fun a ha => ?_⟩
    have hb : (eveRule 1 1 none).body =
        [⟨posRel, [.var 0, .const 1, .const 1]⟩, ⟨moveRel, [.var 0, .var 1, .var 2, .var 3]⟩,
         winAtom (.var 3) [.var 4]] := by decide
    rw [hb] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [oddLoop_edb]
    rcases ha with rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
  · refine Or.inr ⟨winsRule 1, by decide, fun _ => 0, by decide, fun a ha => ?_⟩
    simp only [winsRule, List.mem_singleton] at ha
    subst ha
    exact Or.inr (Or.inl (by decide))

/-- The real program over the EDB with a forged `lt(0, 0)`: rank 0 then strictly exceeds itself. -/
theorem parity_forged_lt_fact_accepts_losing_loop :
    GfpDerives (parityProgram 1) (mk 4 ltRel [0, 0] :: gameEdb 1 oddLoop 1) (goalOf 1 0) ∧
      mk 4 ltRel [0, 0] ∉ gameEdb 1 oddLoop 1 ∧
      ¬ GfpDerives (parityProgram 1) (gameEdb 1 oddLoop 1) (goalOf 1 0) := by
  refine ⟨⟨fun f => f ∈ mk 4 ltRel [0, 0] :: gameEdb 1 oddLoop 1 ∨ f = winFact 1 0 [0] ∨
      f = goalOf 1 0, ?_, Or.inr (Or.inr rfl)⟩, by decide, oddLoop_rejected 1⟩
  rintro f (hf | rfl | rfl)
  · exact Or.inl hf
  · refine Or.inr ⟨eveRule 1 1 (some 0), by decide, fun i => if i = 2 then 1 else 0, by decide, fun a ha => ?_⟩
    have hb : (eveRule 1 1 (some 0)).body =
        [⟨posRel, [.var 0, .const 1, .const 1]⟩, ⟨moveRel, [.var 0, .var 1, .var 2, .var 3]⟩,
         winAtom (.var 3) [.var 5], ⟨ltRel, [.var 5, .var 4]⟩] := by decide
    rw [hb] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [oddLoop_edb]
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inl (by decide)
  · refine Or.inr ⟨winsRule 1, by decide, fun _ => 0, by decide, fun a ha => ?_⟩
    simp only [winsRule, List.mem_singleton] at ha
    subst ha
    exact Or.inr (Or.inl (by decide))

/-! ## The `.dl` text and a fixture -/

def parityNames (d : Nat) : List (String × Nat) :=
  [("pos", 3), ("move", 4), ("deg", 2), ("lt", 2), ("num", 1), ("eve_wins", 1), ("win", d + 1)] ++
    (List.range (2 * d + 1)).map fun p => (s!"c{p}", d + 2)

def parityDlText (d logRows logRange : Nat) : String :=
  Dsig.Horn.programDlText (parityNames d) (parityProgram d) logRows logRange

example : (parityCircuit 1 7 6).wf = true := by decide
example : (parityCircuit 2 7 6).wf = true := by decide

#guard ((parseDatalog (parityDlText 1 7 6)).toOption.map (·.circuit)) == some (parityCircuit 1 7 6)
#guard ((parseDatalog (parityDlText 2 7 6)).toOption.map (·.circuit)) == some (parityCircuit 2 7 6)

end Dsig.Horn.Parity

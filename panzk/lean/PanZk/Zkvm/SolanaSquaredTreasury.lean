-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContractSound
import PanZk.ZkLean.TreasuryPolicy

/-!
# A treasury under a permanent floor

The same emitted state book serves the treasury and its replaceable verifier.
The first circuit is part of the four words of terms. It determines the floor
once, even if an implementation later uses entirely different gates. A payment
may supply wires for the first circuit, but must also be accepted by the
current verifier. An improvement uses the kernel derivation in the book.

The proof below starts from an empty account. It needs no oracle of admitted
circuits. The policy in the command is a positive row count and two positive
factors, with either an exact payment or a freely chosen payment up to the cap.
-/

namespace PanZk.Zkvm.SolanaSquared.Treasury

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract
open PanZk.ZkLean.AgileVerifier (Carries stay ofCircuit Admits treasury circuit_stay)
open PanZk.ZkLean.TreasuryPolicy (Policy initial implements_meter)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (SemSponge TraceQueriedSponge HashEvent)
open PanZk.ZkLean.VaultFloor (FloorSpec VaultSafe VaultLive Allows capOf)
open PanZk.ZkLean.ParetoRatchetFloor (Accepts cost ratchets_iff)
open PanZk.ZkLean.ParetoBountyAccount (Contract)

set_option autoImplicit false

def termsOf (p : Policy) (owner : Dg) (reward number : Word) : Terms :=
  ⟨owner, p.first, reward, number⟩

def fresh (p : Policy) : Contract := ⟨p.first, 0, 0, 0⟩

noncomputable section

/-- What a move adds to the account's history. The released count belongs
to the principal. A finder is paid only from the separate bounty. -/
def Effect (f : FloorSpec) (t : Terms) (s s' : Contract) : Move → Prop
  | .fund a b => s'.principal = s.principal + a ∧ s'.bounty = s.bounty + b ∧ s'.circuit = s.circuit
  | .pay w => Accepts s.circuit s.released (s.released + w) ∧
      Allows f s.released (s.released + w) ∧ 0 < w ∧ w ≤ capOf f ∧ s'.principal + w = s.principal
  | .improve next _ => s'.circuit = next ∧ cost next < cost s.circuit ∧
      s'.principal = s.principal ∧ s'.released = s.released ∧
      s'.bounty + prize t s next = s.bounty ∧
      Carries stay (ofCircuit s.circuit) (ofCircuit next)

variable {p : Policy} {owner : Dg} {reward number : Word} {ms : List Move} {s s' : Contract} {m : Move}

theorem effect_of_step (hist : Run (termsOf p owner reward number) (fresh p) ms s)
    (st : Step (termsOf p owner reward number) s m s') : Effect p.floor (termsOf p owner reward number) s s' m := by
  cases st with
  | fund => exact ⟨rfl, rfl, rfl⟩
  | pay w pos sat has =>
    have a : Accepts s.circuit s.released (s.released + w) :=
      sat.elim id ((same_updates hist rfl).1 _ _).2
    have ok := keeps_floor hist rfl (initial p)
    have allowed := (PanZk.ZkLean.ParetoRatchetFloor.admits_iff _ _ |>.1 ok).1 _ _ a
    have cap := (PanZk.ZkLean.VaultFloor.allows_iff.1 allowed).2
    have eq : capOf p.floor = p.unit * (p.share * p.rows) := PanZk.ZkLean.TreasuryPolicy.cap p
    exact ⟨a, allowed, pos, by rw [eq]; omega, Nat.sub_add_cancel has⟩
  | improve next _ proved =>
    exact ⟨rfl, (ratchets_iff.1 proved).2.1, rfl, rfl, Nat.sub_add_cancel (Nat.min_le_left _ _),
      circuit_stay _ _⟩

/-- Principal and bounty remain separate across every run from an empty treasury:
finder rewards come solely out of bounty deposits, never out of principal. -/
theorem treasury_books (hist : Run (termsOf p owner reward number) (fresh p) ms s) :
    s.principal + total Move.paid ms = total Move.toPrincipal ms ∧
    s.released = total Move.paid ms ∧
    s.bounty ≤ total Move.toBounty ms := by
  simpa [fresh] using books hist

/-- The gates of a row that pays `u * s`. -/
private def exactGs (u s : Nat) : PanZk.ZkLean.VkRefinement.Gates := .cons (.mul (.lit u) (.lit s) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil)

private theorem exact_rows {u s i : Nat} {w : Nat → Nat → Nat} : ∀ {n o : Nat}, PanZk.ZkLean.VkRefinement.rowsSat (exactGs u s) w n i o → o = i + u * s * n
  | 0, o, h => by have h : i = o := h; rw [Nat.mul_zero]; omega
  | n + 1, o, ⟨m, h, h1, h2, _⟩ => by
    have before := exact_rows h
    have h1 : PanZk.ZkLean.VkRefinement.mul u s = w n 0 := h1
    have h2 : PanZk.ZkLean.VkRefinement.add m (w n 0) = o := h2
    rw [PanZk.ZkLean.VaultFloor.mul_eq] at h1
    rw [PanZk.ZkLean.VaultFloor.add_eq] at h2
    rw [Nat.mul_succ]; omega

private theorem rows_exact (u s i : Nat) : ∀ n : Nat, PanZk.ZkLean.VkRefinement.rowsSat (exactGs u s) (fun _ _ => u * s) n i (i + u * s * n)
  | 0 => rfl
  | n + 1 => by
    have sum : PanZk.ZkLean.VkRefinement.add (i + u * s * n) (u * s) = i + u * s * (n + 1) := by
      rw [PanZk.ZkLean.VaultFloor.add_eq, Nat.mul_succ]; omega
    exact ⟨i + u * s * n, rows_exact u s i n, PanZk.ZkLean.VaultFloor.mul_eq u s, sum, trivial⟩

/-- An exact policy has one payment, of the cap. -/
theorem exact_pays (exact_ : p.flexible = false) (i o : Nat) : Accepts p.first i o ↔ o = i + capOf p.floor := by
  have e : p.first = .mk p.rows (exactGs p.unit p.share) := by simp [PanZk.ZkLean.TreasuryPolicy.Policy.first, exactGs, exact_]
  rw [PanZk.ZkLean.TreasuryPolicy.cap, e, ← Nat.mul_assoc]
  constructor
  · rintro ⟨_, a⟩; exact exact_rows a
  · rintro rfl
    have rows := rows_exact p.unit p.share i p.rows
    exact ⟨fun _ _ => p.unit * p.share, rows⟩

/-- **What was paid in for the owner of an exact treasury comes out by payments of the cap, all of it**, after any moves by anybody. -/
theorem treasury_principal_comes_out (hist : Run (termsOf p owner reward number) (fresh p) ms s) (exact_ : p.flexible = false) :
    ∃ ms' s', Run (termsOf p owner reward number) (fresh p) (ms ++ ms') s' ∧ (∀ m ∈ ms', m = .pay (capOf p.floor)) ∧ s'.principal = 0 := by
  have pos : 0 < capOf p.floor := by
    rw [PanZk.ZkLean.TreasuryPolicy.cap]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  exact principal_comes_out hist rfl pos (fun i n _ a => Nat.add_left_cancel ((exact_pays exact_ i (i + n)).1 a)) (fun i => (exact_pays exact_ i _).2 rfl) (Nat.dvd_zero _)

/-- **A treasury has no bounty that nobody could earn.** -/
theorem treasury_bounty_is_earned (hist : Run (termsOf p owner reward number) (fresh p) ms s) : s.bounty ≤ reward.toNat * cost s.circuit :=
  bounty_is_earned hist (Nat.zero_le _)

private theorem grow_fixed {gs : PanZk.ZkLean.VkRefinement.Gates} {st : PanZk.ZkLean.DirectCircuit.Found}
    (h : PanZk.ZkLean.DirectCircuit.pass gs st = some st) :
    ∀ n, PanZk.ZkLean.DirectCircuit.grow gs n st = some st
  | 0 => rfl
  | n + 1 => by simp only [PanZk.ZkLean.DirectCircuit.grow, h, Option.bind_some]; exact grow_fixed h n

private theorem direct_exact (u s rows : Nat) (hstep : u * s < 2 ^ 64) :
    PanZk.ZkLean.DirectCircuit.direct
      (.mk rows (.cons (.mul (.lit u) (.lit s) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil))) = true := by
  have hw : u * s ≤ PanZk.ZkLean.DirectCircuit.word := by
    unfold PanZk.ZkLean.DirectCircuit.word; omega
  have h1 : ¬ (u * s < u * s) := Nat.lt_irrefl _
  have h2 : ¬ (PanZk.ZkLean.DirectCircuit.word < u * s) := Nat.not_lt.mpr hw
  have hnotlt : ¬ (PanZk.ZkLean.DirectCircuit.word + u * s < u * s) := by omega
  let gs : PanZk.ZkLean.VkRefinement.Gates :=
    .cons (.mul (.lit u) (.lit s) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil)
  have hcnt : 3 * PanZk.ZkLean.DirectCircuit.count gs = 6 := rfl
  have hrises : PanZk.ZkLean.DirectCircuit.rises gs = true := rfl
  have hfix : ∀ K fs,
      (∃ a, PanZk.ZkLean.DirectCircuit.get K (.wit 0) = some a) →
      (∃ b, PanZk.ZkLean.DirectCircuit.get K .inp = some b) →
      (∃ c, PanZk.ZkLean.DirectCircuit.get K .out = some c) →
      PanZk.ZkLean.DirectCircuit.pass gs (K, fs) = some (K, fs) := by
    rintro K fs ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    simp [gs, PanZk.ZkLean.DirectCircuit.pass, PanZk.ZkLean.DirectCircuit.take,
      PanZk.ZkLean.DirectCircuit.fillOf, PanZk.ZkLean.DirectCircuit.known, ha, hb, hc]
  unfold PanZk.ZkLean.DirectCircuit.direct
  by_cases hr : rows = 1
  · subst hr
    have hp1 : PanZk.ZkLean.DirectCircuit.pass gs (PanZk.ZkLean.DirectCircuit.start 1, []) =
        some ((.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
          [⟨.wit 0, .prod, .lit u, .lit s⟩]) := by
      simp [gs, PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.pass,
        PanZk.ZkLean.DirectCircuit.take, PanZk.ZkLean.DirectCircuit.fillOf,
        PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.get, hw, h1]
    have hgrow : PanZk.ZkLean.DirectCircuit.grow gs 6 (PanZk.ZkLean.DirectCircuit.start 1, []) =
        some ((.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
          [⟨.wit 0, .prod, .lit u, .lit s⟩]) := by
      simp only [PanZk.ZkLean.DirectCircuit.grow, hp1, Option.bind_some]
      exact grow_fixed (hfix _ _
        ⟨(u * s, u * s), by simp [PanZk.ZkLean.DirectCircuit.get]⟩
        ⟨(0, PanZk.ZkLean.DirectCircuit.word), by simp [PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.get]⟩
        ⟨(0, PanZk.ZkLean.DirectCircuit.word), by simp [PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.get]⟩) 5
    change (1 == 0 || ((1 == 1 || PanZk.ZkLean.DirectCircuit.rises gs) && (PanZk.ZkLean.DirectCircuit.plan 1 gs).isSome)) = true
    rw [PanZk.ZkLean.DirectCircuit.plan, hcnt, hgrow]
    simp [gs, PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.allKnown,
      PanZk.ZkLean.DirectCircuit.knownGate, PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.get]
  · have hp1 : PanZk.ZkLean.DirectCircuit.pass gs (PanZk.ZkLean.DirectCircuit.start rows, []) =
        some ((.out, (u * s, min (PanZk.ZkLean.DirectCircuit.word + u * s) PanZk.ZkLean.DirectCircuit.word)) ::
          (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start rows,
          [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.out, .sum, .inp, .wit 0⟩]) := by
      simp [gs, PanZk.ZkLean.DirectCircuit.start, hr, PanZk.ZkLean.DirectCircuit.pass,
        PanZk.ZkLean.DirectCircuit.take, PanZk.ZkLean.DirectCircuit.fillOf,
        PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.get, hw, h1, h2, hnotlt]
    have hgrow : PanZk.ZkLean.DirectCircuit.grow gs 6 (PanZk.ZkLean.DirectCircuit.start rows, []) =
        some ((.out, (u * s, min (PanZk.ZkLean.DirectCircuit.word + u * s) PanZk.ZkLean.DirectCircuit.word)) ::
          (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start rows,
          [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.out, .sum, .inp, .wit 0⟩]) := by
      simp only [PanZk.ZkLean.DirectCircuit.grow, hp1, Option.bind_some]
      exact grow_fixed (hfix _ _
        ⟨(u * s, u * s), by simp [PanZk.ZkLean.DirectCircuit.get]⟩
        ⟨(0, PanZk.ZkLean.DirectCircuit.word), by simp [PanZk.ZkLean.DirectCircuit.start, hr, PanZk.ZkLean.DirectCircuit.get]⟩
        ⟨(u * s, min (PanZk.ZkLean.DirectCircuit.word + u * s) PanZk.ZkLean.DirectCircuit.word), by simp [PanZk.ZkLean.DirectCircuit.get]⟩) 5
    change (rows == 0 || ((rows == 1 || PanZk.ZkLean.DirectCircuit.rises gs) && (PanZk.ZkLean.DirectCircuit.plan rows gs).isSome)) = true
    rw [hrises, PanZk.ZkLean.DirectCircuit.plan, hcnt, hgrow]
    simp [gs, PanZk.ZkLean.DirectCircuit.start, hr, PanZk.ZkLean.DirectCircuit.allKnown,
      PanZk.ZkLean.DirectCircuit.knownGate, PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.get]

private def flexGs (u s : Nat) : PanZk.ZkLean.VkRefinement.Gates :=
  .cons (.mul (.lit u) (.lit s) (.wit 0))
    (.cons (.add (.wit 1) (.wit 2) (.wit 0)) (.cons (.add .inp (.wit 1) .out) .nil))

private theorem flex_pass1 (u s : Nat) (hw : u * s ≤ PanZk.ZkLean.DirectCircuit.word) :
    PanZk.ZkLean.DirectCircuit.pass (flexGs u s) (PanZk.ZkLean.DirectCircuit.start 1, []) =
      some ((.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩]) := by
  have h1 : ¬ (u * s < u * s) := Nat.lt_irrefl _
  have hword_lt : ¬ (PanZk.ZkLean.DirectCircuit.word < 0) := Nat.not_lt_zero _
  have hword_le : PanZk.ZkLean.DirectCircuit.word ≤ PanZk.ZkLean.DirectCircuit.word := Nat.le_refl _
  have hless1 : PanZk.ZkLean.DirectCircuit.less (0, PanZk.ZkLean.DirectCircuit.word) (0, PanZk.ZkLean.DirectCircuit.word) =
      (0, PanZk.ZkLean.DirectCircuit.word) := by
    unfold PanZk.ZkLean.DirectCircuit.less
    rw [ite_eq_right hword_lt, Nat.zero_sub, Nat.sub_zero]
  simp only [flexGs, PanZk.ZkLean.DirectCircuit.pass, PanZk.ZkLean.DirectCircuit.take,
    PanZk.ZkLean.DirectCircuit.fillOf, PanZk.ZkLean.DirectCircuit.known,
    PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.get,
    Option.bind_some, List.nil_append, List.cons_append,
    reduceCtorEq, ↓reduceIte, PanZk.ZkLean.VkRefinement.Wire.wit.injEq,
    Nat.one_ne_zero, hw, h1, hless1, hword_lt, hword_le]

private theorem flex_p2_g0 (u s : Nat) :
    PanZk.ZkLean.DirectCircuit.take
      ((.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩])
      (.mul (.lit u) (.lit s) (.wit 0)) =
      some ((.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩]) := by
  simp only [PanZk.ZkLean.DirectCircuit.take, PanZk.ZkLean.DirectCircuit.fillOf,
    PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.get,
    ↓reduceIte, PanZk.ZkLean.VkRefinement.Wire.wit.injEq, Nat.zero_ne_one]

private theorem flex_p2_g1 (u s : Nat) (hw : u * s ≤ PanZk.ZkLean.DirectCircuit.word) :
    PanZk.ZkLean.DirectCircuit.take
      ((.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩])
      (.add (.wit 1) (.wit 2) (.wit 0)) =
      some ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩, ⟨.wit 2, .diff, .wit 0, .wit 1⟩]) := by
  have hless2 : PanZk.ZkLean.DirectCircuit.less (u * s, u * s) (0, PanZk.ZkLean.DirectCircuit.word) = (0, u * s) := by
    unfold PanZk.ZkLean.DirectCircuit.less
    rw [ite_eq_right (Nat.not_lt_zero _), Nat.sub_eq_zero_of_le hw, Nat.sub_zero]
  have hlt0 : ¬ (u * s < 0) := Nat.not_lt_zero _
  have h20 : (2 : Nat) ≠ 0 := by decide
  have h21 : (2 : Nat) ≠ 1 := by decide
  simp only [PanZk.ZkLean.DirectCircuit.take, PanZk.ZkLean.DirectCircuit.fillOf,
    PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.get,
    List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte,
    PanZk.ZkLean.VkRefinement.Wire.wit.injEq, Nat.zero_ne_one, h20, h21, hw, hless2, hlt0]

private theorem flex_p2_g2 (u s : Nat) (fs : List PanZk.ZkLean.DirectCircuit.Fill) :
    PanZk.ZkLean.DirectCircuit.take
      ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1, fs)
      (.add .inp (.wit 1) .out) =
      some ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1, fs) := by
  have h12 : (1 : Nat) ≠ 2 := by decide
  simp only [PanZk.ZkLean.DirectCircuit.take, PanZk.ZkLean.DirectCircuit.fillOf,
    PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.get,
    reduceCtorEq, ↓reduceIte, PanZk.ZkLean.VkRefinement.Wire.wit.injEq, h12]

private theorem flex_pass2 (u s : Nat) (hw : u * s ≤ PanZk.ZkLean.DirectCircuit.word) :
    PanZk.ZkLean.DirectCircuit.pass (flexGs u s)
      ((.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩]) =
      some ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩, ⟨.wit 2, .diff, .wit 0, .wit 1⟩]) := by
  unfold flexGs
  rw [PanZk.ZkLean.DirectCircuit.pass, flex_p2_g0, Option.bind_some]
  rw [PanZk.ZkLean.DirectCircuit.pass, flex_p2_g1 u s hw, Option.bind_some]
  rw [PanZk.ZkLean.DirectCircuit.pass, flex_p2_g2, Option.bind_some]
  rfl

private theorem flex_pass3 (u s : Nat) (fs : List PanZk.ZkLean.DirectCircuit.Fill) :
    PanZk.ZkLean.DirectCircuit.pass (flexGs u s)
      ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1, fs) =
      some ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1, fs) := by
  have h02 : (0 : Nat) ≠ 2 := by decide
  have h12 : (1 : Nat) ≠ 2 := by decide
  simp only [flexGs, PanZk.ZkLean.DirectCircuit.pass, PanZk.ZkLean.DirectCircuit.take,
    PanZk.ZkLean.DirectCircuit.fillOf, PanZk.ZkLean.DirectCircuit.known,
    PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.get,
    Option.bind_some, reduceCtorEq, ↓reduceIte, PanZk.ZkLean.VkRefinement.Wire.wit.injEq,
    Nat.zero_ne_one, h02, h12]

private theorem flex_allKnown (u s : Nat) :
    let K := (.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
      (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1
    ((PanZk.ZkLean.DirectCircuit.known K .out).isSome && PanZk.ZkLean.DirectCircuit.allKnown K (flexGs u s)) = true := by
  have h02 : (0 : Nat) ≠ 2 := by decide
  have h12 : (1 : Nat) ≠ 2 := by decide
  simp only [flexGs, PanZk.ZkLean.DirectCircuit.start, PanZk.ZkLean.DirectCircuit.allKnown,
    PanZk.ZkLean.DirectCircuit.knownGate, PanZk.ZkLean.DirectCircuit.known, PanZk.ZkLean.DirectCircuit.get,
    Option.isSome_some, reduceCtorEq, ↓reduceIte, PanZk.ZkLean.VkRefinement.Wire.wit.injEq,
    Nat.zero_ne_one, h02, h12, Bool.and_self]

private theorem direct_flexible (u s : Nat) (hstep : u * s < 2 ^ 64) :
    PanZk.ZkLean.DirectCircuit.direct (.mk 1 (flexGs u s)) = true := by
  have hw : u * s ≤ PanZk.ZkLean.DirectCircuit.word := by
    unfold PanZk.ZkLean.DirectCircuit.word; omega
  have hcnt : 3 * PanZk.ZkLean.DirectCircuit.count (flexGs u s) = 9 := rfl
  have hgrow : PanZk.ZkLean.DirectCircuit.grow (flexGs u s) 9 (PanZk.ZkLean.DirectCircuit.start 1, []) =
      some ((.wit 2, (0, u * s)) :: (.wit 1, (0, PanZk.ZkLean.DirectCircuit.word)) ::
        (.wit 0, (u * s, u * s)) :: PanZk.ZkLean.DirectCircuit.start 1,
        [⟨.wit 0, .prod, .lit u, .lit s⟩, ⟨.wit 1, .diff, .out, .inp⟩, ⟨.wit 2, .diff, .wit 0, .wit 1⟩]) := by
    rw [PanZk.ZkLean.DirectCircuit.grow, flex_pass1 u s hw, Option.bind_some]
    rw [PanZk.ZkLean.DirectCircuit.grow, flex_pass2 u s hw, Option.bind_some]
    exact grow_fixed (flex_pass3 u s _) 7
  have hplan : (PanZk.ZkLean.DirectCircuit.plan 1 (flexGs u s)).isSome = true := by
    rw [PanZk.ZkLean.DirectCircuit.plan, hcnt, hgrow]
    dsimp only
    rw [flex_allKnown u s]
    rfl
  unfold PanZk.ZkLean.DirectCircuit.direct
  dsimp only
  rw [hplan]
  simp only [beq_self_eq_true, Bool.true_or, Bool.and_true, Bool.or_true]

/-- Every treasury policy admitted by the node/CLI (`p.flexible = true → p.rows = 1`
and `p.unit * p.share < 2 ^ 64`) produces a direct initial circuit whose private
wires are deterministically computable within 64 bits. -/
theorem direct_first (p : Policy) (hflex : p.flexible = true → p.rows = 1)
    (hstep : p.unit * p.share < 2 ^ 64) :
    PanZk.ZkLean.DirectCircuit.direct p.first = true := by
  unfold PanZk.ZkLean.TreasuryPolicy.Policy.first
  cases hf : p.flexible
  · simpa using direct_exact p.unit p.share p.rows hstep
  · have hr := hflex hf
    simpa [hr, flexGs] using direct_flexible p.unit p.share hstep

/-- Whenever principal covers the policy cap and the policy satisfies the node's bounds
(`p.flexible = true → p.rows = 1`, `p.unit * p.share < 2 ^ 64`), the owner always retains
a computable 64-bit payment witness regardless of later verifier upgrades. -/
theorem treasury_owner_can_pay (hist : Run (termsOf p owner reward number) (fresh p) ms s)
    (hflex : p.flexible = true → p.rows = 1) (hstep : p.unit * p.share < 2 ^ 64)
    (has : capOf p.floor ≤ s.principal) (room : s.released + capOf p.floor < 2 ^ 64) :
    ∃ w s', 0 < w ∧ w ≤ capOf p.floor ∧ Step (termsOf p owner reward number) s (.pay w) s' ∧
      PanZk.ZkLean.VkRefinement.CircuitSat p.first s.released (s.released + w)
        (PanZk.ZkLean.DirectCircuit.wires p.first s.released (s.released + w)) ∧
      ∀ j k, j < PanZk.ZkLean.DirectCircuit.rowsOf p.first →
        PanZk.ZkLean.DirectCircuit.wires p.first s.released (s.released + w) j k < 2 ^ 64 := by
  have eq : capOf p.floor = p.unit * (p.share * p.rows) := PanZk.ZkLean.TreasuryPolicy.cap p
  rw [eq] at has room ⊢
  exact owner_can_pay hist (initial p) (direct_first p hflex hstep) has room

/-- The actual entry and all seventeen outputs of the emitted lane-18 book.
Except in the explicit hash-event branch, the next state is again a valid
starting point, with the same policy and owner. -/
theorem treasury_moves {H : Sponge64} {mem : Heap} {rec : SRec}
    (sem : BookSem contractBook mem (SemSponge H) rec)
    (entry : rec.region = BitVec.ofNat 64 entryId) (ok : rec.status = 0#64)
    (hist : Run (termsOf p owner reward number) (fresh p) ms s) (small : Small_ s)
    (before : dgAt rec.carry 0 = Contract.held H s)
    (terms : dgAt rec.carry 4 = (termsOf p owner reward number).hash H) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge contractBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ blocks ∨ x ∈ statement H (termsOf p owner reward number) s) ∨
        ∃ (move : Move) (next : Contract) (place : Place),
          Run (termsOf p owner reward number) (fresh p) (ms ++ [move]) next ∧ Small_ next ∧
          Effect p.floor (termsOf p owner reward number) s next move ∧
          VaultSafe p.floor next.circuit ∧ VaultLive next.circuit ∧
          Admits (treasury (capOf p.floor)) (ofCircuit next.circuit) ∧
          recAt mem (mem rec.ret).1 = Contract.held H next ∧
          (∀ (j : Nat) (x : Word),
            (outs (BitVec.ofInt 64 (move.gain (termsOf p owner reward number) s))
              place.tx place.nonce place.slot place.key place.inst)[j]? = some x →
              spineWord mem (mem rec.ret).2 j = x) ∧
          move.agreed H (termsOf p owner reward number) place (Contract.held H s) (Contract.held H next)
            (BitVec.ofInt 64 (move.gain (termsOf p owner reward number) s))) := by
  obtain ⟨b, q, ev⟩ := contract_moves sem entry ok small before terms
  refine ⟨b, q, ev.imp_right ?_⟩
  rintro ⟨move, next, place, st, sz, post, output, agreed⟩
  have run := hist.snoc st
  have adm := keeps_floor run rfl (initial p)
  exact ⟨move, next, place, run, sz, effect_of_step hist st, adm.1, adm.2,
    (implements_meter (p := p) adm).1, post, output, agreed⟩

end

#assert_std_axioms effect_of_step treasury_books exact_pays treasury_principal_comes_out treasury_bounty_is_earned direct_first treasury_owner_can_pay treasury_moves

end PanZk.Zkvm.SolanaSquared.Treasury

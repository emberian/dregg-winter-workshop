-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Ends

/-!
# Instructions that leave the vault as it is

`left_alone`: when a handler's run on symbols (`Trace.through`) ends with every word of the vault that a port has as it was, the vault's account is the port that it was. `deposit_close`: so it is with the
record of an entry that a batch took in, which goes to who paid for it.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false

variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- What a run says that wrote nothing of the vault, which is region `r`: its words, the byte that says whether it is frozen, its lamports; nor the word that says which instruction it is. -/
def untouches (o : After) (r : Nat) : Bool :=
  keeps o.sym r fields && o.rest = [] && Sym.look .b1 r (aData + vFrozen) o.sym.cells = some (.old .b1 r (aData + vFrozen)) && Sym.look .b8 r aLamports o.sym.cells = some (.old .b8 r aLamports) &&
  Sym.look .b8 0 (tagAt - heap) o.sym.cells = some (.old .b8 0 (tagAt - heap))

/-- **Such a run leaves the port**, whatever else it did. The vault is account `i`, and none before it. -/
theorem left_alone (T : Tidy' S) (B : Began g0 g c A L D l) {who : Nat → Nat} (q : Same c A who) {s : Stm} {stops : List Nat} {n m k d : Nat} {o : After}
    (e : through (regions c who) statements stops n m ⟨start c who, [], [s]⟩ = some [o]) {i : Nat} (hi : i < 32) (there : i + 1 ∈ regions c who) (says : untouches o (i + 1) = true)
    (h : s.eval S statements (k + 1) d g = .ok g') {P : Port} {rent : Nat} (hV : Held P rent g (A i)) : Held P rent g' (A i) ∧ ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
  simp only [untouches, Bool.and_eq_true, decide_eq_true_eq] at says
  obtain ⟨⟨⟨⟨kf, rest⟩, lf⟩, ll⟩, lt⟩ := says
  obtain ⟨ε, u, eb, e0, K, -, r⟩ := ran_one T B q e (Runs.one h)
  rw [rest] at r
  cases r
  have b : ε.base (i + 1) = A i := by rw [eb]; exact base_acct hi
  have old : ∀ {w : MemWidth} {p : Nat} {x : UInt64}, p + size w ≤ room (i + 1) → Sym.look w (i + 1) p o.sym.cells = some (.old w (i + 1) p) → g.load w (.ofNat (A i + p)) = some x →
      g'.load w (.ofNat (A i + p)) = some x := fun {w p x} hp hl hx => by
    have at_ : ε.at_ (i + 1) p = .ofNat (A i + p) := congrArg (fun a => UInt64.ofNat (a + p)) b
    have := K.field there hp hl (y := x) (by rw [e0, at_]; exact hx)
    rw [at_] at this
    refine this.trans ?_
    show some ((ε.g0.load w (ε.at_ (i + 1) p)).getD 0) = _
    rw [e0, at_, hx]; rfl
  have kw : ∀ o' ∈ fields, ∀ x, dw g (A i) o' = some x → dw g' (A i) o' = some x := fun o' ho x hx => by
    have := kept_word K there kf ho (x := x) (by rw [b, e0]; exact hx)
    rwa [b] at this
  have go : ∀ {o' : Nat}, o' ∈ fields → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A i) o' = some x ∧ p x) → ∃ x, dw g' (A i) o' = some x ∧ p x := fun ho _ ⟨x, hx, q⟩ => ⟨x, kw _ ho x hx, q⟩
  have big : 10328 ≤ room (i + 1) := by
    unfold room aData growth
    split
    · omega
    · split <;> omega
  refine ⟨⟨old (Nat.le_trans (by decide) big) lf hV.frozen, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, go (by decide) hV.reclaimed,
    go (by decide) hV.escaped, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_, ?_⟩, fun t ht => ?_⟩
  · obtain ⟨x, hx, e⟩ := hV.root
    have : ∀ j, j < 4 → vState + 8 * j ∈ fields := by decide
    exact ⟨x, fun j hj => kw _ (this j hj) _ (hx j hj), e⟩
  · obtain ⟨x, hx, e⟩ := hV.lamports
    exact ⟨x, old (Nat.le_trans (by decide) big) ll hx, e⟩
  · exact tag_kept K (mem_regions.2 (.inl rfl)) lt (by rw [e0]; exact ht)

/-! ## The record of an entry that was taken in -/

namespace Life

def depositCloseOut : After := only (through (regions 3 id) statements [] 400 20 ⟨start 3 id, [], [depositClose]⟩)
theorem depositCloseOut_is : through (regions 3 id) statements [] 400 20 ⟨start 3 id, [], [depositClose]⟩ = some [depositCloseOut] := by decide +kernel

theorem deposit_close (T : Tidy' S) (B : Began g0 g c A L D l) {n d : Nat} (h : depositClose.eval S statements (n + 1) d g = .ok g') (q : c = 3 → Same 3 A id) {P : Port} {rent : Nat} (hV : Held P rent g (A 0)) :
    c = 3 ∧ Held P rent g' (A 0) ∧ ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
  have c3 : c = 3 := count_first (N := 3) B (by decide) h
  subst c3
  exact ⟨rfl, left_alone T B (q rfl) depositCloseOut_is (by decide) (by decide) (by decide +kernel) h hV⟩

end Life

#assert_std_axioms left_alone Life.deposit_close

end SolanaLift.Vault

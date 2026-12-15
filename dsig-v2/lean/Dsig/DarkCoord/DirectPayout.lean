import Dsig.DarkCoord.DarkFbaSound

/-! Fee-free, prefunded auction settlement in natural asset units.
The batch issues a good and a quote amount to each owner. Each amount is
either a payout or a refund. No buyer-to-seller matching graph is needed.
The caller must bind locks, recipient identities and note encodings separately. -/
namespace Dsig.DarkCoord.DarkFbaSound.DirectPayout

structure Terms where
  lot : Nat
  base : Nat
  step : Nat

def price (t : Terms) (tick : Nat) := t.base + tick * t.step

def lock (t : Terms) (o : FbaOrder) : Nat × Nat :=
  if o.buy then (0, o.qty * price t o.tick) else (o.qty * t.lot, 0)

def issue (t : Terms) (p : Nat) (o : FbaOrder) (f : Nat) : Nat × Nat :=
  if o.buy then (f * t.lot, o.qty * price t o.tick - f * price t p)
  else ((o.qty - f) * t.lot, f * price t p)

def total (g : FbaOrder → Nat → Nat × Nat) : List FbaOrder → List Nat → Nat × Nat
  | o :: os, f :: fs =>
    let a := g o f
    let b := total g os fs
    (a.1 + b.1, a.2 + b.2)
  | _, _ => (0, 0)

def reserved (t : Terms) := total (fun o _ => lock t o)

private theorem balance (t : Terms) (p d : Nat) :
    ∀ os fs, IndividuallyRational p os fs → ComplementarySlackness d os fs →
    let out := total (issue t p) os fs
    let funds := reserved t os fs
    out.1 + sellFilled os fs * t.lot = funds.1 + buyFilled os fs * t.lot ∧
    out.2 + buyFilled os fs * price t p = funds.2 + sellFilled os fs * price t p
  | [], [], _, _ => by simp [total, reserved, sellFilled, buyFilled]
  | [], _ :: _, _, h => by simpa using h.1
  | _ :: _, [], _, h => by simpa using h.1
  | o :: os, f :: fs, hr, hc => by
    have hqty : f ≤ o.qty := (hc.2 0 (by simp) (by simp)).1
    have ih := balance t p d os fs
      (fun i hi hf => hr (i+1) (by simpa) (by simpa))
      ⟨by simpa using hc.1, fun i hi hf => hc.2 (i+1) (by simpa) (by simpa)⟩
    simp only [reserved, lock] at ih
    cases hb : o.buy
    · have he := congrArg (fun n => n * t.lot) (Nat.sub_add_cancel hqty)
      simp only [Nat.add_mul] at he
      simp [reserved, total, issue, lock, sellFilled, buyFilled, hb, Nat.add_mul]
      <;> omega
    · have hpay : f * price t p ≤ o.qty * price t o.tick := by
        by_cases hz : f = 0
        · simp [hz]
        have ht := (hr 0 (by simp) (by simp) (Nat.pos_of_ne_zero hz)).2
        change (if o.buy then p ≤ o.tick else o.tick ≤ p) at ht
        simp [hb] at ht
        exact Nat.mul_le_mul hqty (Nat.add_le_add_left (Nat.mul_le_mul_right t.step ht) _)
      simp [reserved, total, issue, lock, sellFilled, buyFilled, hb, Nat.add_mul]
      <;> omega

theorem conserve (t : Terms) (c : DarkFbaCert) (h : checkDarkFbaCert c = true) :
    total (issue t c.price) c.orders c.fills = reserved t c.orders c.fills := by
  obtain ⟨hb, hs, hr, hc, _⟩ := checkDarkFbaCert_sound c h
  have ⟨hg, hq⟩ := balance t c.price c.dual c.orders c.fills hr hc
  rw [hb, hs] at hg hq
  exact Prod.ext (Nat.add_right_cancel hg) (Nat.add_right_cancel hq)

-- Two bids beat the settlement price, yet only the earlier bidder fills.
private def tie : DarkFbaCert :=
  ⟨[⟨false, 2, 1⟩, ⟨true, 5, 1⟩, ⟨true, 5, 1⟩], [1, 1, 0], 2, 5, 1⟩

example : checkDarkFbaCert tie = true := by decide +kernel
example : (tie.orders.zipWith (issue ⟨10, 100, 5⟩ tie.price) tie.fills) =
    [(0, 110), (10, 15), (0, 125)] := by decide

end Dsig.DarkCoord.DarkFbaSound.DirectPayout

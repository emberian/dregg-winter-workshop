-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Venue

/-!
# A concentrated-liquidity pool

A pool of the kind of Orca's Whirlpool: a square-root price in Q64.64, the liquidity in force at it, and ticks, at whose prices that
liquidity changes by a signed amount. `walk` takes an order from tick to tick until it is used up: what a way takes is rounded up,
what it gives down, and a price an amount moves falls no further, and rises no further, than the amount pays for. `fill` puts the
fees around it. An order is filled whole or not at all, and one that is not leaves the pool as it was, whatever ticks it had crossed.

The arithmetic and the boundary lemmas are those of trjitt's `PoolFissionClmm`, whose reference walk is the venue's own; here the
fee is taken once from the whole amount, as `ProofFission.fill` does, and the ticks are a list.

* `boundaryA`, `boundaryB`: the price passes the next tick exactly when the amount covers the way to it.
* `Move`, `move_exact`: the equation a lane checks over 256 bits has one solution, the price and the amounts of `walk`.
* `walk_placed`: the price stays between the ticks its place names, and the liquidity in range.
* `clmm_fission_zero_inflation`, `clmm_fission_subchain_telescopes`: what `Venue` says of `clmm`.
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

/-! ## Arithmetic -/

/-- Division rounding up. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

theorem ceilDiv_le {n d q : Nat} (hd : 0 < d) : ceilDiv n d ≤ q ↔ n ≤ q * d := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem lt_ceilDiv {n d q : Nat} (hd : 0 < d) : q < ceilDiv n d ↔ q * d < n := by
  rw [← Nat.not_le, ceilDiv_le hd, Nat.not_le]

/-- A quotient rounded up is the one whose product is over by less than the divisor. -/
theorem ceilDiv_of {n d q e : Nat} (h : n + e = q * d) (l : e < d) : ceilDiv n d = q := by
  have hd : 0 < d := by omega
  refine Nat.le_antisymm ((ceilDiv_le hd).2 (by omega)) ?_
  cases q with
  | zero => exact Nat.zero_le _
  | succ q => rw [Nat.succ_mul] at h; exact (lt_ceilDiv hd).2 (by omega)

theorem div_of {n d q e : Nat} (h : n = q * d + e) (l : e < d) : n / d = q := Eq.symm (Divides.eq ⟨e, h.symm, l⟩)

/-- `2 ^ 64`, the unit of a Q64.64 number. -/
def Q : Nat := 18446744073709551616

theorem Q_pos : 0 < Q := by decide

/-- The amount of lamports between two prices `lo ≤ hi`: `L * (hi - lo)`, rounded down or up. -/
def deltaB (up : Bool) (L lo hi : Nat) : Nat := if up then ceilDiv (L * (hi - lo)) Q else L * (hi - lo) / Q

/-- The amount of tokens between two prices: `L * (hi - lo) / (hi * lo)`. -/
def deltaA (up : Bool) (L lo hi : Nat) : Nat :=
  if up then ceilDiv (L * Q * (hi - lo)) (hi * lo) else L * Q * (hi - lo) / (hi * lo)

/-- The price after `amt` tokens come in: down, rounded up. -/
def nextA (L cur amt : Nat) : Nat := ceilDiv (L * Q * cur) (L * Q + amt * cur)

/-- The price after `amt` lamports come in: up, rounded down. -/
def nextB (L cur amt : Nat) : Nat := cur + amt * Q / L

/-- **The moved price stays short of a tick below exactly when the amount does not cover the way to it.** -/
theorem boundaryA {L cur amt t : Nat} (hL : 0 < L) (ht : 0 < t) : t < nextA L cur amt ↔ amt < deltaA true L t cur := by
  have hN : 0 < L * Q := Nat.mul_pos hL Q_pos
  unfold nextA deltaA
  simp only [ite_true]
  generalize L * Q = N at hN
  rw [lt_ceilDiv (by omega)]
  rcases Nat.eq_zero_or_pos cur with rfl | hc
  · simp [ceilDiv]
  · rw [lt_ceilDiv (Nat.mul_pos hc ht)]
    have e1 : t * (N + amt * cur) = N * t + amt * (cur * t) := by
      rw [Nat.mul_add, Nat.mul_comm t N, Nat.mul_comm t, Nat.mul_assoc]
    rw [e1, Nat.mul_sub]
    omega

/-- The same of a tick above, for lamports. -/
theorem boundaryB {L cur amt t : Nat} (hL : 0 < L) : nextB L cur amt < t ↔ amt < deltaB true L cur t := by
  unfold nextB deltaB
  simp only [ite_true]
  rw [lt_ceilDiv Q_pos]
  have h : amt * Q / L < t - cur ↔ amt * Q < (t - cur) * L := Nat.div_lt_iff_lt_mul hL
  rw [Nat.mul_comm L, ← h]
  generalize amt * Q / L = d
  omega

theorem nextA_le {L cur amt : Nat} (hL : 0 < L) : nextA L cur amt ≤ cur := by
  have hN : 0 < L * Q := Nat.mul_pos hL Q_pos
  refine (ceilDiv_le (by omega)).2 ?_
  rw [Nat.mul_add, Nat.mul_comm cur]; omega

/-! ## The pool -/

/-- Prices are below this. -/
def high : Nat := 2 ^ 96

structure Tick where
  price : Nat
  /-- The liquidity a rising price finds more of behind it. -/
  net : Int
  deriving DecidableEq

/-- Where the pool is: the price, the liquidity in force, and the last tick at or below it. -/
@[ext] structure Spot where
  price : Nat
  liq : Nat
  tick : Nat
  deriving DecidableEq

@[ext] structure ClmmPool where
  reserves : Pool
  spot : Spot
  ticks : List Tick
  deriving DecidableEq

structure ClmmOrder where
  /-- Tokens for lamports, down the ticks; otherwise lamports for tokens, up. -/
  sell : Bool
  amount : Nat
  /-- The least its owner takes. -/
  least : Nat
  /-- The price it may not take the pool past. -/
  limit : Option Nat
  deriving DecidableEq

def tickAt (ts : List Tick) (i : Nat) : Tick := ts.getD i ⟨0, 0⟩

/-- The tick an order heads for. -/
def nextTick (sell : Bool) (i : Nat) : Nat := if sell then i else i + 1
def target (ts : List Tick) (sell : Bool) (s : Spot) : Nat := (tickAt ts (nextTick sell s.tick)).price

/-- What the way from `cur` to `t` takes, rounded up; what a move to `nx` gives, rounded down; where `n` moves the price. -/
def need (sell : Bool) (L cur t : Nat) : Nat := if sell then deltaA true L t cur else deltaB true L cur t
def got (sell : Bool) (L cur nx : Nat) : Nat := if sell then deltaB false L nx cur else deltaA false L cur nx
def nextPrice (sell : Bool) (L cur n : Nat) : Nat := if sell then nextA L cur n else nextB L cur n

/-- The price `nx` is past the owner's limit. -/
def past (sell : Bool) (limit : Option Nat) (nx : Nat) : Bool :=
  match limit with
  | none => false
  | some l => if sell then decide (nx < l) else decide (l < nx)

/-- The liquidity behind the next tick. -/
def behind (ts : List Tick) (sell : Bool) (s : Spot) : Int :=
  if sell then (s.liq : Int) - (tickAt ts (nextTick sell s.tick)).net else (s.liq : Int) + (tickAt ts (nextTick sell s.tick)).net

/-- How many ticks the price can pass, of `m`. -/
def room (m : Nat) (sell : Bool) (i : Nat) : Nat := if sell then i else m - 2 - i

/-- **The walk of an order**: `rem` of it left and `out` owed so far. `none` when the price would pass the owner's limit, the last tick,
or a tick without liquidity behind it. -/
def walk (ts : List Tick) (sell : Bool) (limit : Option Nat) : Nat → Spot → Nat → Nat → Option (Spot × Nat)
  | left, s, rem, out =>
    let t := target ts sell s
    let n := need sell s.liq s.price t
    if n ≤ rem then
      if past sell limit t then none
      else match left with
        | 0 => none
        | left + 1 =>
          if 0 < behind ts sell s ∧ behind ts sell s < (lim : Int) then
            let s' : Spot := ⟨t, (behind ts sell s).toNat, if sell then s.tick - 1 else s.tick + 1⟩
            if rem = n then some (s', out + got sell s.liq s.price t)
            else walk ts sell limit left s' (rem - n) (out + got sell s.liq s.price t)
          else none
    else
      let nx := nextPrice sell s.liq s.price rem
      if past sell limit nx then none else some (⟨nx, s.liq, s.tick⟩, out + got sell s.liq s.price nx)

/-- The pool after a walk that ended at `r`, and what the order's owner is paid. -/
def finish (t : Terms) (p : ClmmPool) (o : ClmmOrder) (r : Option (Spot × Nat)) : ClmmPool × Nat :=
  match r with
  | none => (p, 0)
  | some (s, gross) =>
    let r := swapped t p.reserves o.sell o.amount gross o.least
    if r.2 = 0 then (p, 0) else (⟨r.1, s, p.ticks⟩, r.2)

/-- What is taken from what comes in: the token's transfer fee, or the pool's. -/
def feeIn (t : Terms) (sell : Bool) : Rate := if sell then t.transfer else t.fee

/-- **The pool's answer to an order**: the pool after, and what the owner is paid, `0` when it is not filled. -/
def fill (t : Terms) (p : ClmmPool) (o : ClmmOrder) : ClmmPool × Nat :=
  finish t p o (walk p.ticks o.sell o.limit (room p.ticks.length o.sell p.spot.tick) p.spot (o.amount - (feeIn t o.sell).of o.amount) 0)

/-! ## The equation of a move -/

/-- What a lane checks of a move from `cur` to `nx` with `rem` left of the order, `x` tokens taken or given, and `l0 + 2^64 * l1` the
product of the liquidity and the way. -/
structure Move (sell cross : Bool) (L cur nx x rem din dout l0 l1 e : Nat) : Prop where
  down : sell = true → nx ≤ cur
  up : sell = false → cur ≤ nx
  way : L * (if sell then cur - nx else nx - cur) = l0 + Q * l1
  word : l0 < Q
  /-- The two products differ by `e`, the right way round. -/
  differ : if sell then x * (cur * nx) = Q * (l0 + Q * l1) + e else Q * (l0 + Q * l1) = x * (nx * cur) + e
  below : e < if sell && !cross then Q * L + rem * cur else if sell then cur * nx else nx * cur
  takes : din = if sell then x else l1 + if l0 = 0 then 0 else 1
  gives : dout = if sell then l1 else x
  fits : din ≤ rem
  all : cross = false → din = rem
  near : sell = false → cross = false → (Q - l0) % Q < L

theorem Move.deltaB_down {L lo hi l0 l1 : Nat} (h : L * (hi - lo) = l0 + Q * l1) (w : l0 < Q) : deltaB false L lo hi = l1 := by
  simp only [deltaB, Bool.false_eq_true, ite_false]
  exact div_of (e := l0) (by rw [h, Nat.mul_comm]; omega) w

theorem Move.deltaB_up {L lo hi l0 l1 : Nat} (h : L * (hi - lo) = l0 + Q * l1) (w : l0 < Q) :
    deltaB true L lo hi = l1 + if l0 = 0 then 0 else 1 := by
  simp only [deltaB, ite_true]
  rw [h]
  split
  · rename_i z; subst z; exact ceilDiv_of (e := 0) (by rw [Nat.add_zero, Nat.zero_add, Nat.add_zero, Nat.mul_comm]) Q_pos
  · exact ceilDiv_of (e := Q - l0) (by rw [Nat.add_mul, Nat.mul_comm Q]; omega) (by omega)

/-- **The equation has one solution**: a move with `cross` is the whole way to `nx`, one without is where the rest of the order takes
the price, and what is taken and given are `walk`'s. -/
theorem move_exact {sell cross : Bool} {L cur nx x rem din dout l0 l1 e : Nat} (m : Move sell cross L cur nx x rem din dout l0 l1 e) :
    dout = got sell L cur nx ∧ (cross = true → din = need sell L cur nx) ∧ (cross = false → nx = nextPrice sell L cur rem) := by
  obtain ⟨down, up, way, word, differ, below, din_, dout_, fits, all, near⟩ := m
  have q0 := Q_pos
  cases sell with
  | true =>
    have down := down rfl
    simp only [ite_true] at way differ din_ dout_
    subst din_ dout_
    refine ⟨by simp only [got, ite_true]; exact (Move.deltaB_down way word).symm, fun c => ?_, fun c => ?_⟩
    · subst c
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true] at below
      simp only [need, deltaA, ite_true]
      refine (ceilDiv_of (e := e) ?_ below).symm
      rw [differ, ← way, Nat.mul_comm L Q, Nat.mul_assoc]
    · subst c
      simp only [Bool.not_false, Bool.and_true, ite_true] at below
      have all := all rfl
      subst all
      simp only [nextPrice, nextA, ite_true]
      refine (ceilDiv_of (e := e) ?_ (by rw [Nat.mul_comm L Q]; exact below)).symm
      have s : L * Q * cur = L * Q * nx + Q * (L * (cur - nx)) := by
        rw [← Nat.mul_assoc Q, Nat.mul_comm Q L, ← Nat.mul_add]; congr 1; omega
      have t : nx * (L * Q + din * cur) = L * Q * nx + din * (cur * nx) := by
        rw [Nat.mul_add, Nat.mul_comm nx, Nat.mul_comm nx, Nat.mul_assoc din]
      rw [s, t, differ, way]; omega
  | false =>
    have up := up rfl
    simp only [Bool.false_eq_true, ite_false] at way differ din_ dout_
    subst dout_
    refine ⟨?_, fun c => ?_, fun c => ?_⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false] at below
      simp only [got, deltaA, Bool.false_eq_true, ite_false]
      refine (div_of (e := e) ?_ below).symm
      rw [← differ, ← way, Nat.mul_comm L Q, Nat.mul_assoc]
    · simp only [need, Bool.false_eq_true, ite_false]; rw [din_]; exact (Move.deltaB_up way word).symm
    · have near := near rfl c
      have all := all c
      subst all
      simp only [nextPrice, nextB, Bool.false_eq_true, ite_false]
      have : din * Q / L = nx - cur := by
        refine div_of (e := (Q - l0) % Q) ?_ near
        rw [Nat.mul_comm (nx - cur), way, din_, Nat.add_mul, Nat.mul_comm l1]
        by_cases z : l0 = 0
        · subst z; simp
        · rw [ite_eq_right z, Nat.mod_eq_of_lt (by omega)]; omega
      omega

/-! ## Places -/

/-- Prices that rise from `lo`. -/
def Rise : Nat → List Tick → Prop
  | _, [] => True
  | lo, t :: ts => lo < t.price ∧ t.price < high ∧ Rise t.price ts

theorem Rise.get : ∀ {ts : List Tick} {lo i : Nat}, Rise lo ts → i < ts.length → lo < (tickAt ts i).price ∧ (tickAt ts i).price < high
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | t :: ts, lo, 0, h, _ => ⟨h.1, h.2.1⟩
  | t :: ts, lo, i + 1, h, l => by
    have := Rise.get h.2.2 (i := i) (by simpa using l)
    exact ⟨Nat.lt_trans h.1 this.1, this.2⟩

theorem Rise.step : ∀ {ts : List Tick} {lo i : Nat}, Rise lo ts → i + 1 < ts.length → (tickAt ts i).price < (tickAt ts (i + 1)).price
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | t :: ts, lo, 0, h, l => (Rise.get h.2.2 (i := 0) (by simpa using l)).1
  | t :: ts, lo, i + 1, h, l => Rise.step h.2.2 (i := i) (by simpa using l)

/-- Executable check that tick prices strictly rise from `lo` and stay below `high`. -/
def checkRise : Nat → List Tick → Bool
  | _, [] => true
  | lo, t :: ts => decide (lo < t.price) && decide (t.price < high) && checkRise t.price ts

theorem checkRise_ok : ∀ {lo : Nat} {ts : List Tick}, checkRise lo ts = true → Rise lo ts
  | _, [], _ => trivial
  | _, _ :: _, h => by
    simp only [checkRise, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, checkRise_ok h.2⟩

theorem Rise.get_of_check {ts : List Tick} {lo i : Nat} (h : checkRise lo ts = true) (hi : i < ts.length) :
    lo < (tickAt ts i).price ∧ (tickAt ts i).price < high :=
  Rise.get (checkRise_ok h) hi

/-- The price is between the ticks the place names, and there is liquidity. -/
structure Placed (ts : List Tick) (s : Spot) : Prop where
  tick : s.tick + 1 < ts.length
  lo : (tickAt ts s.tick).price ≤ s.price
  hi : s.price ≤ (tickAt ts (s.tick + 1)).price
  liq : 0 < s.liq ∧ s.liq < lim

structure ClmmPool.Ok (p : ClmmPool) : Prop where
  reserves : p.reserves.Ok
  rise : Rise 0 p.ticks
  placed : Placed p.ticks p.spot

/-- A price that stays short of the tick stays between its ticks. -/
theorem stays {ts : List Tick} (r : Rise 0 ts) {sell : Bool} {s : Spot} (h : Placed ts s) {rem : Nat}
    (n : ¬ need sell s.liq s.price (target ts sell s) ≤ rem) : Placed ts ⟨nextPrice sell s.liq s.price rem, s.liq, s.tick⟩ := by
  obtain ⟨ht, lo, hi, l0, l1⟩ := h
  have n := Nat.lt_of_not_le n
  cases sell with
  | true =>
    simp only [need, target, nextTick, ite_true] at n
    have p0 := (Rise.get r (i := s.tick) (by omega)).1
    have := (boundaryA l0 p0).2 n
    simp only [nextPrice, ite_true]
    exact ⟨ht, Nat.le_of_lt this, Nat.le_trans (nextA_le l0) hi, l0, l1⟩
  | false =>
    simp only [need, target, nextTick, Bool.false_eq_true, ite_false] at n
    have := (boundaryB (L := s.liq) (cur := s.price) l0).2 n
    have up : s.price ≤ nextB s.liq s.price rem := by unfold nextB; exact Nat.le_add_right _ _
    simp only [nextPrice, Bool.false_eq_true, ite_false]
    exact ⟨ht, Nat.le_trans lo up, Nat.le_of_lt this, l0, l1⟩

/-- The place behind a tick that is passed. -/
theorem passes {ts : List Tick} (r : Rise 0 ts) {sell : Bool} {s : Spot} (h : Placed ts s) (m : 0 < room ts.length sell s.tick)
    (b : 0 < behind ts sell s ∧ behind ts sell s < (lim : Int)) :
    Placed ts ⟨target ts sell s, (behind ts sell s).toNat, if sell then s.tick - 1 else s.tick + 1⟩ := by
  obtain ⟨ht, lo, hi, _⟩ := h
  have liq : 0 < (behind ts sell s).toNat ∧ (behind ts sell s).toNat < lim := by omega
  cases sell with
  | true =>
    have m : 0 < s.tick := m
    have e : s.tick - 1 + 1 = s.tick := by omega
    refine ⟨by simp only [ite_true]; omega, ?_, ?_, liq⟩ <;> simp only [ite_true, target, nextTick, e]
    · have := Rise.step r (i := s.tick - 1) (by omega)
      rw [e] at this; exact Nat.le_of_lt this
    · exact Nat.le_refl _
  | false =>
    simp only [room, Bool.false_eq_true, ite_false] at m
    refine ⟨by simp only [Bool.false_eq_true, ite_false]; omega, ?_, ?_, liq⟩ <;> simp only [Bool.false_eq_true, ite_false, target, nextTick]
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Rise.step r (by omega))

/-- **A walk ends between the ticks its place names.** -/
theorem walk_placed {ts : List Tick} (r : Rise 0 ts) {sell : Bool} {limit : Option Nat} : ∀ {left : Nat} {s s' : Spot} {rem out g : Nat},
    left = room ts.length sell s.tick → Placed ts s → walk ts sell limit left s rem out = some (s', g) → Placed ts s'
  | 0, s, s', rem, out, g, e, h, w => by
    unfold walk at w
    dsimp only at w
    split at w
    · split at w <;> cases w
    · rename_i n
      split at w
      · cases w
      · cases w; exact stays r h n
  | left + 1, s, s', rem, out, g, e, h, w => by
    unfold walk at w
    dsimp only at w
    split at w
    · split at w
      · cases w
      split at w
      · rename_i b
        have next := passes r h (by omega) b
        split at w
        · cases w; exact next
        · refine walk_placed r ?_ next w
          cases sell <;> simp only [room, ite_true, Bool.false_eq_true, ite_false] at e ⊢ <;> omega
      · cases w
    · rename_i n
      split at w
      · cases w
      · cases w; exact stays r h n

/-! ## A lane of the walk -/

/-- Whether the walk goes on past a move to `nx`: not past the owner's limit, and past a tick only when there is another, with
liquidity before it. -/
def goesOn (ts : List Tick) (sell : Bool) (s : Spot) (cross : Bool) : Bool :=
  !cross || decide (0 < room ts.length sell s.tick ∧ 0 < behind ts sell s ∧ behind ts sell s < (lim : Int))

/-- The place after a move to `nx`. -/
def after (ts : List Tick) (sell : Bool) (s : Spot) (cross : Bool) (nx : Nat) : Spot :=
  if cross then ⟨nx, (behind ts sell s).toNat, if sell then s.tick - 1 else s.tick + 1⟩ else ⟨nx, s.liq, s.tick⟩

/-- **One lane is one step of the walk.** `nx` is the price after a `Move`; it is the next tick exactly when `cross` says so, and
short of it otherwise. -/
theorem walk_step {ts : List Tick} (r : Rise 0 ts) {sell cross : Bool} {limit : Option Nat} {s : Spot} (h : Placed ts s)
    {nx x rem din dout l0 l1 e out : Nat} (m : Move sell cross s.liq s.price nx x rem din dout l0 l1 e)
    (at_ : cross = true → nx = target ts sell s)
    (short : cross = false → if sell then target ts sell s < nx else nx < target ts sell s) :
    walk ts sell limit (room ts.length sell s.tick) s rem out =
      (if !past sell limit nx && goesOn ts sell s cross then
        if din = rem then some (after ts sell s cross nx, out + dout)
        else walk ts sell limit (room ts.length sell (after ts sell s cross nx).tick) (after ts sell s cross nx) (rem - din) (out + dout)
      else none) ∧
    (goesOn ts sell s cross = true → Placed ts (after ts sell s cross nx)) := by
  obtain ⟨hg, hin, hnx⟩ := move_exact m
  cases cross with
  | true =>
    have at_ := at_ rfl
    have hin := hin rfl
    have le := m.fits
    subst at_
    refine ⟨?_, fun g => ?_⟩
    · rw [walk.eq_def]
      dsimp only
      rw [← hin, ← hg, ite_eq_left le]
      cases hp : past sell limit (target ts sell s) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, goesOn, Bool.not_true, Bool.false_or, decide_eq_true_eq, after,
          ite_true]
        cases hr : room ts.length sell s.tick with
        | zero => simp
        | succ k =>
          have next : room ts.length sell (if sell = true then s.tick - 1 else s.tick + 1) = k := by
            cases sell <;> simp only [room, ite_true, Bool.false_eq_true, ite_false] at hr ⊢ <;> omega
          simp only [Nat.succ_pos, true_and, next]
          split
          · by_cases q : din = rem
            · rw [ite_eq_left q, ite_eq_left q.symm]
            · rw [ite_eq_right q, ite_eq_right (fun e => q e.symm)]
          · rfl
    · simp only [goesOn, Bool.not_true, Bool.false_or, decide_eq_true_eq] at g
      exact passes r h g.1 g.2
  | false =>
    have hnx := hnx rfl
    have short := short rfl
    have all := m.all rfl
    have n : ¬ need sell s.liq s.price (target ts sell s) ≤ rem := by
      rw [hnx] at short
      refine Nat.not_le.2 ?_
      cases sell with
      | true =>
        have p0 := (Rise.get r (i := s.tick) (by have := h.tick; omega)).1
        simp only [need, nextPrice, target, nextTick, ite_true] at short ⊢
        exact (boundaryA h.liq.1 p0).1 short
      | false =>
        simp only [need, nextPrice, target, nextTick, Bool.false_eq_true, ite_false] at short ⊢
        exact (boundaryB h.liq.1).1 short
    refine ⟨?_, fun _ => ?_⟩
    · rw [walk.eq_def]
      dsimp only
      rw [ite_eq_right n, ← hnx, ← hg]
      simp only [goesOn, after, Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ite_false, all, ite_true]
      cases past sell limit nx <;> simp
    · have := stays r h n
      rwa [← hnx] at this

/-! ## The venue -/

theorem fill_ok {t : Terms} (ht : t.Ok) {p : ClmmPool} (h : p.Ok) (o : ClmmOrder) : (fill t p o).1.Ok := by
  unfold fill finish
  split
  · exact h
  · rename_i s g w
    dsimp only
    split
    · exact h
    · exact ⟨(swapped_spec ht p.reserves o.sell o.amount g o.least).2.2.1 h.reserves, h.rise, walk_placed h.rise rfl h.placed w⟩

theorem fill_moves {t : Terms} (ht : t.Ok) (p : ClmmPool) (o : ClmmOrder) :
    ((fill t p o).1.reserves.sol.held : Int) = p.reserves.sol.held - (gained o.sell o.amount (fill t p o).2).1 ∧
    ((fill t p o).1.reserves.token.held : Int) = p.reserves.token.held - (gained o.sell o.amount (fill t p o).2).2 := by
  unfold fill finish
  split
  · simp [gained, gains]
  · rename_i s g _
    dsimp only
    split
    · simp [gained, gains]
    · exact (swapped_spec ht p.reserves o.sell o.amount g o.least).2.2.2

/-- **An order that is not filled leaves the pool as it was**: the reserves, the price, the liquidity and the tick. One that is filled
pays at least what its owner takes. -/
theorem fill_least {t : Terms} (ht : t.Ok) (p : ClmmPool) (o : ClmmOrder) :
    ((fill t p o).2 = 0 → (fill t p o).1 = p) ∧ ((fill t p o).2 ≠ 0 → o.least ≤ (fill t p o).2) := by
  unfold fill finish
  split
  · simp
  · rename_i s g _
    dsimp only
    split
    · simp
    · rename_i z
      exact ⟨fun h => absurd h z, (swapped_spec ht p.reserves o.sell o.amount g o.least).2.1⟩

/-- The concentrated-liquidity pool as a venue. -/
def clmm (t : Terms) (ht : t.Ok) : Venue ClmmPool ClmmOrder Nat where
  Ok := ClmmPool.Ok
  step := fill t
  held := ClmmPool.reserves
  gains o paid := gained o.sell o.amount paid
  held_ok h := h.reserves
  step_ok o h := fill_ok ht h o
  moves o _ := fill_moves ht _ o

/-- **The pool's path summary.** An order inside its interval, one across ticks and one that is not filled are each one step. -/
def clmmSpec (commit : ClmmPool → Digest) (asset : Asset) (other : asset ≠ native) (t : Terms) (ht : t.Ok) :
    FissionedChainSpec ClmmPool ClmmOrder := (clmm t ht).spec commit asset other

/-- **Nothing is made**: of every asset, the pool's account (reserves, its fees and the transfer fees it keeps apart) and the orders'
owners have together after a batch what they had before. -/
theorem clmm_fission_zero_inflation {t : Terms} (ht : t.Ok) (asset a : Asset) (os : List ClmmOrder) {p : ClmmPool} (h : p.Ok) :
    net (((clmm t ht).runs p os).1.reserves.port asset) a + net ((clmm t ht).ownersGain asset ((clmm t ht).runs p os).2) a =
      net (p.reserves.port asset) a := (clmm t ht).zero_inflation asset a os h

/-- **`K` orders open the ledger at the pool once**, whatever ticks they cross. -/
theorem clmm_fission_subchain_telescopes {P : Type} {t : Terms} (ht : t.Ok) {commit : ClmmPool → Digest} {asset : Asset}
    {other : asset ≠ native} {cfg : Config} {be : Backend P} {hot : Key} {vk : Digest} {floor : Option Digest} {s : L2State}
    {p : ClmmPool} {n : Nat} {l : Ledger} {os : List ClmmOrder} {sides : List (Side P)} (ok : p.Ok) (len : sides.length = os.length)
    (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (clmmSpec commit asset other t ht) vk floor p n))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (clmmSpec commit asset other t ht) cfg be hot vk s n (((clmm t ht).rows p os).zip sides))
    (backed : solvent s.vault = true) :
    applyAll cfg be s ((((clmm t ht).rows p os).zip sides).map fun x => .exec (rowExec (clmmSpec commit asset other t ht) hot x)) = some { s with
      accounts := put hot (hotAccount (clmmSpec commit asset other t ht) vk floor ((clmm t ht).runs p os).1 (n + os.length)) l
      fees := s.fees + (sides.map (·.fee)).sum
      done := (sides.map (·.tx)).reverse ++ s.done } := (clmm t ht).telescopes ok len at_ cold c backed

#assert_std_axioms boundaryA boundaryB move_exact walk_placed walk_step fill_ok fill_moves fill_least clmm clmmSpec clmm_fission_zero_inflation
  clmm_fission_subchain_telescopes checkRise_ok Rise.get_of_check

end PanZk.Zkvm.ProofFission.Clmm

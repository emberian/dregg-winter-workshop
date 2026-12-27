-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmRangeSound
import PanZk.Zkvm.ProofFission.ClmmSound

/-!
# A leg of orders through somebody's ranges

The account's commitment is of the pool, of what was earned above each tick, and of the ranges. The pool's proof is of the pool alone. A receiver
of a leg of orders is shown the three (`Shown`), with the ranges as a digest, walks the orders itself (`replay`), and takes the leg when the proof
is of the pool it was shown and the one it ends at, and the account's commitment after is of what it found (`Taken`).

* `shown_is`: what it is shown is the account's own: the growth is in the commitment, and nobody can show another.
* `leg_is_trades`: a leg it takes brings the account to the commitment of its ranges after those orders, each paid as was proved: the fees are
  divided by the replay of what the account had.
* `every_range_leaves_after_a_leg`: so after such a leg every range can leave with all it comes to by that division.

These hold unless the blocks that were hashed are `Broken`.
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

/-! ## What a receiver does -/

/-- A receiver's walk of orders, on a pool and what was earned above its ticks: `Ranged.trade`, which looks at no range. -/
def replay (t : Terms) : ClmmPool × List Cell → List ClmmOrder → (ClmmPool × List Cell) × List Nat
  | x, [] => (x, [])
  | x, o :: os =>
    let r := fill t x.1 o
    let ls := lanesOf t x.1 o
    let y := if r.2 = 0 then x else (r.1, credit (r.1.reserves.fees - x.1.reserves.fees) (lamportsOf ls) ls x.2)
    ((replay t y os).1, r.2 :: (replay t y os).2)

/-- **The walk that looks at no range is the ranges'.** -/
theorem replay_trades {t : Terms} (ht : t.Ok) : ∀ (os : List ClmmOrder) {s : Ranged}, Good s → s.Live →
    replay t (s.pool, s.cells) os = (((s.trades t os).1.pool, (s.trades t os).1.cells), (s.trades t os).2)
  | [], _, _, _ => rfl
  | o :: os, s, g, live => by
    obtain ⟨g', live', e, p⟩ := trade_keeps ht g live o
    have ih := replay_trades ht os g' live'
    have step : (if (fill t s.pool o).2 = 0 then (s.pool, s.cells) else ((fill t s.pool o).1,
        credit ((fill t s.pool o).1.reserves.fees - s.pool.reserves.fees) (lamportsOf (lanesOf t s.pool o)) (lanesOf t s.pool o) s.cells)) =
        ((s.trade t o).1.pool, (s.trade t o).1.cells) := by
      by_cases z : (fill t s.pool o).2 = 0
      · rw [ite_eq_left z, trade_none z]
      · rw [ite_eq_right z, e, trade_some z]; rfl
    simp only [replay, Ranged.trades]
    rw [step, ih, p]

theorem trades_ranges (t : Terms) : ∀ (os : List ClmmOrder) (s : Ranged), (s.trades t os).1.ranges = s.ranges
  | [], _ => rfl
  | o :: os, s => by
    rw [Ranged.trades, trades_ranges t os]
    unfold Ranged.trade; dsimp only; split <;> rfl

theorem trades_runs {t : Terms} (ht : t.Ok) : ∀ (os : List ClmmOrder) {s u : Ranged} {a : Int × Int}, Runs t s a u → Good u → u.Live →
    ∃ b, Runs t s b (u.trades t os).1
  | [], _, _, _, h, _, _ => ⟨_, h⟩
  | o :: os, _, _, _, h, g, live => by
    obtain ⟨g', live', _⟩ := trade_keeps ht g live o
    exact trades_runs ht os (.step h (.trade _ o live)) g' live'

/-! ## What it is shown -/

/-- The account before the leg: its pool, what was earned above each tick, and the digest of its ranges. -/
structure Shown where
  pool : ClmmPool
  grown : List Nat
  ranges : Dg

/-- `"clm-rngs"`. -/
def rangesTag : Dg := ⟨0x73676e722d6d6c63#64, 0#64, 0#64, 0#64⟩

def dgOfGrown (g : Nat) : Dg := ⟨lowW g, highW g, 0#64, 0#64⟩

/-- A pool's own commitment, which the pool's proof is of. -/
def poolRoot (H : Comp) (p : ClmmPool) : Dg := commit H (dgOf p.reserves) (dgOfSpot p.spot) (chain H (p.ticks.map dgOfTick))

/-- **The account's commitment.** -/
def Shown.root (H : Comp) (v : Shown) : Dg := H (H (H (poolRoot H v.pool) (chain H (v.grown.map dgOfGrown))) v.ranges) rangesTag

/-- Its blocks were hashed. -/
structure Shown.In (H : Comp) (Q : Asked) (v : Shown) : Prop where
  pool : PoolIn H Q v.pool
  grown : ChainIn H Q Dg.zero (v.grown.map dgOfGrown)
  one : Q (poolRoot H v.pool) (chain H (v.grown.map dgOfGrown))
  two : Q (H (poolRoot H v.pool) (chain H (v.grown.map dgOfGrown))) v.ranges
  three : Q (H (H (poolRoot H v.pool) (chain H (v.grown.map dgOfGrown))) v.ranges) rangesTag

/-- A pool that is one, with numbers that their words have room for. -/
structure Shown.Sized (v : Shown) : Prop where
  ok : v.pool.Ok
  fits : Fits v.pool
  grown : ∀ g ∈ v.grown, g < 340282366920938463463374607431768211456

def Shown.cells (v : Shown) : List Cell := List.zipWith (fun t g => ⟨t.price, g⟩) v.pool.ticks v.grown

/-- The account of `s`, whose ranges have the digest `dig s.ranges`. -/
def Ranged.shown (dig : List Range → Dg) (s : Ranged) : Shown := ⟨s.pool, s.cells.map (·.grown), dig s.ranges⟩

theorem shown_cells (dig : List Range → Dg) (s : Ranged) : (s.shown dig).cells = s.cells := by
  have key : ∀ cs : List Cell, List.zipWith (fun (t : Tick) (g : Nat) => (⟨t.price, g⟩ : Cell)) (cs.map (tk s.ranges)) (cs.map (·.grown)) = cs := fun cs => by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]; rfl
  exact key s.cells

variable {H : Comp} {Q : Asked}

/-- **Nobody shows another growth**, nor another pool: what opens the account's commitment is what the account has. -/
theorem shown_is (nb : ¬ Broken H Q) {u v : Shown} (hu : u.In H Q) (hv : v.In H Q) (su : u.Sized) (sv : v.Sized) (e : u.root H = v.root H) :
    u = v := by
  obtain ⟨e₃, _⟩ := block_inj nb hu.three hv.three e
  obtain ⟨e₂, er⟩ := block_inj nb hu.two hv.two e₃
  obtain ⟨e₁, eg⟩ := block_inj nb hu.one hv.one e₂
  have grown : u.grown = v.grown := by
    have back : ∀ l : List Nat, (∀ g ∈ l, g < 340282366920938463463374607431768211456) → (l.map dgOfGrown).map (fun d => two d.a d.b) = l := fun l h => by
      rw [List.map_map]
      exact (List.map_congr_left fun g m => two_words (h g m)).trans (List.map_id _)
    rw [← back _ su.grown, ← back _ sv.grown, chain_eq nb hu.grown hv.grown eg]
  obtain ⟨⟨a₁, a₂, a₃⟩, a₄⟩ := hu.pool
  obtain ⟨⟨b₁, b₂, b₃⟩, b₄⟩ := hv.pool
  obtain ⟨p₃, _⟩ := block_inj nb a₃ b₃ e₁
  obtain ⟨p₂, pt⟩ := block_inj nb a₂ b₂ p₃
  obtain ⟨p₁, ps⟩ := block_inj nb a₁ b₁ p₂
  have ticks : u.pool.ticks = v.pool.ticks := by
    rw [← ticksOf_dgOf su.ok su.fits, ← ticksOf_dgOf sv.ok sv.fits, chain_eq nb a₄ b₄ pt]
  have reserves : u.pool.reserves = v.pool.reserves := by rw [← poolOf_dgOf su.ok.reserves, ← poolOf_dgOf sv.ok.reserves, p₁]
  have spot : u.pool.spot = v.pool.spot := by
    rw [← spotOf_dgOf su.ok.rise su.ok.placed su.fits.ticks, ← spotOf_dgOf sv.ok.rise sv.ok.placed sv.fits.ticks, ps]
  have pool : u.pool = v.pool := ClmmPool.ext reserves spot ticks
  obtain ⟨_, _, _⟩ := u
  obtain ⟨_, _, _⟩ := v
  simp only at pool grown er
  rw [pool, grown, er]

/-! ## A leg -/

/-- What a receiver finds after the orders `ks` on what it was shown. -/
def Shown.after (t : Terms) (v : Shown) (ks : List Slip) : Shown :=
  ⟨(replay t (v.pool, v.cells) (ks.map orderOf)).1.1, (replay t (v.pool, v.cells) (ks.map orderOf)).1.2.map (·.grown), v.ranges⟩

/-- **When a receiver takes a leg of orders** from the commitment `pre` to `post`: what it is shown opens `pre`; the orders with what its own walk pays
them are those of the pool's proof, which is of the pool it was shown and the pool it ends at; and `post` is of what it found. -/
structure Taken (H : Comp) (Q : Asked) (t pre post : Dg) (outs : List Word) (v : Shown) (ks : List Slip) : Prop where
  shown : v.In H Q
  sized : v.Sized
  opens : v.root H = pre
  canon : ∀ k ∈ ks, k.Canon
  blocks : ChainIn H Q Dg.zero (flat ks)
  paid : (replay (termsOf t) (v.pool, v.cells) (ks.map orderOf)).2 = ks.map paidOf
  outs_ : ∃ n d0 d1, outs = n :: d0 :: d1 :: (chain H (flat ks)).words
  proved : Accepted H Q (poolRoot H v.pool) t (poolRoot H (v.after (termsOf t) ks).pool) outs
  closes : (v.after (termsOf t) ks).root H = post

/-- **A leg that is taken is the ranges' trades.** The account has the ranges `s`. Whatever the receiver was shown, the account's commitment after is of `s` after
the orders, with their fees divided by what `s` had, and each order was paid what the pool pays it. -/
theorem leg_is_trades (nb : ¬ Broken H Q) {dig : List Range → Dg} {s : Ranged} (g : Good s) (live : s.Live) (asked : (s.shown dig).In H Q)
    (sized : (s.shown dig).Sized) {t post : Dg} {outs : List Word} {v : Shown} {ks : List Slip} (h : Taken H Q t ((s.shown dig).root H) post outs v ks) :
    v = s.shown dig ∧ post = ((s.trades (termsOf t) (ks.map orderOf)).1.shown dig).root H ∧ (s.trades (termsOf t) (ks.map orderOf)).2 = ks.map paidOf := by
  obtain rfl := shown_is nb h.shown asked h.sized sized h.opens
  obtain ⟨n, d0, d1, e⟩ := h.outs_
  have proved := h.proved
  rw [e] at proved
  obtain ⟨_, ht, _⟩ := clmm_batch_fills nb (g.pool_ok live) sized.fits asked.pool h.canon h.blocks proved
  have r := replay_trades ht (ks.map orderOf) g live
  have paid := h.paid
  have closes := h.closes
  have cells : (s.shown dig).cells = s.cells := shown_cells dig s
  have pool : (s.shown dig).pool = s.pool := rfl
  unfold Shown.after at closes
  rw [cells, pool, r] at paid closes
  refine ⟨rfl, ?_, paid⟩
  rw [← closes]
  unfold Ranged.shown
  rw [trades_ranges]

/-- **After a leg that is taken every range can leave.** `s` came about by any run from a pool with nothing in it. The leg's commitment is of `u`, which is `s` after
the orders; and from `u` each range of `s` leaves by two acts of its owner's, with its liquidity at the price there, what was put aside for it, and its fees by
the division that the receiver made. -/
theorem every_range_leaves_after_a_leg (nb : ¬ Broken H Q) {dig : List Range → Dg} {t post : Dg} (ht : (termsOf t).Ok) {p : Nat} (lo : bottom ≤ p) (hi : p < top)
    {s : Ranged} {a : Int × Int} (runs : Runs (termsOf t) (start p) a s) (live : s.Live) (asked : (s.shown dig).In H Q) (sized : (s.shown dig).Sized)
    {outs : List Word} {v : Shown} {ks : List Slip} (h : Taken H Q t ((s.shown dig).root H) post outs v ks) {r : Range} (there : r ∈ s.ranges) :
    ∃ u, u = (s.trades (termsOf t) (ks.map orderOf)).1 ∧ post = (u.shown dig).root H ∧ (u.cells = (replay (termsOf t) (s.pool, s.cells) (ks.map orderOf)).1.2) ∧
      ∃ l m x y, u.ranges = l ++ r :: m ∧ Step (termsOf t) u (0, 0) x ∧ Step (termsOf t) x (-((r.all u).1 : Int), -((r.all u).2 : Int)) y ∧ y.ranges = l ++ m ∧
        y.reserves.sol.held + (r.all u).1 = u.reserves.sol.held ∧ y.reserves.token.held + (r.all u).2 = u.reserves.token.held := by
  have g := runs.good ht (start_good lo hi)
  obtain ⟨_, e, _⟩ := leg_is_trades nb g live asked sized h
  obtain ⟨b, runs'⟩ := trades_runs ht (ks.map orderOf) runs g live
  refine ⟨_, rfl, e, by rw [replay_trades ht _ g live], ?_⟩
  exact every_range_leaves ht lo hi runs' (by rw [trades_ranges]; exact there)

/-- Every `(left, right)` block pair hashed to form `v.root H`. -/
def shownHashInputs (H : Comp) (v : Shown) : List (Dg × Dg) :=
  let pr := poolRoot H v.pool
  let gr := chain H (v.grown.map dgOfGrown)
  (pr, gr) :: (H pr gr, v.ranges) :: (H (H pr gr) v.ranges, rangesTag) ::
    (poolHashInputs H v.pool ++ chainPairs H Dg.zero (v.grown.map dgOfGrown))

theorem shownIn_of_asked {H : Comp} {Q : Asked} {v : Shown}
    (h : ∀ a b, (a, b) ∈ shownHashInputs H v → Q a b) :
    v.In H Q :=
  ⟨poolIn_of_asked fun a b m =>
     h a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))),
   chainIn_of_pairs fun a b m =>
     h a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ m)))),
   h _ _ List.mem_cons_self,
   h _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
   h _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem shown_is_of_asked (nb : ¬ Broken H Q) {u v : Shown}
    (hu : ∀ a b, (a, b) ∈ shownHashInputs H u → Q a b)
    (hv : ∀ a b, (a, b) ∈ shownHashInputs H v → Q a b)
    (su : u.Sized) (sv : v.Sized) (e : u.root H = v.root H) :
    u = v :=
  shown_is nb (shownIn_of_asked hu) (shownIn_of_asked hv) su sv e

/-- Construct a `Taken` leg certificate from an accepted pool proof, hash-oracle coverage, and matching replay. -/
theorem taken_of_accepted {H : Comp} {Q : Asked} {t pre post : Dg} {n d0 d1 : Word} {v : Shown} {ks : List Slip}
    (hshown : ∀ a b, (a, b) ∈ shownHashInputs H v → Q a b)
    (hsized : v.Sized) (hopens : v.root H = pre)
    (hcanon : ∀ k ∈ ks, k.Canon)
    (hblocks : ∀ a b, (a, b) ∈ chainPairs H Dg.zero (flat ks) → Q a b)
    (hpaid : (replay (termsOf t) (v.pool, v.cells) (ks.map orderOf)).2 = ks.map paidOf)
    (hproved : Accepted H Q (poolRoot H v.pool) t (poolRoot H (v.after (termsOf t) ks).pool)
      (n :: d0 :: d1 :: (chain H (flat ks)).words))
    (hcloses : (v.after (termsOf t) ks).root H = post) :
    Taken H Q t pre post (n :: d0 :: d1 :: (chain H (flat ks)).words) v ks :=
  ⟨shownIn_of_asked hshown, hsized, hopens, hcanon, chainIn_of_pairs hblocks, hpaid,
    ⟨n, d0, d1, rfl⟩, hproved, hcloses⟩

theorem leg_is_trades_of_accepted (nb : ¬ Broken H Q) {dig : List Range → Dg} {s : Ranged}
    (g : Good s) (live : checkRangedLive s = true)
    (asked : ∀ a b, (a, b) ∈ shownHashInputs H (s.shown dig) → Q a b)
    (sized : (s.shown dig).Sized) {t post : Dg} {n d0 d1 : Word} {v : Shown} {ks : List Slip}
    (hshown : ∀ a b, (a, b) ∈ shownHashInputs H v → Q a b)
    (hsized : v.Sized) (hopens : v.root H = (s.shown dig).root H)
    (hcanon : ∀ k ∈ ks, k.Canon)
    (hblocks : ∀ a b, (a, b) ∈ chainPairs H Dg.zero (flat ks) → Q a b)
    (hpaid : (replay (termsOf t) (v.pool, v.cells) (ks.map orderOf)).2 = ks.map paidOf)
    (hproved : Accepted H Q (poolRoot H v.pool) t (poolRoot H (v.after (termsOf t) ks).pool)
      (n :: d0 :: d1 :: (chain H (flat ks)).words))
    (hcloses : (v.after (termsOf t) ks).root H = post) :
    v = s.shown dig ∧ post = ((s.trades (termsOf t) (ks.map orderOf)).1.shown dig).root H ∧
      (s.trades (termsOf t) (ks.map orderOf)).2 = ks.map paidOf :=
  leg_is_trades nb g (checkRangedLive_ok live) (shownIn_of_asked asked) sized
    (taken_of_accepted hshown hsized hopens hcanon hblocks hpaid hproved hcloses)

#assert_std_axioms replay_trades trades_runs shown_is leg_is_trades every_range_leaves_after_a_leg
  shownIn_of_asked shown_is_of_asked taken_of_accepted leg_is_trades_of_accepted

end PanZk.Zkvm.ProofFission.Clmm

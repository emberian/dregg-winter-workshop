-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenAside
import PanZk.Zkvm.ProofFission.ClmmRangeLeg

/-! A frozen range gets the lamports of a full burn and collection at the settled price.
The two products are rounded separately, for the pool. Its id survives a move to the aside tree. -/
namespace PanZk.Zkvm.FrozenRange
open ProofFission.Clmm

set_option autoImplicit false

/-- Both terms are in Q64.64 before multiplication. Zero liquidity leaves only the debt. -/
def amount (price : Nat) (cs : List Cell) (r : Range) : Nat :=
  r.lamports + r.liq * (max r.lo (min price r.hi) - r.lo) / Q +
    r.liq * (inside cs r.lo r.hi - r.seen) / Q

theorem burn_and_collect (s : Ranged) (r : Range) : amount s.price s.cells r = (r.all s).1 := rfl

private theorem total (p : Nat) (cs : List Cell) (rs : List Range) (ends : ∀ r ∈ rs, r.lo ≤ r.hi) :
    ((load (amount p cs) rs : Nat) : Rat) ≤ worth (solOf p) rs + worth (dues cs) rs := by
  induction rs with
  | nil => simp [load, worth]; grind
  | cons r rs ih =>
    have e := ends r List.mem_cons_self
    have rest := ih fun q h => ends q (List.mem_cons_of_mem _ h)
    let z := { r with liq := r.liq - r.liq }
    have a := solOf_split (p := p) e (Nat.le_refl r.liq) z ⟨rfl, rfl, rfl⟩
    have b := solOf_nonneg (r := z) p e
    have c : ((earned cs r : Nat) : Rat) + (r.lamports : Rat) ≤ dues cs r := by
      have := rat_floor (a := r.liq * (inside cs r.lo r.hi - r.seen)) Q_pos
      unfold earned dues
      grind
    have eq : amount p cs r = r.lamports + (comes r.liq r.lo r.hi p).1 + earned cs r := rfl
    simp only [load, worth, eq, Rat.natCast_add]
    grind

/-- The invariants preserved by all pool operations cover all owners simultaneously. -/
theorem all_covered {s : Ranged} (g : Good s) :
    load (amount s.price s.cells) s.ranges ≤ s.reserves.lamports + s.reserves.fees := by
  have bound := total s.price s.cells s.ranges fun r m => Nat.le_of_lt (g.ends r m).some_
  have sol := g.sol
  have fees := g.fees
  apply Rat.natCast_le_natCast.1
  rw [Rat.natCast_add]
  grind

/-- One and a half lamports of principal and three quarters in fees both round down. -/
theorem fractional :
    amount (Q + Q / 2) [⟨Q, Q / 2⟩, ⟨2 * Q, Q⟩] ⟨1, Q, 2 * Q, 3, Q / 4, 7, 0⟩ = 8 ∧
    amount Q [] ⟨1, Q, 2 * Q, 0, Q, 4, 0⟩ = 4 := by decide

open SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (le)

/-- The four blocks of a range, including the action counter. -/
structure Position where
  id : Word
  owner : Dg
  data : Range
  acts : Word

def Position.blocks (p : Position) : List Dg :=
  let r := p.data
  [p.owner, ⟨p.id, w64 r.liq, w64 r.lamports, w64 r.tokens⟩, ⟨lowW r.lo, highW r.lo, lowW r.hi, highW r.hi⟩,
    ⟨lowW r.seen, highW r.seen, p.acts, 0#64⟩]

def key (program : BitVec 384) (terms : Dg) (asset : Word) : Dg :=
  FrozenAside.framed "solana-squared.vk.fissioned-clmm/v1" [le 48 program.toNat, le 32 terms.nat ++ le 8 asset.toNat]

def ranges (H : Comp) (active over : Dg) (next count : Word) :=
  H (H active ⟨next, count, 0#64, 0#64⟩) over

def shownActive (H : Comp) (pool : ClmmPool) (growth : List Nat) (ps : List Position) (next : Word) (over : Dg) : Shown :=
  ⟨pool, growth, ranges H (chain H (ps.flatMap Position.blocks)) over next (w64 ps.length)⟩

def asideOver (p : Position) (path : List Dg) : Dg :=
  FrozenAside.root ⟨p.id, 0#64, 0#64, 0#64⟩ (p.blocks.flatMap FrozenAside.bytes) path

/-- The active list and closed positions use the same id space. -/
inductive Due (H : Comp) (p : Position) : Dg → Nat → Prop where
  | active (pool : ClmmPool) (growth : List Nat) (ps : List Position) (next : Word) (over : Dg)
      (there : p ∈ ps) (paired : growth.length = pool.ticks.length) :
      Due H p ((shownActive H pool growth ps next over).root H) (amount pool.spot.price (shownActive H pool growth ps next over).cells p.data)
  | aside (base active : Dg) (next count : Word) (path : List Dg) (empty : p.data.liq = 0) :
      Due H p (H (H base (ranges H active (asideOver p path) next count)) rangesTag) p.data.lamports

#assert_std_axioms burn_and_collect all_covered fractional
end PanZk.Zkvm.FrozenRange

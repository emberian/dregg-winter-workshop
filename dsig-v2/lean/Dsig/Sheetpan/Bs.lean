import Dsig.Sheetpan.Gates

/-!
# `Dsig.Sheetpan.Bs`: the BinExtShout finals of the SFR2 prefix

The rows `dsig-sheetpan` registers in its `main` segment to finish the three
BinExtShout reductions of an SFR2 child (`standard_bs.rs` `finish`), once a
recorder has wired their round chains and transcript cells:

    k_final    = t_val * e_val
    prod_final = eq(tau_i, r_i) * Π prod_finals
    oh_final   = (eq(tau_m, z_m) + Π tau_m Π z_m) * eq(tau_i2, z_i) * hot(oh_finals, beta)
    ind_target = Σ_k gamma^k x_k,   x = prod_finals ++ oh_finals

`eq(x, y) = Π (1 + x_j + y_j)`. The first factor of `oh_final` is the
equality polynomial over the three digit bits with the absent digit `111`
removed. `hot` is the one-hot polynomial of `lookup.rs` `one_hot_poly`:
`e1 + beta (e2 + beta (bit0 + beta bit1))` with `e1 = 1 + oh_0 + … + oh_3`,
`e2 = Σ_(i<j<4) oh_i oh_j`, `bit0 = oh_4 + oh_1 + oh_3`,
`bit1 = oh_5 + oh_2 + oh_3`. The indicator target lands in slot `indTarget`,
where the inner target reads it.

`Dsig.Sheetpan.BsSound.finals` states what every satisfying table holds;
`Dsig.Sheetpan.BsSound.verifies` that it finishes `Dsig.Spine.BinExtShout.verify`.

Parameter words: `0` t_val, `1` e_val, `2` k_final, `3` prod_final,
`4` oh_final, `5` beta, `6` gamma, `7 .. 14` the seven product finals,
`14 .. 20` the six one-hot finals, `20 .. 30` tau_i, `30 .. 40` r_i,
`40 .. 43` tau_m, `43 .. 53` tau_i2, `53 .. 66` z (the first three are
z_m, the rest z_i). Segment 0 of the piece is `main`.
-/

namespace Dsig.Sheetpan.Bs

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates

set_option autoImplicit false

/-- The first scratch slot. -/
def base : Nat := 6000
/-- The slot of the indicator target. -/
def indTarget : Nat := base + 99

def tVal : Ex := P 0
def eVal : Ex := P 1
def kFinal : Ex := P 2
def prodFinal : Ex := P 3
def ohFinal : Ex := P 4
def beta : Ex := P 5
def gamma : Ex := P 6
def prodFinals : List Ex := (List.range 7).map fun i => P (7 + i)
def ohFinals : List Ex := (List.range 6).map fun i => P (14 + i)
def oh (i : Nat) : Ex := P (14 + i)
def tauI : List Ex := (List.range 10).map fun i => P (20 + i)
def rI : List Ex := (List.range 10).map fun i => P (30 + i)
def tauM : List Ex := (List.range 3).map fun i => P (40 + i)
def tauI2 : List Ex := (List.range 10).map fun i => P (43 + i)
def zM : List Ex := (List.range 3).map fun i => P (53 + i)
def zI : List Ex := (List.range 10).map fun i => P (56 + i)

/-! The parts in registration order, with the scratch slot each starts at. -/

def valEq : List TRow × SL := eqRows tauI rI base
def products : List TRow × SL := prodRows prodFinals (base + 9)
def all : List TRow × SL := eqRows tauM zM (base + 15)
def absent : List TRow × SL := prodRows (tauM ++ zM) (base + 17)
def rowsEq : List TRow × SL := eqRows tauI2 zI (base + 22)
def mask : Nat := base + 31

/-- `one_hot_poly`'s rows, from slot `base + 32`. -/
def hotRows : List TRow :=
  [gate (sl [oh 0]) (sl [oh 1, oh 2, oh 3]) (sl []) (base + 32),
   gate (sl [oh 1]) (sl [oh 2, oh 3]) (sl []) (base + 33),
   gate (sl [oh 2]) (sl [oh 3]) (sl []) (base + 34),
   gate (sl [beta]) (sl [oh 5, oh 2, oh 3]) (sl []) (base + 35),
   gate (sl [beta]) (sl [oh 4, oh 1, oh 3, .lit (base + 35)]) (sl []) (base + 36),
   gate (sl [beta]) (sl [.lit (base + 32), .lit (base + 33), .lit (base + 34), .lit (base + 36)])
     (sl []) (base + 37)]

def hot : SL := ([oh 0, oh 1, oh 2, oh 3, .lit (base + 37)], one)

/-- The Horner chain from the last one-hot final down to the second product final. -/
def ind : List TRow × SL :=
  horner gamma ((prodFinals.tail ++ ohFinals.take 5).reverse) (sl [oh 5]) (base + 38)

def rows : List TRow :=
  [check (sl [tVal]) (sl [eVal]) (sl [kFinal])] ++ valEq.1 ++ products.1 ++
  [check valEq.2 products.2 (sl [prodFinal])] ++ all.1 ++ absent.1 ++ rowsEq.1 ++
  [gate (all.2.1 ++ absent.2.1, Limbs.xor all.2.2 absent.2.2) rowsEq.2 (sl []) mask] ++
  hotRows ++ [check (sl [.lit mask]) hot (sl [ohFinal])] ++ ind.1 ++
  [gate (sl [gamma]) ind.2 (sl [prodFinals.headD 0]) indTarget]

def region : TRegion :=
  { seg := 0, laneVars := 4, slotVars := 9, tailEnd := some 0, rows := ofList rows }

def template : Tmpl := .one (.region region)

/-- The scratch rows stay below the indicator target. -/
example : base + 38 + 11 ≤ indTarget := by decide

-- The row list nests logarithmically (`lean_piece.rs` decodes at most 64 levels).
#guard manyDepth (ofList rows) ≤ 10

end Dsig.Sheetpan.Bs

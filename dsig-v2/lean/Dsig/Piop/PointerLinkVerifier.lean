-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkRust
import Dsig.Piop.PointerLinkPowers
import Dsig.Piop.PointerLinkParts
import Dsig.Piop.TwistNodes
import Dsig.Piop.TwistSharedAlg
import Dsig.Piop.TwistSharedStages
import Dsig.Spine.Batch

/-!
# `Dsig.Piop.PointerLinkVerifier` — the pointer link's verifier, as `verify_in` runs it, for one part and one host

A model of `PointerLinkCo::verify_in` (`crates/dsig-slab/src/pointer_link.rs`) in the shape every
recursion and circuit consumer builds: a **bound** link (`PointerLinkCo::bound`), an **indexed**
target of **one part** (`LinkTarget { parts: vec![part], indexed: true }`), **one host**, and a
claim batch per segment (not `shared_batches`). The consumers: the slab circuit's shout tables
(`SlabCircuit::lookup_co`), the cycle's wrap key lookup (`transition::wrap::successor`), and the
step's canopy lookup (`circuit_layout`, `LinkTarget::words`).

**Tables** (`One.Tables`): the words of the part segment, the host segment and the pointer segment.
A segment's bit table is bit `i % 64` of word `i / 64` (`One.bits`); every claim the verifier
returns is on the multilinear extension of a segment's bit table at a point of the segment.

**Prover** (`One.Prover`): every message as a function of the challenges drawn before it, in the
order `prove_in` sends them.

**Challenges** (`Shape.c1` … `Shape.N`, in the order `verify_in` draws them): `τ_b` (6), the
coin of `γ` (`γ_c` is its power `c`: the columns, then the address, `K = C + 1` coordinates), the host's row point `τ` (`n = pv + m`), its
weight `μ`, its mirror weights `α` (`d`, one per chunk) · the index rounds `r` (`w`) · the target
batch's `β` and rounds (`tv - wk`) · `λ, λ2` (`draw_row_coins`, after the shares) · the row rounds
(`n`) · the host batch's `β` and rounds (`st`) · the pointer batch's `β` and rounds (`6`).

**Verifier** (`V.Accepts`): the checks of `verify_in`, in order:

* `ChkI`: the index sum-check from `rv` (degree 2, `w` rounds) ends at `access · M(r)`, with
  `M(r) = eq(r_≥wk, 0) t + γ_a idx~(r)` (`entry_eval` for one part at `first = 0`), `t` the one value
  the prover sends for the part: its columns at the entry point, combined by `γ`;
* `ChkT`: the target batch of that one claim: from `t`, degree 2 over the part's free variables, ends
  at `value · Σ_c γ_c eq(column_point_c, x)` (`verify_batch_in`, `TargetPart::column_point`);
* `ChkS`: the host's shares are `(access, rv)`;
* `ChkR`: the row sum-check from `row_target` (degree `max(d + 2, 3)`, `n` rounds) ends at
  `row_summand(vals) · eq(τ, point)`;
* `ChkH`: the host batch of two claims: the gather of `en` over the ports at `ρ`, and the gathers of
  the coordinates combined by `γ` (`row_claims`, `Gather`);
* `ChkP`: the pointer batch: each chunk's two forms at `r_i ++ tail_i` and `(1 + r_i) ++ tail_i`.

Each formula is in its model form (`1 - x` for `1 ^ x`, `mle` of a weight table for its closed form,
`rlc` for the Horner sum); `PointerLinkRust` proves the Rust forms equal to them in characteristic 2,
and `PanZk.Zkvm.TransparentLinksSound` proves the transparent verifier program computes them.

**The error** (`errorNumerator`). Stage 1 costs `6 + K + n + 1 + d + 2w`, counted round by round in
`verify_in`'s coin order: `τ` and `α` are drawn before `r`, so the batched mirror defect is a grid
test over `(τ, μ, α, r)` with degrees `1, 0, 1, 2`, run beside the lookup's grid test over the coins
and beside the index sum-check. The earlier counted form was `(6 + K + n + 1 + 2w) + (2w + n + d)`.

`V.ClaimsHold`: the three claims `verify_in` returns hold on the segments' extensions (`Layout::lift`
places a segment in the table; that step is the caller's).

**The relation** (`One.Good`): every port of every lane holds in its pointer word a pointer `σ < 2^w`
whose every chunk is one-hot, and every enabled port (bit 0 of its `en` word) reads the entry `σ`:
its value words are the entry's columns (the zero record past the part) and its address word is `σ`.

**The theorem.** This file is the model. `PointerLinkOneChain.chain_sound`: the verifier as twelve
reductions (`Dsig.Spine.IntMulSound.Red`), sound round by round. `PointerLinkOneEnd.pointer_link_sound`:
the counted bound `errorNumerator / |S|` as its corollary; `PointerLinkOneBinExt`: over `GF(2^320)`,
with an instance. The identities are in `PointerLinkOneTrue` and `PointerLinkOneSound`.

**Not modelled.** Several hosts or parts, `shared_batches` (SemVM's links), targets that are not
indexed, the description `bind` absorbs when the link is not bound, Fiat-Shamir (challenges are the
coordinates of `u`), and the proof-shape checks (a round of the wrong length is a rejected round
here, `scRunNodes`; the row values are read at fixed positions).
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false

open Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. The shape -/

/-- A pointer link with one indexed part and one host. -/
structure Shape where
  /-- `TargetPart::entry_vars`. -/
  wk : Nat
  /-- `TargetPart::slot_vars`. -/
  sv : Nat
  /-- Variables of the part's segment. -/
  tv : Nat
  /-- `TargetPart::columns`: the bit offset of each column's word for entry `0`. -/
  cols : List Nat
  /-- The pointer's chunk widths (`PointerLinkCo::chunk_widths`), low chunk first. -/
  ws : List Nat
  /-- `LinkHost::lane_vars`. -/
  m : Nat
  /-- `LinkHost::stride_vars`. -/
  st : Nat
  /-- `LinkHost::port_vars`. -/
  pv : Nat
  /-- `LinkHost::ports`: the `en` word, the value words, the address word. -/
  ports : List (Nat × List Nat × Nat)

namespace Shape

variable (L : Shape)

/-- Columns. -/
def C : Nat := L.cols.length
/-- Coordinates: the columns, then the address. -/
def K : Nat := L.C + 1
/-- Ports. -/
def P : Nat := L.ports.length
/-- Row variables: the port variables, then the lane variables. -/
def n : Nat := L.pv + L.m
/-- Chunks. -/
def d : Nat := L.ws.length
/-- Entry variables: the pointer's bits. -/
def w : Nat := L.ws.sum
/-- `PointerLinkCo::row_degree`. -/
def D : Nat := max (L.d + 2) 3
/-- Free variables of the part's batch. -/
def ft : Nat := L.tv - L.wk
/-- Width of chunk `i`. -/
def wd (i : Nat) : Nat := L.ws.getD i 0
/-- `PointerLinkCo::chunk_shift`: the first bit of `σ` that chunk `i` covers. -/
def sh (i : Nat) : Nat := (L.ws.take i).sum
/-- `PointerLinkCo::chunk_offset`: the first bit of chunk `i` in the pointer word. -/
def off (i : Nat) : Nat := ((L.ws.take i).map (2 ^ ·)).sum
/-- Words a lane of the host. -/
def lw : Nat := 2 ^ (L.st - 6)
def enW (p : Nat) : Nat := (L.ports.getD p (0, [], 0)).1
def valW (p : Nat) : List Nat := (L.ports.getD p (0, [], 0)).2.1
def addrW (p : Nat) : Nat := (L.ports.getD p (0, [], 0)).2.2
/-- Port `p`'s word for row column `col`: `en`, then the values, then the address
(`LinkPort::coord_words` after `en_word`). -/
def colW (p col : Nat) : Nat := ((L.enW p :: L.valW p) ++ [L.addrW p]).getD col 0
/-- Column `c`'s bit offset. -/
def base (c : Nat) : Nat := L.cols.getD c 0

/-- What `PointerLinkCo::new`, `check` and `TargetPart::fits` require of this shape, with the
chunk layout `chunk_widths` produces (offsets aligned to their widths). -/
structure Valid : Prop where
  sv6 : 6 ≤ L.sv
  fits : L.sv + L.wk ≤ L.tv
  cols_ne : L.cols ≠ []
  col64 : ∀ c, c < L.C → L.base c % 64 = 0
  colTop : ∀ c, c < L.C → L.base c < 2 ^ L.tv
  colSlot : ∀ c, c < L.C → L.base c % 2 ^ L.sv + 64 ≤ 2 ^ L.sv
  colEntry : ∀ c, c < L.C → L.base c / 2 ^ L.sv % 2 ^ L.wk = 0
  ws_ne : L.ws ≠ []
  wsum : L.w = max L.wk 1
  w32 : L.w ≤ 32
  wd6 : ∀ i, i < L.d → L.wd i ≤ 6
  chunks64 : (L.ws.map (2 ^ ·)).sum ≤ 64
  aligned : ∀ i, i < L.d → L.off i % 2 ^ L.wd i = 0
  st6 : 6 ≤ L.st
  ports_ne : L.ports ≠ []
  pvP : L.P ≤ 2 ^ L.pv
  valLen : ∀ p, p < L.P → (L.valW p).length = L.C
  words : ∀ p col, p < L.P → col < L.K + 1 → L.colW p col < L.lw

/-! ## 2. The challenge layout -/

def oτ (_ : Shape) : Nat := 7
def oμ : Nat := L.oτ + L.n
def oα : Nat := L.oμ + 1
/-- End of the coins `bind` draws. -/
def c1 : Nat := L.oα + L.d
/-- End of the index rounds. -/
def c2 : Nat := L.c1 + L.w
/-- End of the target batch. -/
def c3 : Nat := L.c2 + 1 + L.ft
/-- End of `λ, λ2` and the row rounds. -/
def c4 : Nat := L.c3 + 2 + L.n
/-- End of the host batch. -/
def c5 : Nat := L.c4 + 1 + L.st
/-- End of the pointer batch: every challenge. -/
def N : Nat := L.c5 + 7

end Shape

/-! ## 3. Tables and the relation -/

/-- The committed words: the part segment, the host segment, the pointer segment. -/
structure Tables where
  tW : Nat → Nat
  hW : Nat → Nat
  pW : Nat → Nat

/-- The bit table of a segment of words. -/
def bits {R : Type} [LawfulCommRing R] (W : Nat → Nat) (i : Nat) : R := bitVal ((W (i / 64)).testBit (i % 64))

variable (L : Shape) (T : Tables)

/-- Word `q` of lane `u` of the host. -/
def hostWord (u q : Nat) : Nat := T.hW (q + L.lw * u)

/-- What port `p` of lane `u` reads: its value words, then its address word. -/
def portTuple (p u : Nat) : List Nat :=
  (L.valW p).map (fun q => hostWord L T u q) ++ [hostWord L T u (L.addrW p)]

/-- Entry `j` of the target with its address: the part's columns (the zero record past the
part, an entry of no part), then `j`. -/
def entryTuple (j : Nat) : List Nat :=
  (if j < 2 ^ L.wk then L.cols.map (fun b => T.tW ((b + j * 2 ^ L.sv) / 64)) else List.replicate L.C 0) ++ [j]

/-- The pointer word of row `x = p + 2^pv · u`. -/
def ptrWord (x : Nat) : Nat := T.pW x

/-- **The relation.** Every port of every lane holds a pointer `σ < 2^w` whose chunk `i` is the
one-hot pattern of `σ`'s bits `sh_i .. sh_i + w_i` at bits `off_i .. off_i + 2^w_i` of its pointer
word, and an enabled port reads entry `σ`. -/
def Good : Prop :=
  ∀ u, u < 2 ^ L.m → ∀ p, p < L.P → ∃ σ, σ < 2 ^ L.w ∧
    (∀ i, i < L.d → ∀ v, v < 2 ^ L.wd i →
      (ptrWord T (p + 2 ^ L.pv * u)).testBit (L.off i + v) = decide (v = σ / 2 ^ L.sh i % 2 ^ L.wd i)) ∧
    ((hostWord L T u (L.enW p)).testBit 0 = true → portTuple L T p u = entryTuple L T σ)

/-! ## 4. The prover -/

/-- A prover strategy for one part and one host: every message as a function of the challenges
drawn before it. -/
structure Prover (R : Type) where
  rv : List R → R
  idx : List R → List R
  /-- The part's columns at the entry point, combined by `γ`: one value. -/
  tval : List R → R
  access : List R → R
  tb : List R → List R
  tbv : List R → R
  shares : List R → R × R
  row : List R → List R
  vals : List R → List R
  hb : List R → List R
  hbv : List R → R
  pb : List R → List R
  pbv : List R → R

/-! ## 5. The verifier -/

/-- The field elements of the low `k` bits of `a`. -/
def bitsPt {R : Type} [LawfulCommRing R] (a k : Nat) : List R := (List.range k).map (fun i => bitVal (a.testBit i))

namespace V

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (P : Prover R) (node : Nat → R)

/-! ### `bind` -/

def τb (u : List R) : List R := u.take 6
/-- The coordinates' weights: the powers of one coin. -/
def γ (u : List R) : List R := pows (u.getD 6 zero) L.K
def τ (u : List R) : List R := seg u L.oτ L.n
def μ (u : List R) : R := u.getD L.oμ zero
def α (u : List R) : List R := seg u L.oα L.d

/-! ### The index side -/

def rvM (u : List R) : R := P.rv (u.take L.c1)
def rI (u : List R) : List R := seg u L.c1 L.w
def runI (u : List R) : Option R :=
  scRunNodes node (fun pref => P.idx (u.take L.c1 ++ pref)) (fun _ => 2) [] (rvM L P u) (rI L u)
def tv (u : List R) : R := P.tval (u.take L.c2)
def acc (u : List R) : R := P.access (u.take L.c2)

/-- `entry_eval` for one part placed at entry `0`: the part's selector `eq(r_≥wk, 0)` times the
part's value, plus `γ_a idx~(r)` (`idx(j) = j` compressed by `τ_b`). -/
def mSent (u : List R) : R :=
  add (mul (mle (ind 0) ((rI L u).drop L.wk)) (tv L P u))
    (mul ((γ L u).getD L.C zero) (mle (compress (τb u)) (rI L u)))

/-- The index check: `reduced + access · M(r) = 0`, in characteristic 2 `reduced = access · M(r)`. -/
abbrev ChkI (u : List R) : Prop := runI L P node u = some (mul (acc L P u) (mSent L P u))

/-! ### The target batch -/

/-- `TargetPart::column_point` without its entry block: `τ_b`, then the column's word in the slot,
then its bits above the entries. -/
def colPt (u : List R) (c : Nat) : List R :=
  τb u ++ bitsPt (L.base c % 2 ^ L.sv / 64) (L.sv - 6) ++ bitsPt (L.base c / 2 ^ (L.sv + L.wk)) (L.tv - L.sv - L.wk)

def βt (u : List R) : R := u.getD L.c2 zero
def xt (u : List R) : List R := seg u (L.c2 + 1) L.ft
def runT (u : List R) : Option R :=
  scRunNodes node (fun pref => P.tb (u.take (L.c2 + 1) ++ pref)) (fun _ => 2) [] (tv L P u) (xt L u)
def tbv (u : List R) : R := P.tbv (u.take L.c3)
/-- `weight_eval` of the part's one claim: `Σ_c γ_c eq(column_point_c, x)`. -/
def wT (u : List R) : R := linComb zero ((List.range L.C).map fun c => mle (eqTab (colPt L u c)) (xt L u)) (γ L u)
/-- The target batch. Its batching challenge `βt` is drawn and, with one claim, not used. -/
abbrev ChkT (u : List R) : Prop := runT L P node u = some (mul (tbv L P u) (wT L u))
/-- The part's segment point: the free point with the entry point `r_<wk` spliced in at `slot_vars`. -/
def ptT (u : List R) : List R := (xt L u).take L.sv ++ (rI L u).take L.wk ++ (xt L u).drop L.sv

/-! ### The shares, `λ, λ2` and the row side -/

def shr (u : List R) : R × R := P.shares (u.take L.c3)
abbrev ChkS (u : List R) : Prop := (shr L P u).1 = acc L P u ∧ (shr L P u).2 = rvM L P u
def lam (u : List R) : R := u.getD L.c3 zero
def lam2 (u : List R) : R := u.getD (L.c3 + 1) zero
/-- Chunk `i`'s slice of the index point. -/
def ri (u : List R) (i : Nat) : List R := ((rI L u).drop (L.sh i)).take (L.wd i)

/-- `row_target`: `access + λ2 rv + λ live Σ_i α_i π(r_i)`, `live = Σ_{p < P} eq(τ_port, p)`. -/
def rowT (u : List R) : R :=
  rowTargetModel L.d (fun i => (α L u).getD i zero) (fun i => piW (ri L u i)) (lam L u) (lam2 L u)
    (shr L P u).1 (shr L P u).2 (sumTo (eqTab ((τ L u).take L.pv)) L.P)
def rpt (u : List R) : List R := seg u (L.c3 + 2) L.n
def runR (u : List R) : Option R :=
  scRunNodes node (fun pref => P.row (u.take (L.c3 + 2) ++ pref)) (fun _ => L.D) [] (rowT L P u) (rpt L u)
/-- The row values: `en`, the coordinates combined by `γ` (one value), the `d` chunk forms, the `d`
mirror forms. -/
def vals (u : List R) : List R := P.vals (u.take L.c4)
def vEn (u : List R) : R := (vals L P u).getD 0 zero
def vV (u : List R) : R := (vals L P u).getD 1 zero
def vCh (u : List R) (i : Nat) : R := (vals L P u).getD (2 + i) zero
def vMi (u : List R) (i : Nat) : R := (vals L P u).getD (2 + L.d + i) zero
/-- `row_summand`: `μ en (Π_i chunk_i + λ2 V) + λ Σ_i α_i chunk_i mirror_i`, `V` the combined
coordinate value. -/
def summ (u : List R) : R :=
  rowSummandModel L.d (μ L u) (vEn L P u)
    (vV L P u)
    ((List.range L.d).foldl (fun acc i => mul acc (vCh L P u i)) one)
    (fun i => (α L u).getD i zero) (vCh L P u) (vMi L P u) (lam L u) (lam2 L u)
abbrev ChkR (u : List R) : Prop := runR L P node u = some (mul (summ L P u) (mle (eqTab (τ L u)) (rpt L u)))

/-! ### The host batch -/

/-- `Gather` of row column `col` at the row point's port part `π` as a table over the free
variables `x = bit | word` of a lane: `eq(low, bit) Σ_{p < P} eq(π, p) [word = word_{p,col}]`, `low`
the zero point for `en` and `τ_b` for a coordinate. -/
def gatherTab (u : List R) (col x : Nat) : R :=
  mul (if col = 0 then (if x % 64 = 0 then one else zero) else eqTab (τb u) (x % 64))
    (sumTo (fun p => if x / 64 = L.colW p col then eqTab ((rpt L u).take L.pv) p else zero) L.P)

def βh (u : List R) : R := u.getD L.c4 zero
def xh (u : List R) : List R := seg u (L.c4 + 1) L.st
def runH (u : List R) : Option R :=
  scRunNodes node (fun pref => P.hb (u.take (L.c4 + 1) ++ pref)) (fun _ => 2) []
    (Spine.rlc (βh L u) [vEn L P u, vV L P u]) (xh L u)
def hbv (u : List R) : R := P.hbv (u.take L.c5)
/-- The gathers of the `K` coordinates at `x`, combined by `γ`: the weight of the host's value claim. -/
def wV (u : List R) : R := linComb zero ((List.range L.K).map fun c => mle (gatherTab L u (1 + c)) (xh L u)) (γ L u)
/-- `weight_eval` of the host's two claims, `en` and the combined coordinates. -/
def wH (u : List R) : R := Spine.rlc (βh L u) [mle (gatherTab L u 0) (xh L u), wV L u]
abbrev ChkH (u : List R) : Prop := runH L P node u = some (mul (hbv L P u) (wH L u))
/-- The host's segment point: the lane bits and words, then the row point's lane part `ρ`. -/
def ptH (u : List R) : List R := xh L u ++ (rpt L u).drop L.pv

/-! ### The pointer batch -/

/-- The low bits of chunk `i`'s block in the pointer word: `off_i >> w_i` on `6 - w_i` bits. -/
def tail (i : Nat) : List R := bitsPt (L.off i / 2 ^ L.wd i) (6 - L.wd i)

/-- The `2d` points: chunk `i` at `r_i ++ tail_i`, its mirror at `(1 - r_i) ++ tail_i`. -/
def ptrPts (u : List R) : List (List R) :=
  (List.range L.d).flatMap fun i => [ri L u i ++ tail L i, mirrorPt (ri L u i) ++ tail L i]
def ptrVals (u : List R) : List R :=
  (List.range L.d).flatMap fun i => [vCh L P u i, vMi L P u i]

def βp (u : List R) : R := u.getD L.c5 zero
def xp (u : List R) : List R := seg u (L.c5 + 1) 6
def runP (u : List R) : Option R :=
  scRunNodes node (fun pref => P.pb (u.take (L.c5 + 1) ++ pref)) (fun _ => 2) [] (Spine.rlc (βp L u) (ptrVals L P u))
    (xp L u)
def pbv (u : List R) : R := P.pbv (u.take L.N)
def wP (u : List R) : R := Spine.rlc (βp L u) ((ptrPts L u).map fun pt => mle (eqTab pt) (xp L u))
abbrev ChkP (u : List R) : Prop := runP L P node u = some (mul (pbv L P u) (wP L u))
/-- The pointer segment's point: the bit point, then the row point. -/
def ptP (u : List R) : List R := xp L u ++ rpt L u

/-! ### The verdict and the claims -/

/-- **The verifier accepts** (`verify_in` returns `Ok`). -/
abbrev Accepts (u : List R) : Prop :=
  ChkI L P node u ∧ ChkT L P node u ∧ ChkS L P u ∧ ChkR L P node u ∧ ChkH L P node u ∧ ChkP L P node u

/-- **The claims it returns hold**: the part, the host and the pointer segment's extensions at
their points are the values sent. -/
abbrev ClaimsHold (u : List R) : Prop :=
  tbv L P u = mle (bits T.tW) (ptT L u) ∧ hbv L P u = mle (bits T.hW) (ptH L u) ∧
    pbv L P u = mle (bits T.pW) (ptP L u)


/-- The three segment claims before the caller lifts their points into the
global table. The order is target, host, pointer. -/
abbrev Claims (F : Type) := (List F × F) × (List F × F) × (List F × F)

def output (u : List R) : Claims R :=
  ((ptT L u, tbv L P u), (ptH L u, hbv L P u), (ptP L u, pbv L P u))

/-- Reject a failed sum-check before comparing its terminal value. -/
def finalMatches {F : Type} [LawfulField F] [DecidableEq F] (run : Option F) (rhs : F) : Bool :=
  match run with
  | none => false
  | some x => decide (add x rhs = zero)

theorem finalMatches_eq_true {F : Type} [LawfulField F] [DecidableEq F] (h2 : Char2 F)
    (run : Option F) (rhs : F) :
    finalMatches run rhs = true ↔ run = some rhs := by
  cases run <;> simp [finalMatches, Shared.V.add_eq_zero_char2 h2]

/-- Replay the non-shared, single-host branch on the decoded messages. The
prover supplies no table oracle. Only the caller can settle the returned claims. -/
def verifyIn (u : List R) : Option (Claims R) :=
  if finalMatches (runI L P node u) (mul (acc L P u) (mSent L P u)) &&
     finalMatches (runT L P node u) (mul (tbv L P u) (wT L u)) &&
     (decide (add (shr L P u).1 (acc L P u) = zero) && decide (add (shr L P u).2 (rvM L P u) = zero)) &&
     finalMatches (runR L P node u) (mul (summ L P u) (mle (eqTab (τ L u)) (rpt L u))) &&
     finalMatches (runH L P node u) (mul (hbv L P u) (wH L u)) &&
     finalMatches (runP L P node u) (mul (pbv L P u) (wP L u))
  then some (output L P u) else none

theorem verifyIn_checks (h2 : Char2 R) (u : List R) (out : Claims R) (h : verifyIn L P node u = some out) :
    ChkI L P node u ∧ ChkT L P node u ∧ ChkS L P u ∧ ChkR L P node u ∧
      ChkH L P node u ∧ ChkP L P node u ∧ output L P u = out := by
  unfold verifyIn at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, finalMatches_eq_true h2, decide_eq_true_eq, Shared.V.add_eq_zero_char2 h2] at hs
    obtain ⟨⟨⟨⟨⟨hi, ht⟩, he⟩, hr⟩, hh⟩, hp⟩ := hs
    exact ⟨hi, ht, he, hr, hh, hp, Option.some.inj h⟩
  · contradiction

theorem verifyIn_accepts (h2 : Char2 R) (u : List R) (out : Claims R) (h : verifyIn L P node u = some out) :
    Accepts L P node u ∧ output L P u = out := by
  obtain ⟨hi, ht, hs, hr, hh, hp, he⟩ := verifyIn_checks L P node h2 u out h
  exact ⟨⟨hi, ht, hs, hr, hh, hp⟩, he⟩

/-- Full-table replay. Reject a short challenge vector or malformed row
before checking the three returned points against the opened segment bits. -/
def receiveOpened (u : List R) : Bool :=
  decide (u.length = L.N) && decide ((vals L P u).length = 2 + 2 * L.d) &&
    match verifyIn L P node u with
    | none => false
    | some out =>
      decide (out.1.2 = mle (bits T.tW) out.1.1) &&
      decide (out.2.1.2 = mle (bits T.hW) out.2.1.1) &&
      decide (out.2.2.2 = mle (bits T.pW) out.2.2.1)

end V

/-! ## 6. The error -/

/-- The soundness-error numerator, stage by stage, in `verify_in`'s coin order: the coins and the
index rounds (`6 + C + n + 1 + d` for the coins, `γ`'s one coin counting `C = K - 1`, `2w` for the index rounds), the target batch (one
claim), `λ, λ2`, the row sum-check, the host batch (two claims) and the pointer batch. -/
def errorNumerator (L : Shape) : Nat :=
  (6 + L.C + L.n + 1 + L.d) + 2 * L.w + 2 * L.ft + 2 + L.D * L.n + (1 + 2 * L.st)
    + ((2 * L.d - 1) + 2 * 6)

end One

end Dsig.Piop.PointerLink

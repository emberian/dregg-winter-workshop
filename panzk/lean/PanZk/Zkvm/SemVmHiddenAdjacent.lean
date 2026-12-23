-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenAligned
import PanZk.Zkvm.SemVmLinkChecks

/-! # `PanZk.Zkvm.SemVmHiddenAdjacent` — the adjacent link's verifier as a program, and its bound

`AdjacentLinkCo::verify_in` (`dsig_slab::adjacent_link`) checks every static link of `sem_vm`: a
region's adjacent ports against its next lane, its lookup calls with no active target against the
empty table, its table reads against their public tables and its static groups against their
source regions. The hosts of one segment are one *group*. `bind` draws `τ_b` (6 coins), `γ` (as
many as the widest record) and, per group, a row point `τ` of `pv + m` coordinates and one weight
`μ_k` per host (two for a chain host). Then, per group (`verify_group`):

1. the shift check, a degree-3 sum-check over the group's rows from the claim `0`, ends at
   `pt = (π, ρ)`; the prover sends `[en~, P~, N~]` per host (`E~` too for a chain host); the
   verifier multiplies `en (P + N)` and `E (en + δ₀)` (one hidden product each) and checks the
   reduced claim against `eq(τ, pt) Σ μ_k en_k (P_k + N_k) + eq(τ_u, ρ) Σ μ_c,k E_k (δ₀ + en_k)`;
2. a public table's `N~(ρ)` is checked against the one its rows give;
3. `β`, then the lane batch, a degree-2 sum-check over the lanes of `Σ_i β^i v_i` (the values read
   on the group's own segment), and the word batch on the segment folded at the lane point `ρ₂`:
   one claim (`verify_batch_in`);
4. for each host whose records are in another segment, `N~(ρ)` is reduced there: by a lane
   sum-check and a word batch (`Shift`), or by a word batch at the row (`Row`).

* `AdjHost`, `AdjGroup`, `AdjLink`: the hosts, groups and link of `AdjacentLinkCo` (`AdjacentHost`,
  `Group`, `RecordSource`, `StaticTarget`).
* `adjProg`: the verifier as a `HiddenRun.VProg` over points of the committed table.
* `HostHolds`: the committed table holds a host of `PortChecks.GHost` (its enables, its ports'
  tuples, the entries its lanes name, its active lanes) at the indices the program reads.
* `trueVals_en`, `trueVals_port`, `trueVals_entry_*`, `trueVals_act`: the values an honest prover
  sends at `pt` (`PortChecks.GHost.trueVals`) are the lane batch's sums of the table.
* `groupProg_bad`: if the group defect is not zero at the bind coins, the group is accepted on at
  most `(3 (pv + m) + X) / |S|` of its coins.
* `adjProg_bound`: if group `g`'s check passes on few coins (`groupCheck … Small`, as
  `SemVmLinks.region_rejects` gives for a region with a link that does not hold), the verifier is
  accepted on at most `(coins of the group check + 3 (pv + m) + X) / |S|` of its coins.
* `adj_checked`, `static_checked`, `table_checked`: the `LinkRuns.adj`, `LinkRuns.static` and
  `LinkRuns.table` fields for a trace whose links the committed table holds (`AdjHolds`: for each
  region, a group on its segment whose hosts are its `regionLinks`, the table's bits of each lane's
  port words the lane's words, the record each lane names held at its target row, the active bits
  of the chain host; `link_host_holds` turns that into `HostHolds` of `Link.gHost`).

Where the Rust computes a public scalar the program computes the extension it equals: the lane
weights `S_s~(ρ, ρ₂)` (`shift_eval`, `eq_at_index`) as `mle (laneW ρ tgt) ρ₂`, a public table's
`N~(ρ)` (`public_n`) as the extension of its rows' compressed tuples, and the gathers' weights
(`BilinearGather`) as their tables over a lane's `(bit, word)` cube.
-/

namespace PanZk.Zkvm.HiddenAdjacent

set_option autoImplicit false

open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open PanZk.Zkvm.HiddenAligned (AHost hostPt hostTab hostPt_mle mle_bitsPt)
open PanZk.Zkvm.SemVmRegionsEmit (Port StaticAt)
open PanZk.Zkvm.PortChecks (GHost GVals groupDefect groupTerms groupFinal groupTrueVals groupWeights)

/-! ## 1. Hosts, groups and the link -/

/-- A segment's geometry: lane variables, word variables of a lane (`stride_vars - 6`), and the
selector bits `Layout::lift` appends. -/
structure Geo where
  m : Nat
  wv : Nat
  sel : Nat

namespace Geo

/-- `stride_vars`. -/
def stride (g : Geo) : Nat := 6 + g.wv

/-- The segment as a host of `HiddenAligned`, for its points and its folded table. -/
def ah (g : Geo) : AHost := ⟨g.m, g.wv, g.sel, []⟩

/-- The committed table's index of the free index `x` (bit `x % 64` of word `x / 64`) of lane
`u`. -/
def idx (nv : Nat) (g : Geo) (u x : Nat) : Nat :=
  x + 2 ^ g.stride * (u + 2 ^ g.m * (g.sel % 2 ^ (nv - (g.stride + g.m))))

end Geo

/-- Where a host's records are read (`RecordSource`): its own segment, another segment, or a
public table, given by the tuple of each of its rows (the zero tuple past its last row). -/
inductive ASrc where
  | host
  | seg (g : Geo)
  | pub (ent : Nat → List Nat)

/-- A host (`AdjacentHost`): its ports (an `en` word and value words each), the record's words in a
lane of the source, the target row of lane `u` (`StaticTarget`: `u + s` or `r`), the source, and
whether it has the single-chain check. -/
structure AdjHost where
  ports : List Port
  record : List Nat
  tgt : StaticAt
  src : ASrc
  chain : Bool

namespace AdjHost

/-- The values the shift check ends with for the host (`values`): `[en, P, N]`, and `E`. -/
def vals (h : AdjHost) : Nat := if h.chain then 4 else 3

/-- Its products and its weights in the shift check: `en (P + N)`, and `E (en + δ₀)`. -/
def prods (h : AdjHost) : Nat := if h.chain then 2 else 1

/-- The record is the host segment's own (`local_n`). -/
def isLocal (h : AdjHost) : Bool :=
  match h.src with
  | .host => true
  | _ => false

end AdjHost

/-- A group (`Group`): the segment's geometry, the port variables (the largest of its hosts'), its
hosts in order. -/
structure AdjGroup where
  g : Geo
  pv : Nat
  hosts : List AdjHost

/-- The adjacent link of a table of `nv` variables: `C` coins `γ`, the groups in order. -/
structure AdjLink where
  nv : Nat
  C : Nat
  groups : List AdjGroup

/-- Two lists related entry by entry. -/
inductive Both {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : Both r [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : r a b → Both r as bs → Both r (a :: as) (b :: bs)

theorem Both.imp {α β : Type} {r s : α → β → Prop} (f : ∀ {a b}, r a b → s a b) :
    ∀ {as : List α} {bs : List β}, Both r as bs → Both s as bs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (f h) (Both.imp f hs)

/-- `Σ` of the hosts' values. -/
def sumVals : List AdjHost → Nat
  | [] => 0
  | h :: hs => h.vals + sumVals hs

theorem sumVals_take_le : ∀ (hs : List AdjHost) (q : Nat), sumVals (hs.take q) ≤ sumVals hs
  | [], _ => by simp [sumVals]
  | _ :: _, 0 => by simp [sumVals]
  | h :: hs, q + 1 => by simp only [List.take_succ_cons, sumVals]; have := sumVals_take_le hs q; omega

theorem sumVals_take_lt : ∀ (hs : List AdjHost) (q : Nat) (hq : q < hs.length),
    sumVals (hs.take q) + hs[q].vals ≤ sumVals hs
  | h :: hs, 0, _ => by simp [sumVals]
  | h :: hs, q + 1, hq => by
    simp only [List.take_succ_cons, sumVals, List.getElem_cons_succ]
    have := sumVals_take_lt hs q (by simpa using hq); omega

/-- `Σ` of the hosts' weights. -/
def wts : List AdjHost → Nat
  | [] => 0
  | h :: hs => h.prods + wts hs

namespace AdjGroup
/-- The bind coins of a group: its row point and its weights. -/
def bind (G : AdjGroup) : Nat := (G.pv + G.g.m) + wts G.hosts
end AdjGroup

/-- The bind coins of every group. -/
def bindN : List AdjGroup → Nat
  | [] => 0
  | G :: Gs => G.bind + bindN Gs

/-! ## 2. Gathers and the lane weights -/

section Tables

variable {R : Type} [LawfulIntegralDomain R]

/-- `Σ_b eq(τ_b, b) [x = b + 64 w]`: the compression of word `w` over a lane's free cube. -/
def colG (τb : List R) (w : Nat) (x : Nat) : R :=
  sumTo (fun b => mul (eqTab τb b) (PointerLink.ind (b + 64 * w) x)) 64

/-- `Σ_c γ_c` of the compressions of a tuple's words (`record_gather`, a row of `port_gather`). -/
def tupG (τb γ : List R) (ws : List Nat) (x : Nat) : R :=
  sumTo (fun c => mul (γ.getD c zero) (colG τb (ws.getD c 0) x)) ws.length

/-- The port of index `p`. -/
def portAt (ps : List Port) (p : Nat) : Port := ps.getD p ⟨0, none, []⟩

/-- `en_gather`: `eq(0^6, b) Σ_{p < P} eq(π, p) [w = en_p]`. -/
def enG (π : List R) (ps : List Port) (x : Nat) : R :=
  sumTo (fun p => mul (eqTab π p) (PointerLink.ind (64 * (portAt ps p).en) x)) ps.length

/-- `port_gather`: `eq(τ_b, b) Σ_{p < P} eq(π, p) Σ_c γ_c [w = val_(p, c)]`. -/
def portG (τb γ π : List R) (ps : List Port) (x : Nat) : R :=
  sumTo (fun p => mul (eqTab π p) (tupG τb γ (portAt ps p).vals x)) ps.length

/-- The chain host's `a`: `eq(0^6, b) [w = record_0]`. -/
def actG (rec : List Nat) (x : Nat) : R := PointerLink.ind (64 * rec.headD 0) x

/-- The lane weight of a target (`LaneW`): `eq(ρ, v - s)` for lane `u + s` (`0` below `s` and past
the reader's lanes), `[v = r]` for row `r`. -/
def laneW (ρ : List R) : StaticAt → Nat → R
  | .shift s, v => if s ≤ v ∧ v - s < 2 ^ ρ.length then eqTab ρ (v - s) else zero
  | .row r, v => PointerLink.ind r v

/-- A gather `L` read on lane `u` of a segment: `Σ_x L(x) f(u, x)`. -/
def laneT (V : Nat → R) (nv : Nat) (g : Geo) (L : Nat → R) (u : Nat) : R :=
  sumTo (fun x => mul (L x) (V (Geo.idx nv g u x))) (2 ^ g.stride)

/-- A public table's `N~(ρ)` (`public_n`): the extension of the compressed tuples of the rows the
lanes name. -/
def pubN (τb γ ρ : List R) (tgt : StaticAt) (ent : Nat → List Nat) : R :=
  mle (fun u => PointerLink.coord τb γ (ent (tgt.rowOf u))) ρ

end Tables

/-! ## 3. The program -/

section Prog

variable {R : Type} [LawfulField R]

/-- The products of the shift check's final (`shift_final_eval`), host by host on the values from
wire `o`: `en (P + N)`, then for a chain host `E (en + δ₀)`. -/
def mulsProg (δ0 : R) : List AdjHost → Nat → VProg R (List R) → VProg R (List R)
  | [], _, k => k
  | h :: hs, o, k => .mul (.at' o) ((Lin.at' (o + 1)).plus (.at' (o + 2)))
      (if h.chain then .mul (.at' (o + 3)) ((Lin.at' o).plus (.const δ0)) (mulsProg δ0 hs (o + h.vals) k)
       else mulsProg δ0 hs (o + h.vals) k)

/-- The shift check's final on the product wires from `q` with the weights `w`:
`Σ_k μ_k eq(τ, pt) w_k + μ_c,k eq(τ_u, ρ) w'_k`. -/
def sumForm (eP eU : R) : List AdjHost → Nat → List R → Lin R
  | [], _, _ => Lin.const zero
  | h :: hs, q, w =>
    if h.chain then
      (((Lin.at' q).smul (mul (w.getD 0 zero) eP)).plus ((Lin.at' (q + 1)).smul (mul (w.getD 1 zero) eU))).plus
        (sumForm eP eU hs (q + h.prods) (w.drop h.prods))
    else ((Lin.at' q).smul (mul (w.getD 0 zero) eP)).plus (sumForm eP eU hs (q + h.prods) (w.drop h.prods))

/-- A public table's `N~(ρ)` against its rows (`TableFinal`), host by host. -/
def pubProg (τb γ ρ : List R) : List AdjHost → Nat → VProg R (List R) → VProg R (List R)
  | [], _, k => k
  | h :: hs, o, k =>
    match h.src with
    | .pub ent => .check ((Lin.at' (o + 2)).plus (.const (pubN τb γ ρ h.tgt ent))) (pubProg τb γ ρ hs (o + h.vals) k)
    | _ => pubProg τb γ ρ hs (o + h.vals) k

/-- A value of the lane batch (`lane_claims`): its wire, its lane weight `W(ρ, ·)`, its gather. -/
structure LClaim (R : Type) where
  i : Nat
  W : Nat → R
  L : Nat → R

/-- A host's lane claims, its values from wire `o`: `en` and `P` through `eq(ρ, ·)`, `N` through
the target's weight when the record is the segment's own, a chain host's `E` through `S_1`. -/
def hostLane (τb γ π ρ : List R) (h : AdjHost) (o : Nat) : List (LClaim R) :=
  [⟨o, eqTab ρ, enG π h.ports⟩, ⟨o + 1, eqTab ρ, portG τb γ π h.ports⟩] ++
    ((if h.isLocal then [⟨o + 2, laneW ρ h.tgt, tupG τb γ h.record⟩] else []) ++
     (if h.chain then [⟨o + 3, laneW ρ (.shift 1), actG h.record⟩] else []))

/-- The group's lane claims, host by host. -/
def laneClaims (τb γ π ρ : List R) : List AdjHost → Nat → List (LClaim R)
  | [], _ => []
  | h :: hs, o => hostLane τb γ π ρ h o ++ laneClaims τb γ π ρ hs (o + h.vals)

/-- A lane claim as a claim of a batch: its weight, and its wire. -/
def LClaim.bc (c : LClaim R) : BClaim R := ⟨c.W, Lin.at' c.i⟩

/-- The word batch's one weight (`word_claims`, `GatherSum`): `Σ_i β^i W_i~(ρ, ρ₂) L_i`. -/
def laneK (β : R) (ρ2 : List R) : List (LClaim R) → Nat → R
  | [], _ => zero
  | c :: cs, x => add (mul (mle c.W ρ2) (c.L x)) (mul β (laneK β ρ2 cs x))

/-- **The lane batch and the word batch** on the group's segment `g`: `β`, a degree-2 sum-check over
the lanes from `Σ_i β^i v_i`, and the claim batch on the segment folded at its point `ρ₂`, of the
one weight `laneK`. -/
def laneProg (node : Nat → R) (nv : Nat) (g : Geo) (cl : List (LClaim R)) (n : Nat)
    (kk : Nat → VProg R (List R)) : VProg R (List R) :=
  .coin fun β => rounds node 2 g.m n (bTarget β (cl.map LClaim.bc)) [] fun n3 ρ2 red2 =>
    segBatch node g.stride n3 (hostPt nv g.ah ρ2) [⟨laneK β ρ2 cl, red2⟩] kk

/-- The reductions on other segments (`sources`), host by host: for lane `u + s`, a lane
sum-check `Σ_v S_s(ρ, v) A(v) = N~(ρ)` then the source's word batch at its end; for row `r`, the
source's word batch at the row. -/
def srcsProg (node : Nat → R) (nv : Nat) (τb γ ρ : List R) :
    List AdjHost → Nat → Nat → (Nat → VProg R (List R)) → VProg R (List R)
  | [], _, n, k => k n
  | h :: hs, o, n, k =>
    match h.src, h.tgt with
    | .seg g', .shift s => rounds node 2 g'.m n (Lin.at' (o + 2)) [] fun n' ρs red =>
        segBatch node g'.stride n' (hostPt nv g'.ah ρs)
          [⟨fun x => mul (mle (laneW ρ (.shift s)) ρs) (tupG τb γ h.record x), red⟩]
          (fun n'' => srcsProg node nv τb γ ρ hs (o + h.vals) n'' k)
    | .seg g', .row r => segBatch node g'.stride n (hostPt nv g'.ah (PointerLink.One.bitsPt r g'.m))
        [⟨tupG τb γ h.record, Lin.at' (o + 2)⟩] (fun n'' => srcsProg node nv τb γ ρ hs (o + h.vals) n'' k)
    | _, _ => srcsProg node nv τb γ ρ hs (o + h.vals) n k

/-- **`verify_group`** at the bind coins `τ_b, γ` and the group's row point `τ` and weights `w`, on
`n` wires: the shift check, its values, products and final, the public tables, `β`, the lane
batch, the word batch on the segment folded at `ρ₂`, the reductions on other segments. -/
def groupProg (node : Nat → R) (nv : Nat) (τb γ : List R) (G : AdjGroup) (τ w : List R) (n : Nat)
    (k : Nat → VProg R (List R)) : VProg R (List R) :=
  rounds node 3 (G.pv + G.g.m) n (Lin.const zero) [] fun n1 pt red =>
    recvs (sumVals G.hosts)
      (mulsProg (eqPoints (List.replicate G.pv zero) (pt.take G.pv)) G.hosts n1
        (.check (red.plus (sumForm (eqPoints τ pt) (eqPoints (τ.drop G.pv) (pt.drop G.pv)) G.hosts
            (n1 + sumVals G.hosts) w))
          (pubProg τb γ (pt.drop G.pv) G.hosts n1
            (laneProg node nv G.g (laneClaims τb γ (pt.take G.pv) (pt.drop G.pv) G.hosts n1)
              (n1 + sumVals G.hosts + wts G.hosts)
              (fun n4 => srcsProg node nv τb γ (pt.drop G.pv) G.hosts n1 n4 k)))))

/-- The groups in order, group `G`'s bind coins at `off` among `zs`. -/
def groupsProg (node : Nat → R) (nv : Nat) (τb γ zs : List R) : List AdjGroup → Nat → Nat → VProg R (List R)
  | [], _, _ => .done
  | G :: Gs, off, n => groupProg node nv τb γ G ((zs.drop off).take (G.pv + G.g.m))
      ((zs.drop (off + (G.pv + G.g.m))).take (wts G.hosts)) n
      (fun n' => groupsProg node nv τb γ zs Gs (off + G.bind) n')

/-- **`AdjacentLinkCo::verify_in`**: `bind` (`τ_b`, `γ`, each group's row point and weights), then
each group. -/
def adjProg (node : Nat → R) (L : AdjLink) : VProg R (List R) :=
  coins (6 + (L.C + bindN L.groups)) fun z =>
    groupsProg node L.nv (z.take 6) ((z.drop 6).take L.C) (z.drop (6 + L.C)) L.groups 0 0

end Prog

/-- The coins of the reductions on other segments. -/
def srcsN : List AdjHost → Nat
  | [] => 0
  | h :: hs => (match h.src, h.tgt with
      | .seg g', .shift _ => g'.m + (1 + g'.stride)
      | .seg g', .row _ => 1 + g'.stride
      | _, _ => 0) + srcsN hs

/-- The coins of a group's run after the bind. -/
def AdjGroup.coins (G : AdjGroup) : Nat :=
  (G.pv + G.g.m) + (1 + (G.g.m + (1 + (G.g.stride + srcsN G.hosts))))

def groupsN : List AdjGroup → Nat
  | [] => 0
  | G :: Gs => G.coins + groupsN Gs

/-- The coins of the adjacent link's run. -/
def AdjLink.coins (L : AdjLink) : Nat := (6 + (L.C + bindN L.groups)) + groupsN L.groups

/-! ## 4. What the table holds, and the true values -/

section Values

variable {R : Type} [LawfulIntegralDomain R]

/-- The tuple `ws` holds, bit by bit, the words `rec` of lane `v` of segment `g`. -/
def TupHolds (V : Nat → R) (nv : Nat) (g : Geo) (v : Nat) (rec ws : List Nat) : Prop :=
  ws.length = rec.length ∧ ∀ c, c < rec.length → ∀ b, b < 64 →
    bitVal ((ws.getD c 0).testBit b) = V (Geo.idx nv g v (b + 64 * rec.getD c 0))

/-- The entry lane `u` of a host names is its target row's record in the source (a segment's lanes,
the zero tuple past them), or the public table's row. -/
def EntryHolds (V : Nat → R) (nv : Nat) (G : Geo) (h : AdjHost) (u : Nat) (e : List Nat) : Prop :=
  match h.src with
  | .host => (h.tgt.rowOf u < 2 ^ G.m → TupHolds V nv G (h.tgt.rowOf u) h.record e) ∧
      (2 ^ G.m ≤ h.tgt.rowOf u → ∀ x ∈ e, x = 0)
  | .seg g' => (h.tgt.rowOf u < 2 ^ g'.m → TupHolds V nv g' (h.tgt.rowOf u) h.record e) ∧
      (2 ^ g'.m ≤ h.tgt.rowOf u → ∀ x ∈ e, x = 0)
  | .pub ent => e = ent (h.tgt.rowOf u)

/-- **The committed table holds a host** `gh` (`PortChecks.GHost`: enables, ports' tuples, the
entry each lane names, the active lanes) of the group on segment `G`, at the indices the program
reads: bit 0 of port `p`'s `en` word and the bits of its value words in each lane `u < 2^m`, the
record of the row each lane names, and for a chain host bit 0 of the record's first word. -/
def HostHolds (V : Nat → R) (nv : Nat) (G : Geo) (h : AdjHost) (gh : GHost R) : Prop :=
  gh.P = h.ports.length ∧
  (∀ p u, p < gh.P → u < 2 ^ G.m →
    gh.en p u = V (Geo.idx nv G u (64 * (portAt h.ports p).en)) ∧
    TupHolds V nv G u (portAt h.ports p).vals (gh.port p u)) ∧
  (∀ u, u < 2 ^ G.m → EntryHolds V nv G h u (gh.entry (gh.σ u))) ∧
  (match gh.act with
   | none => h.chain = false
   | some act => h.chain = true ∧ ∀ v, v < 2 ^ G.m → act v = V (Geo.idx nv G v (64 * h.record.headD 0)))

/-- The words a host reads are in its lanes (`AdjacentLinkCo::check`), and a row it names is a lane. -/
def AdjHost.WF (G : Geo) (h : AdjHost) : Prop :=
  (∀ q ∈ h.ports, q.en < 2 ^ G.wv ∧ ∀ w ∈ q.vals, w < 2 ^ G.wv) ∧
  (match h.src with
   | .host => (∀ w ∈ h.record, w < 2 ^ G.wv) ∧ ∀ r, h.tgt = .row r → r < 2 ^ G.m
   | .seg g' => (∀ w ∈ h.record, w < 2 ^ g'.wv) ∧ ∀ r, h.tgt = .row r → r < 2 ^ g'.m
   | .pub _ => True) ∧
  (h.chain = true → h.record.headD 0 < 2 ^ G.wv)

theorem idx_lt {g : Geo} {w b : Nat} (hw : w < 2 ^ g.wv) (hb : b < 64) : b + 64 * w < 2 ^ g.stride := by
  have : 2 ^ g.stride = 64 * 2 ^ g.wv := by unfold Geo.stride; rw [Nat.pow_add]
  rw [this]
  have : 64 * w + 64 ≤ 64 * 2 ^ g.wv := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw
  omega

/-- A gather of one index reads the lane's value there. -/
theorem laneT_ind (V : Nat → R) (nv : Nat) (g : Geo) {x0 : Nat} (hx : x0 < 2 ^ g.stride) (u : Nat) :
    laneT V nv g (PointerLink.ind x0) u = V (Geo.idx nv g u x0) :=
  PointerLink.sum_ind_mul (fun x => V (Geo.idx nv g u x)) x0 _ hx

/-- A gather is linear in its weights. -/
theorem laneT_sum (V : Nat → R) (nv : Nat) (g : Geo) (c : Nat → R) (F : Nat → Nat → R) (n u : Nat) :
    laneT V nv g (fun x => sumTo (fun i => mul (c i) (F i x)) n) u
      = sumTo (fun i => mul (c i) (laneT V nv g (F i) u)) n := by
  unfold laneT
  rw [sumTo_congr _ (fun x _ => (Shared.sumTo_scale_right (V (Geo.idx nv g u x)) (fun i => mul (c i) (F i x)) n).symm),
    Shared.sumTo_swap]
  refine sumTo_congr _ (fun i _ => ?_)
  rw [← Shared.sumTo_scale]
  exact sumTo_congr _ (fun x _ => mul_assoc _ _ _)

theorem laneT_colG (V : Nat → R) (nv : Nat) (g : Geo) (τb : List R) {w : Nat} (hw : w < 2 ^ g.wv) (u : Nat) :
    laneT V nv g (colG τb w) u = sumTo (fun b => mul (eqTab τb b) (V (Geo.idx nv g u (b + 64 * w)))) 64 := by
  unfold colG
  rw [laneT_sum]
  exact sumTo_congr _ (fun b hb => by rw [laneT_ind V nv g (idx_lt hw hb)])

theorem laneT_tupG (V : Nat → R) (nv : Nat) (g : Geo) (τb γ : List R) {ws : List Nat}
    (hw : ∀ c, c < ws.length → ws.getD c 0 < 2 ^ g.wv) (u : Nat) :
    laneT V nv g (tupG τb γ ws) u = sumTo (fun c => mul (γ.getD c zero)
      (sumTo (fun b => mul (eqTab τb b) (V (Geo.idx nv g u (b + 64 * ws.getD c 0)))) 64)) ws.length := by
  unfold tupG
  rw [laneT_sum]
  exact sumTo_congr _ (fun c hc => by rw [laneT_colG V nv g τb (hw c hc)])

/-- `a₀ + Σ_c g_c a_c` over the values. -/
theorem linComb_sum : ∀ (as gs : List R) (a₀ : R),
    linComb a₀ as gs = add a₀ (sumTo (fun c => mul (gs.getD c zero) (as.getD c zero)) as.length)
  | [], gs, a₀ => by cases gs <;> exact (add_zero _).symm
  | a :: as, [], a₀ => by
    show a₀ = add a₀ (sumTo _ (as.length + 1))
    rw [sumTo_eq_zero _ (fun c _ => by simp [LawfulCommRing.zero_mul]), add_zero]
  | a :: as, g :: gs, a₀ => by
    show linComb (add a₀ (mul g a)) as gs = _
    rw [linComb_sum as gs, List.length_cons, PointerLink.sumTo_succ_left', add_assoc]
    rfl

/-- `coord` as a sum over the tuple's words. -/
theorem coord_sum (τb γ : List R) (ws : List Nat) :
    PointerLink.coord τb γ ws = sumTo (fun c => mul (γ.getD c zero) (PointerLink.compress τb (ws.getD c 0))) ws.length := by
  unfold PointerLink.coord
  rw [linComb_sum, zero_add, List.length_map]
  exact sumTo_congr _ (fun c hc => by simp [List.getD_eq_getElem?_getD, hc])

theorem compress_sum (τb : List R) (hτ : τb.length = 6) (x : Nat) :
    PointerLink.compress τb x = sumTo (fun b => mul (eqTab τb b) (PointerLink.wordBits x b)) 64 := by
  unfold PointerLink.compress
  rw [← sum_eq_mul_eq_mle, hτ]

/-- **A tuple the table holds** has the compressed value of the record's gather on its lane. -/
theorem coord_holds (V : Nat → R) (nv : Nat) (g : Geo) (τb γ : List R) (hτ : τb.length = 6) {v : Nat}
    {rec ws : List Nat} (hrec : ∀ c, c < rec.length → rec.getD c 0 < 2 ^ g.wv) (h : TupHolds V nv g v rec ws) :
    PointerLink.coord τb γ ws = laneT V nv g (tupG τb γ rec) v := by
  rw [coord_sum, laneT_tupG V nv g τb γ hrec, h.1]
  refine sumTo_congr _ (fun c hc => ?_)
  rw [compress_sum τb hτ]
  exact congrArg _ (sumTo_congr _ (fun b hb => congrArg _ (h.2 c hc b hb)))

theorem coord_zeros (τb γ : List R) {e : List Nat} (h : ∀ x ∈ e, x = 0) : PointerLink.coord τb γ e = zero := by
  rw [coord_sum]
  refine sumTo_eq_zero _ (fun c hc => ?_)
  rw [show e.getD c 0 = 0 from h _ (by simp [List.getD_eq_getElem?_getD, hc]), PortChecks.compress_zero,
    LawfulCommRing.mul_zero]

/-- `Σ_v a_v Σ_p b_p c_(p, v) = Σ_p b_p Σ_v a_v c_(p, v)`. -/
theorem sum_mul_sum (a b : Nat → R) (c : Nat → Nat → R) (M P : Nat) :
    sumTo (fun v => mul (a v) (sumTo (fun p => mul (b p) (c p v)) P)) M
      = sumTo (fun p => mul (b p) (sumTo (fun v => mul (a v) (c p v)) M)) P := by
  rw [sumTo_congr _ (fun v _ => (Shared.sumTo_scale (a v) _ P).symm), Shared.sumTo_swap]
  refine sumTo_congr _ (fun p _ => ?_)
  rw [← Shared.sumTo_scale]
  exact sumTo_congr _ (fun v _ => by field_alg)

/-- `Σ_u eq(ρ, u) c = c`. -/
theorem sum_eqTab_const (ρ : List R) (c : R) : sumTo (fun u => mul (eqTab ρ u) c) (2 ^ ρ.length) = c := by
  rw [sum_eq_mul_eq_mle ρ (fun _ => c), mle_const]

/-- **The shift reindexes**: `Σ_{u < M} a(u) [u + s < N] A(u + s) = Σ_{v < N} [s ≤ v, v - s < M] a(v - s) A(v)`. -/
theorem sum_shift (a A : Nat → R) (s M N : Nat) :
    sumTo (fun u => mul (a u) (if u + s < N then A (u + s) else zero)) M
      = sumTo (fun v => mul (if s ≤ v ∧ v - s < M then a (v - s) else zero) (A v)) N := by
  let F : Nat → Nat → R := fun u v => if v = u + s then mul (a u) (A v) else zero
  have hl : ∀ u, sumTo (fun v => F u v) N = mul (a u) (if u + s < N then A (u + s) else zero) := by
    intro u
    by_cases hu : u + s < N
    · rw [Shared.sumTo_single _ (u + s) (fun v hv => by simp [F, hv]) N hu, ite_eq_left hu]
      simp [F]
    · rw [sumTo_eq_zero _ (fun v hv => by simp only [F]; rw [ite_eq_right (by omega)]), ite_eq_right hu,
        LawfulCommRing.mul_zero]
  have hr : ∀ v, sumTo (fun u => F u v) M = mul (if s ≤ v ∧ v - s < M then a (v - s) else zero) (A v) := by
    intro v
    by_cases hv : s ≤ v ∧ v - s < M
    · rw [Shared.sumTo_single _ (v - s) (fun u hu => by simp only [F]; rw [ite_eq_right (by omega)]) M hv.2,
        ite_eq_left hv]
      simp only [F]
      rw [ite_eq_left (by omega)]
    · rw [sumTo_eq_zero _ (fun u hu => by simp only [F]; rw [ite_eq_right (by omega)]), ite_eq_right hv,
        LawfulCommRing.zero_mul]
  rw [← sumTo_congr _ (fun u _ => hl u), Shared.sumTo_swap]
  exact sumTo_congr _ (fun v _ => hr v)

/-- **A target's entries through its lane weight**: `Σ_u eq(ρ, u) N(u) = Σ_v W(ρ, v) A(v)`, `N(u)`
the source's `A` at the row lane `u` names (`0` past the source's lanes). -/
theorem sum_target (ρ : List R) (tgt : StaticAt) (A : Nat → R) (mS : Nat) (hrow : ∀ r, tgt = .row r → r < 2 ^ mS) :
    sumTo (fun u => mul (eqTab ρ u) (if tgt.rowOf u < 2 ^ mS then A (tgt.rowOf u) else zero)) (2 ^ ρ.length)
      = sumTo (fun v => mul (laneW ρ tgt v) (A v)) (2 ^ mS) := by
  cases tgt with
  | shift s => exact sum_shift (eqTab ρ) A s (2 ^ ρ.length) (2 ^ mS)
  | row r =>
    have hr := hrow r rfl
    show sumTo (fun u => mul (eqTab ρ u) (if r < 2 ^ mS then A r else zero)) _ = sumTo (fun v => mul (PointerLink.ind r v) (A v)) _
    rw [ite_eq_left hr, sum_eqTab_const, PointerLink.sum_ind_mul _ r _ hr]

/-! ### The true values at the end of the shift check -/

variable (V : Nat → R) (nv : Nat) (G : Geo) (pv : Nat) (h : AdjHost) (gh : GHost R)

/-- **`en~(π, ρ)`** is the lane batch's sum of the `en` gather through `eq(ρ, ·)`. -/
theorem trueVals_en (hh : HostHolds V nv G h gh) (hwf : h.WF G) (hP : gh.P ≤ 2 ^ pv) (pt : List R)
    (hpt : pt.length = pv + G.m) :
    mle (gh.enT pv) pt
      = sumTo (fun v => mul (eqTab (pt.drop pv) v) (laneT V nv G (enG (pt.take pv) h.ports) v)) (2 ^ G.m) := by
  have hπ : (pt.take pv).length = pv := by simp [hpt]
  have hρ : (pt.drop pv).length = G.m := by simp [hpt]
  conv => lhs; rw [← List.take_append_drop pv pt]
  unfold GHost.enT
  have hpr := PointerLink.mle_portRows gh.P gh.en (pt.take pv) (pt.drop pv) (by rw [hπ]; exact hP)
  rw [hπ] at hpr
  rw [hpr]
  have hT : ∀ v, v < 2 ^ G.m → laneT V nv G (enG (pt.take pv) h.ports) v
      = sumTo (fun p => mul (eqTab (pt.take pv) p) (gh.en p v)) gh.P := by
    intro v hv
    unfold enG
    rw [laneT_sum, hh.1]
    refine sumTo_congr _ (fun p hp => ?_)
    have hq : portAt h.ports p ∈ h.ports := by
      unfold portAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
    rw [laneT_ind V nv G (by have := idx_lt (g := G) (b := 0) (hwf.1 _ hq).1 (by decide); simpa using this),
      (hh.2.1 p v (by rw [hh.1]; exact hp) hv).1]
  calc sumTo (fun p => mul (eqTab (pt.take pv) p) (mle (gh.en p) (pt.drop pv))) gh.P
      = sumTo (fun p => mul (eqTab (pt.take pv) p)
          (sumTo (fun v => mul (eqTab (pt.drop pv) v) (gh.en p v)) (2 ^ G.m))) gh.P :=
        sumTo_congr _ (fun p _ => by rw [← sum_eq_mul_eq_mle, hρ])
    _ = sumTo (fun v => mul (eqTab (pt.drop pv) v)
          (sumTo (fun p => mul (eqTab (pt.take pv) p) (gh.en p v)) gh.P)) (2 ^ G.m) := (sum_mul_sum _ _ _ _ _).symm
    _ = _ := sumTo_congr _ (fun v hv => by rw [hT v hv])

/-- **`P~(π, ρ)`** is the lane batch's sum of the port gather through `eq(ρ, ·)`. -/
theorem trueVals_port (hh : HostHolds V nv G h gh) (hwf : h.WF G) (hP : gh.P ≤ 2 ^ pv) (τb γ : List R)
    (hτ : τb.length = 6) (pt : List R) (hpt : pt.length = pv + G.m) :
    mle (gh.portT pv τb γ) pt
      = sumTo (fun v => mul (eqTab (pt.drop pv) v) (laneT V nv G (portG τb γ (pt.take pv) h.ports) v)) (2 ^ G.m) := by
  have hπ : (pt.take pv).length = pv := by simp [hpt]
  have hρ : (pt.drop pv).length = G.m := by simp [hpt]
  conv => lhs; rw [← List.take_append_drop pv pt]
  unfold GHost.portT
  have hpr := PointerLink.mle_portRows gh.P (fun p u => PointerLink.coord τb γ (gh.port p u)) (pt.take pv) (pt.drop pv)
    (by rw [hπ]; exact hP)
  rw [hπ] at hpr
  rw [hpr]
  have hT : ∀ v, v < 2 ^ G.m → laneT V nv G (portG τb γ (pt.take pv) h.ports) v
      = sumTo (fun p => mul (eqTab (pt.take pv) p) (PointerLink.coord τb γ (gh.port p v))) gh.P := by
    intro v hv
    unfold portG
    rw [laneT_sum, hh.1]
    refine sumTo_congr _ (fun p hp => ?_)
    have hq : portAt h.ports p ∈ h.ports := by
      unfold portAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; exact List.getElem_mem hp
    rw [coord_holds V nv G τb γ hτ (fun c hc => (hwf.1 _ hq).2 _ (by
        simp [List.getD_eq_getElem?_getD, hc]))
      (hh.2.1 p v (by rw [hh.1]; exact hp) hv).2]
  calc sumTo (fun p => mul (eqTab (pt.take pv) p) (mle (fun u => PointerLink.coord τb γ (gh.port p u)) (pt.drop pv))) gh.P
      = sumTo (fun p => mul (eqTab (pt.take pv) p)
          (sumTo (fun v => mul (eqTab (pt.drop pv) v) (PointerLink.coord τb γ (gh.port p v))) (2 ^ G.m))) gh.P :=
        sumTo_congr _ (fun p _ => by rw [← sum_eq_mul_eq_mle, hρ])
    _ = sumTo (fun v => mul (eqTab (pt.drop pv) v)
          (sumTo (fun p => mul (eqTab (pt.take pv) p) (PointerLink.coord τb γ (gh.port p v))) gh.P)) (2 ^ G.m) :=
        (sum_mul_sum _ _ _ _ _).symm
    _ = _ := sumTo_congr _ (fun v hv => by rw [hT v hv])

/-- `N~(ρ)` as the extension of the lanes' compressed entries. -/
theorem trueVals_entry (τb γ pt : List R) (hpt : pv ≤ pt.length) :
    mle (gh.entryT pv τb γ) pt = mle (fun u => PointerLink.coord τb γ (gh.entry (gh.σ u))) (pt.drop pv) := by
  unfold GHost.entryT
  exact PortChecks.mle_high (fun u => PointerLink.coord τb γ (gh.entry (gh.σ u))) pv pt hpt

/-- **`N~(ρ)` of a host whose records are in a segment `gS`** (its own or another) is the source's
sum of the record gather through the target's lane weight. -/
theorem trueVals_entry_seg (gS : Geo) (hgS : ∀ u, u < 2 ^ G.m → (h.tgt.rowOf u < 2 ^ gS.m → TupHolds V nv gS (h.tgt.rowOf u) h.record
      (gh.entry (gh.σ u))) ∧ (2 ^ gS.m ≤ h.tgt.rowOf u → ∀ x ∈ gh.entry (gh.σ u), x = 0))
    (hrec : ∀ w ∈ h.record, w < 2 ^ gS.wv) (hrow : ∀ r, h.tgt = .row r → r < 2 ^ gS.m)
    (τb γ : List R) (hτ : τb.length = 6) (pt : List R) (hpt : pt.length = pv + G.m) :
    mle (gh.entryT pv τb γ) pt
      = sumTo (fun v => mul (laneW (pt.drop pv) h.tgt v) (laneT V nv gS (tupG τb γ h.record) v)) (2 ^ gS.m) := by
  have hρ : (pt.drop pv).length = G.m := by simp [hpt]
  rw [trueVals_entry pv gh τb γ pt (by omega), ← sum_eq_mul_eq_mle, hρ]
  rw [← sum_target (pt.drop pv) h.tgt _ gS.m hrow, hρ]
  refine sumTo_congr _ (fun u hu => ?_)
  congr 1
  by_cases hin : h.tgt.rowOf u < 2 ^ gS.m
  · rw [ite_eq_left hin]
    exact coord_holds V nv gS τb γ hτ (fun c hc => hrec _ (by simp [List.getD_eq_getElem?_getD, hc]))
      ((hgS u hu).1 hin)
  · rw [ite_eq_right hin]
    exact coord_zeros τb γ ((hgS u hu).2 (by omega))

/-- **`N~(ρ)` of a public host** is the extension of its rows' compressed tuples. -/
theorem trueVals_entry_pub (ent : Nat → List Nat) (hsrc : h.src = .pub ent) (hh : HostHolds V nv G h gh)
    (τb γ pt : List R) (hpt : pt.length = pv + G.m) :
    mle (gh.entryT pv τb γ) pt = pubN τb γ (pt.drop pv) h.tgt ent := by
  have hρ : (pt.drop pv).length = G.m := by simp [hpt]
  rw [trueVals_entry pv gh τb γ pt (by omega)]
  unfold pubN
  refine mle_congr _ (fun u hu => ?_)
  rw [hρ] at hu
  have := hh.2.2.1 u hu
  unfold EntryHolds at this
  rw [hsrc] at this
  exact congrArg _ this

/-- **`E~(ρ)` of a chain host** is the lane batch's sum of its active bits through `S_1`. -/
theorem trueVals_act (hh : HostHolds V nv G h gh) (hwf : h.WF G) (act : Nat → R) (hact : gh.act = some act)
    (pt : List R) (hpt : pt.length = pv + G.m) :
    mle (PortChecks.actT pv G.m act) pt
      = sumTo (fun v => mul (laneW (pt.drop pv) (.shift 1) v) (laneT V nv G (actG h.record) v)) (2 ^ G.m) := by
  have hρ : (pt.drop pv).length = G.m := by simp [hpt]
  have hh4 := hh.2.2.2
  rw [hact] at hh4
  unfold PortChecks.actT
  rw [PortChecks.mle_high _ pv pt (by omega), ← sum_eq_mul_eq_mle, hρ]
  have hA : ∀ v, v < 2 ^ G.m → act v = laneT V nv G (actG h.record) v := fun v hv => by
    rw [hh4.2 v hv]
    unfold actG
    rw [laneT_ind V nv G (by have := idx_lt (g := G) (b := 0) (hwf.2.2 hh4.1) (by decide); simpa using this)]
  calc sumTo (fun x => mul (eqTab (pt.drop pv) x) (PortChecks.nextTab G.m act x)) (2 ^ G.m)
      = sumTo (fun u => mul (eqTab (pt.drop pv) u)
          (if u + 1 < 2 ^ G.m then laneT V nv G (actG h.record) (u + 1) else zero)) (2 ^ G.m) :=
        sumTo_congr _ (fun u _ => by
          unfold PortChecks.nextTab
          by_cases hu : u + 1 < 2 ^ G.m
          · rw [ite_eq_left hu, ite_eq_left hu, hA _ hu]
          · rw [ite_eq_right hu, ite_eq_right hu])
    _ = sumTo (fun v => mul (if 1 ≤ v ∧ v - 1 < 2 ^ G.m then eqTab (pt.drop pv) (v - 1) else zero)
          (laneT V nv G (actG h.record) v)) (2 ^ G.m) := sum_shift _ _ 1 _ _
    _ = _ := sumTo_congr _ (fun v _ => by unfold laneW; rw [hρ])

end Values

/-! ## 5. Counting through a gap in the coins -/

section Gap

variable {α : Type}

theorem sum_map_const (l : List (List α)) (K : Nat) : (l.map fun _ => K).sum = l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem sum_map_ite (l : List (List α)) (F : List α → Bool) (K : Nat) :
    (l.map fun u => if F u then K else 0).sum = (l.filter F).length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases F a <;> simp [Nat.succ_mul, Nat.add_comm]

theorem sum_map_mul3 (l : List (List α)) (f : List α → Nat) (K1 K2 : Nat) :
    (l.map fun p => K1 * (f p * K2)).sum = K1 * ((l.map f).sum * K2) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]

/-- A predicate of the coins after the first `s` counts `|S|^s` times. -/
theorem count_drop_eq (S : List α) (s n : Nat) (F : List α → Bool) :
    ((tuples S (s + n)).filter fun w => F (w.drop s)).length = S.length ^ s * ((tuples S n).filter F).length := by
  rw [tuples_append_count]
  rw [List.map_congr_left (g := fun _ => ((tuples S n).filter F).length) (fun p hp => by
    have hl := tuples_length S s p hp
    congr 1
    exact List.filter_congr (fun w _ => by rw [← hl, List.drop_left]))]
  rw [sum_map_const, Dsig.Spine.length_tuples_eq]

/-- A predicate of the first `b` coins counts `|S|^c` times. -/
theorem count_take_eq (S : List α) (b c : Nat) (F : List α → Bool) :
    ((tuples S (b + c)).filter fun w => F (w.take b)).length = ((tuples S b).filter F).length * S.length ^ c := by
  rw [tuples_append_count]
  rw [List.map_congr_left (g := fun u => if F u then S.length ^ c else 0) (fun u hu => by
    have hl := tuples_length S b u hu
    by_cases hF : F u = true
    · rw [ite_eq_left hF, List.filter_eq_self.mpr (fun w _ => by rw [← hl, List.take_left]; exact hF),
        Dsig.Spine.length_tuples_eq]
    · rw [ite_eq_right hF, List.filter_eq_nil_iff.mpr (fun w _ => by rw [← hl, List.take_left]; simpa using hF)]
      rfl)]
  exact sum_map_ite _ _ _

/-- **Coins between two blocks decide nothing**: a predicate of the first `a` coins and the `b`
coins after `s` more passes on the same share of the coins as on `a + b` coins. -/
theorem count_gap (S : List α) (a s b c X : Nat) (P : List α → Bool)
    (h : ((tuples S (a + b)).filter P).length * S.length ≤ X * S.length ^ (a + b)) :
    ((tuples S (a + (s + (b + c)))).filter fun z => P (z.take a ++ ((z.drop a).drop s).take b)).length * S.length
      ≤ X * S.length ^ (a + (s + (b + c))) := by
  have hl : ((tuples S (a + (s + (b + c)))).filter fun z => P (z.take a ++ ((z.drop a).drop s).take b)).length
      = S.length ^ s * (((tuples S (a + b)).filter P).length * S.length ^ c) := by
    rw [tuples_append_count, tuples_append_count, ← sum_map_mul3]
    congr 1
    refine List.map_congr_left (fun p hp => ?_)
    have hlp := tuples_length S a p hp
    show ((tuples S (s + (b + c))).filter fun w => P ((p ++ w).take a ++ (((p ++ w).drop a).drop s).take b)).length
      = S.length ^ s * (((tuples S b).filter fun u => P (p ++ u)).length * S.length ^ c)
    have e1 : ((tuples S (s + (b + c))).filter fun w => P ((p ++ w).take a ++ (((p ++ w).drop a).drop s).take b))
        = (tuples S (s + (b + c))).filter fun w => P (p ++ (w.drop s).take b) :=
      List.filter_congr (fun w _ => by rw [← hlp, List.take_left, List.drop_left])
    rw [e1]
    exact (count_drop_eq S s (b + c) (fun w => P (p ++ w.take b))).trans
      (congrArg _ (count_take_eq S b c (fun u => P (p ++ u))))
  rw [hl]
  calc S.length ^ s * (((tuples S (a + b)).filter P).length * S.length ^ c) * S.length
      = ((tuples S (a + b)).filter P).length * S.length * (S.length ^ s * S.length ^ c) := by ac_rfl
    _ ≤ X * S.length ^ (a + b) * (S.length ^ s * S.length ^ c) := Nat.mul_le_mul_right _ h
    _ = X * S.length ^ (a + (s + (b + c))) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        congr 2
        omega

end Gap

/-! ## 6. Bounds of the pieces -/

section Pieces

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R}
  {S : List R}

omit [DecidableEq R] in
theorem eval_at_wire (env : List R) (i : Nat) : (Lin.at' i).eval (wire zero env) = env.getD i zero := by
  rw [Lin.eval_at]; rfl

omit [DecidableEq R] in
theorem eq_of_add_char2 (h2 : Char2 R) {a b : R} (h : add a b = zero) : a = b := by
  have := add_cancel_left_char2 h2 a b
  rw [h, add_zero] at this
  exact this

omit [DecidableEq R] in
theorem vals_pos (h : AdjHost) : 3 ≤ h.vals := by unfold AdjHost.vals; split <;> omega

omit [DecidableEq R] in
/-- The extension of a gather read on every lane is the gather of the folded table. -/
theorem mle_laneT (V : Nat → R) (nv : Nat) (g : Geo) (L : Nat → R) (ρ : List R) :
    mle (laneT V nv g L) ρ = sumTo (fun x => mul (L x) (hostTab nv g.ah ρ V x)) (2 ^ g.stride) := by
  unfold laneT
  rw [mle_sumTo (fun x u => mul (L x) (V (Geo.idx nv g u x)))]
  exact sumTo_congr _ (fun x _ => mle_scale _ _ _)

/-! ### The reductions on other segments -/

/-- The true `N~(ρ)` of a host whose records are in segment `g'`. -/
def segTrue (V : Nat → R) (nv : Nat) (τb γ ρ : List R) (h : AdjHost) (g' : Geo) : R :=
  sumTo (fun v => mul (laneW ρ h.tgt v) (laneT V nv g' (tupG τb γ h.record) v)) (2 ^ g'.m)

/-- The cost of a host's reduction on another segment. -/
def srcCost (h : AdjHost) : Nat :=
  match h.src, h.tgt with
  | .seg g', .shift _ => g'.m * 2 + ((1 - 1) + g'.stride * 2)
  | .seg g', .row _ => (1 - 1) + g'.stride * 2
  | _, _ => 0

/-- One host's reduction passes its continuation's bound on. -/
theorem srcsProg_cons_any (h2 : Char2 R) (node : Nat → R) (nv : Nat) (τb γ ρ : List R) (h : AdjHost)
    (hs : List AdjHost) (o : Nat) {k : Nat → VProg R (List R)} {N Y : Nat} (i : Nat) (dr env : List R)
    (hl : o + 2 < env.length)
    (hrest : ∀ i' dr' ext, Bound Q msg S (srcsProg node nv τb γ ρ hs (o + h.vals) (env ++ ext).length k) i' dr'
      (env ++ ext) (srcsN hs + N) Y) :
    Bound Q msg S (srcsProg node nv τb γ ρ (h :: hs) o env.length k) i dr env (srcsN (h :: hs) + N) Y := by
  obtain ⟨ports, record, tgt, src, chain⟩ := h
  cases src with
  | host =>
    have := hrest i dr []
    simp only [List.append_nil] at this
    simpa [srcsProg, srcsN] using this
  | pub ent =>
    have := hrest i dr []
    simp only [List.append_nil] at this
    simpa [srcsProg, srcsN] using this
  | seg g' =>
    cases tgt with
    | shift s =>
      simp only [srcsProg, srcsN]
      rw [show g'.m + (1 + g'.stride) + srcsN hs + N = g'.m + (1 + (g'.stride + (srcsN hs + N))) by omega]
      refine Bound.rounds_any h2 node (deg := 2) (v := g'.m) (by decide) (Val.at hl) (fun ρs _ ext f' c' _ hf' => ?_)
      refine Bound.segBatch_any h2 node (ClaimVals.cons hf' .nil) (fun i' dr' ext' => ?_)
      have := hrest i' dr' (ext ++ ext')
      simpa [List.append_assoc] using this
    | row r =>
      simp only [srcsProg, srcsN]
      rw [show 1 + g'.stride + srcsN hs + N = 1 + (g'.stride + (srcsN hs + N)) by omega]
      exact Bound.segBatch_any h2 node (ClaimVals.cons (Val.at hl) .nil) (fun i' dr' ext => hrest i' dr' ext)

/-- The reductions on other segments pass their continuation's bound on. -/
theorem srcsProg_any (h2 : Char2 R) (node : Nat → R) (nv : Nat) (τb γ ρ : List R) {k : Nat → VProg R (List R)}
    {N Y : Nat} (hk : ∀ i' dr' env', Bound Q msg S (k env'.length) i' dr' env' N Y) :
    ∀ (hs : List AdjHost) (o i : Nat) (dr env : List R), o + sumVals hs ≤ env.length →
      Bound Q msg S (srcsProg node nv τb γ ρ hs o env.length k) i dr env (srcsN hs + N) Y
  | [], o, i, dr, env, _ => by
    show Bound Q msg S (k env.length) i dr env (0 + N) Y
    rw [Nat.zero_add]; exact hk i dr env
  | h :: hs, o, i, dr, env, hl => by
    have h3 := vals_pos h
    simp only [sumVals] at hl
    exact srcsProg_cons_any h2 node nv τb γ ρ h hs o i dr env (by omega) (fun i' dr' ext =>
      srcsProg_any h2 node nv τb γ ρ hk hs (o + h.vals) i' dr' (env ++ ext) (by simp; omega))

/-- **A host whose `N~(ρ)` is not its source's** makes the reductions accepted on at most its cost of
the coins, whatever follows: the lane sum-check on the source reaches a false claim except on
`2 m_B / |S|` of its points, and the source's word batch, `2 stride_B / |S|`. -/
theorem srcsProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (nv : Nat) (τb γ ρ : List R) (V : Nat → R)
    (hQ : ∀ x e, Q x e = true → mle V x = e) {k : Nat → VProg R (List R)} {N X : Nat} :
    ∀ (hs : List AdjHost) (o i : Nat) (dr env : List R) (q : Nat) (hq : q < hs.length) (g' : Geo),
      hs[q].src = .seg g' → (∀ r, hs[q].tgt = .row r → r < 2 ^ g'.m) → srcCost hs[q] ≤ X →
      o + sumVals hs ≤ env.length →
      env.getD (o + sumVals (hs.take q) + 2) zero ≠ segTrue V nv τb γ ρ hs[q] g' →
      Bound Q msg S (srcsProg node nv τb γ ρ hs o env.length k) i dr env (srcsN hs + N) X
  | ⟨ports, record, tgt, src, chain⟩ :: hs, o, i, dr, env, 0, _, g', hsrc, hrow, hX, hl, hne => by
    simp only [List.getElem_cons_zero] at hsrc hrow hX hne
    subst hsrc
    simp only [List.take_zero, sumVals, Nat.add_zero] at hne hl
    have h3 := vals_pos ⟨ports, record, tgt, .seg g', chain⟩
    have hl2 : o + 2 < env.length := by omega
    cases tgt with
    | shift s =>
      simp only [srcsProg, srcsN]
      rw [show g'.m + (1 + g'.stride) + srcsN hs + N = g'.m + (1 + (g'.stride + (srcsN hs + N))) by omega]
      refine Bound.mono (Bound.rounds h2 hS node h0 h1 (deg := 2) (v := g'.m) (by decide) hnd (Val.at hl2)
        (batchTerms (laneW ρ (.shift s)) (laneT V nv g' (tupG τb γ record))) (batchTerms_valid _ _) (batchTerms_deg _ _) (by
          rw [batchTerms_cube]; exact hne) (X := (1 - 1) + g'.stride * 2)
        (fun ρs hρs ext f' c' _ hf' hc' => ?_)) (by simpa [srcCost] using hX)
      have hρl : ρs.length = g'.m := tuples_length S g'.m ρs hρs
      refine Bound.segBatch h2 hS node h0 h1 hnd (hostTab nv g'.ah ρs V)
        (fun x hx e he => by rw [← hostPt_mle nv g'.ah V hρl hx]; exact hQ _ e he)
        (ClaimVals.cons hf' .nil) ?_ (srcsN hs + N)
      intro heq
      apply hc'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      rw [batchTerms_mle, heq, mle_laneT, ← Shared.sumTo_scale]
      exact sumTo_congr _ (fun x _ => mul_assoc _ _ _)
    | row r =>
      have hr := hrow r rfl
      simp only [srcsProg, srcsN]
      rw [show 1 + g'.stride + srcsN hs + N = 1 + (g'.stride + (srcsN hs + N)) by omega]
      have hbl : (PointerLink.One.bitsPt r g'.m : List R).length = g'.ah.m := by
        simp [PointerLink.One.bitsPt, Geo.ah]
      refine Bound.mono (Bound.segBatch h2 hS node h0 h1 hnd (hostTab nv g'.ah (PointerLink.One.bitsPt r g'.m) V)
        (fun x hx e he => by rw [← hostPt_mle nv g'.ah V hbl hx]; exact hQ _ e he)
        (ClaimVals.cons (Val.at hl2) .nil) ?_ (srcsN hs + N)) (by simpa [srcCost] using hX)
      intro heq
      apply hne
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      rw [heq]
      unfold segTrue
      show _ = sumTo (fun v => mul (PointerLink.ind r v) _) _
      rw [PointerLink.sum_ind_mul _ r _ hr]
      unfold laneT
      refine sumTo_congr _ (fun x _ => ?_)
      congr 1
      show mle (fun u => V (Geo.idx nv g' u x)) (PointerLink.One.bitsPt r g'.m) = _
      rw [mle_bitsPt, Nat.mod_eq_of_lt hr]
  | h :: hs, o, i, dr, env, q + 1, hq, g', hsrc, hrow, hX, hl, hne => by
    have hq' : q < hs.length := by simpa using hq
    have h3 := vals_pos h
    simp only [sumVals] at hl
    refine srcsProg_cons_any h2 node nv τb γ ρ h hs o i dr env (by omega) (fun i' dr' ext => ?_)
    refine srcsProg_bad h2 hS node h0 h1 hnd nv τb γ ρ V hQ hs (o + h.vals) i' dr' (env ++ ext) q
      (by simpa using hq) g' hsrc hrow hX (by simp; omega) ?_
    have hlt : o + h.vals + sumVals (hs.take q) + 2 < env.length := by
      have := sumVals_take_lt hs q hq'; have := vals_pos hs[q]; omega
    rw [HiddenAligned.getD_append_lt hlt]
    simpa [List.take_succ_cons, sumVals, Nat.add_assoc] using hne

/-! ### The public tables -/

/-- The public tables' checks pass a bound on. -/
theorem pubProg_any (τb γ ρ : List R) {k : VProg R (List R)} {i : Nat} {dr env : List R} {n Y : Nat}
    (hk : Bound Q msg S k i dr env n Y) :
    ∀ (hs : List AdjHost) (o : Nat), Bound Q msg S (pubProg τb γ ρ hs o k) i dr env n Y
  | [], _ => hk
  | ⟨ports, record, tgt, src, chain⟩ :: hs, o => by
    cases src with
    | pub ent => exact Bound.check fun _ => pubProg_any τb γ ρ hk hs _
    | host => exact pubProg_any τb γ ρ hk hs _
    | seg _ => exact pubProg_any τb γ ρ hk hs _

/-- **A public host whose `N~(ρ)` is not its rows'** is refused at its check. -/
theorem pubProg_bad (h2 : Char2 R) (τb γ ρ : List R) {k : VProg R (List R)} {i : Nat} {dr env : List R} {n Y : Nat} :
    ∀ (hs : List AdjHost) (o q : Nat) (hq : q < hs.length) (ent : Nat → List Nat), hs[q].src = .pub ent →
      env.getD (o + sumVals (hs.take q) + 2) zero ≠ pubN τb γ ρ hs[q].tgt ent →
      Bound Q msg S (pubProg τb γ ρ hs o k) i dr env n Y
  | ⟨ports, record, tgt, src, chain⟩ :: hs, o, 0, _, ent, hsrc, hne => by
    simp only [List.getElem_cons_zero] at hsrc hne
    subst hsrc
    simp only [List.take_zero, sumVals, Nat.add_zero] at hne
    refine Bound.check fun hx => absurd ?_ hne
    rw [Lin.eval_plus, eval_at_wire, Lin.eval_const] at hx
    exact eq_of_add_char2 h2 hx
  | ⟨ports, record, tgt, src, chain⟩ :: hs, o, q + 1, hq, ent, hsrc, hne => by
    have hq' : q < hs.length := by simpa using hq
    have ih := fun o' (h' : env.getD (o' + sumVals (hs.take q) + 2) zero ≠ pubN τb γ ρ hs[q].tgt ent) =>
      pubProg_bad (k := k) (i := i) (dr := dr) (env := env) (n := n) (Y := Y) h2 τb γ ρ hs o' q
        (by simpa using hq) ent (by simpa using hsrc) h'
    have hne' : env.getD (o + AdjHost.vals ⟨ports, record, tgt, src, chain⟩ + sumVals (hs.take q) + 2) zero
        ≠ pubN τb γ ρ hs[q].tgt ent := by
      simpa [List.take_succ_cons, sumVals, Nat.add_assoc] using hne
    cases src with
    | pub ent' => exact Bound.check fun _ => ih _ hne'
    | host => exact ih _ hne'
    | seg _ => exact ih _ hne'

/-! ### The products and the final -/

/-- The products' values, host by host on the values `sv` from wire `o`. -/
def prodVals (sv : Nat → R) (δ0 : R) : List AdjHost → Nat → List R
  | [], _ => []
  | h :: hs, o => mul (sv o) (add (sv (o + 1)) (sv (o + 2))) ::
      ((if h.chain then [mul (sv (o + 3)) (add (sv o) δ0)] else []) ++ prodVals sv δ0 hs (o + h.vals))

/-- The values the shift check ends with, host by host from wire `o`: `(en, P, N, E)`, `E = 0`
for a host without the chain check. -/
def svVals (sv : Nat → R) : List AdjHost → Nat → List (GVals R)
  | [], _ => []
  | h :: hs, o => (sv o, sv (o + 1), sv (o + 2), if h.chain then sv (o + 3) else zero) :: svVals sv hs (o + h.vals)

omit [DecidableEq R] in
theorem eval_at_append {env pre : List R} {j : Nat} (hj : j < env.length) :
    (Lin.at' j).eval (wire zero (env ++ pre)) = env.getD j zero := by
  rw [eval_at_wire, HiddenAligned.getD_append_lt hj]

/-- **The products**: the run of `mulsProg` appends `prodVals` of the values on the wires. -/
theorem Bound.muls (δ0 : R) {k : VProg R (List R)} {n X : Nat} :
    ∀ (hs : List AdjHost) (o i : Nat) (dr env pre : List R), o + sumVals hs ≤ env.length →
      Bound Q msg S k i dr (env ++ pre ++ prodVals (fun j => env.getD j zero) δ0 hs o) n X →
      Bound Q msg S (mulsProg δ0 hs o k) i dr (env ++ pre) n X
  | [], o, i, dr, env, pre, _, hb => by simpa [prodVals, mulsProg] using hb
  | h :: hs, o, i, dr, env, pre, hl, hb => by
    have h3 := vals_pos h
    simp only [sumVals] at hl
    have hrest := Bound.muls (k := k) (n := n) (X := X) δ0 hs (o + h.vals) i dr env
    unfold mulsProg
    apply Bound.mul
    rw [eval_at_append (by omega), Lin.eval_plus, eval_at_append (by omega), eval_at_append (by omega)]
    cases hc : h.chain
    · rw [ite_eq_right Bool.false_ne_true]
      have := hrest (pre ++ [mul (env.getD o zero) (add (env.getD (o + 1) zero) (env.getD (o + 2) zero))]) (by omega)
        (by simpa [prodVals, hc, List.append_assoc] using hb)
      simpa [List.append_assoc] using this
    · rw [ite_eq_left rfl]
      have hv4 : h.vals = 4 := by unfold AdjHost.vals; rw [hc]; rfl
      rw [List.append_assoc env pre]
      apply Bound.mul
      rw [eval_at_append (by omega), Lin.eval_plus, eval_at_append (by omega), Lin.eval_const]
      have := hrest (pre ++ [mul (env.getD o zero) (add (env.getD (o + 1) zero) (env.getD (o + 2) zero)),
        mul (env.getD (o + 3) zero) (add (env.getD o zero) δ0)]) (by omega)
        (by simpa [prodVals, hc, List.append_assoc] using hb)
      simpa [List.append_assoc] using this

theorem Bound.muls0 (δ0 : R) {k : VProg R (List R)} {n X : Nat} (hs : List AdjHost) (o i : Nat) (dr env : List R)
    (hl : o + sumVals hs ≤ env.length)
    (hb : Bound Q msg S k i dr (env ++ prodVals (fun j => env.getD j zero) δ0 hs o) n X) :
    Bound Q msg S (mulsProg δ0 hs o k) i dr env n X := by
  have := Bound.muls (Q := Q) (msg := msg) (S := S) δ0 hs o i dr env [] hl (by simpa using hb)
  simpa using this

omit [DecidableEq R] in
theorem prodVals_length (sv : Nat → R) (δ0 : R) : ∀ (hs : List AdjHost) (o : Nat), (prodVals sv δ0 hs o).length = wts hs
  | [], _ => rfl
  | h :: hs, o => by
    unfold prodVals wts AdjHost.prods
    cases h.chain <;> simp [prodVals_length sv δ0 hs] <;> omega

omit [DecidableEq R] in
theorem val_mid (env post : List R) (a : R) : Val (env ++ a :: post) (Lin.at' env.length) a := by
  have := Val.at (env := env ++ a :: post) (i := env.length) (by simp)
  simpa [List.getD_eq_getElem?_getD] using this

omit [DecidableEq R] in
theorem val_mid1 (env post : List R) (a b : R) : Val (env ++ a :: b :: post) (Lin.at' (env.length + 1)) b := by
  have := Val.at (env := env ++ a :: b :: post) (i := env.length + 1) (by simp)
  simpa [List.getD_eq_getElem?_getD] using this

omit [DecidableEq R] in
theorem val_eq {env : List R} {f : Lin R} {a b : R} (h : Val env f a) (hab : a = b) : Val env f b := hab ▸ h

omit [DecidableEq R] in
/-- **The shift check's final on the sent values**: the form `sumForm` on the products has the
value `Σ_i w_i` of the hosts' finals (`PortChecks.GHost.finals`) on the sent values, in
characteristic 2. -/
theorem sumForm_val (h2 : Char2 R) (pv : Nat) (τ ρf : List R) (sv : Nat → R) :
    ∀ (hs : List AdjHost) (ghs : List (GHost R)) (o : Nat) (env w : List R),
      Both (fun h gh => gh.act.isSome = h.chain) hs ghs →
      Val (env ++ prodVals sv (eqPoints (List.replicate pv zero) (ρf.take pv)) hs o)
        (sumForm (eqPoints τ ρf) (eqPoints (τ.drop pv) (ρf.drop pv)) hs env.length w)
        (linComb zero ((ghs.zip (svVals sv hs o)).flatMap fun hv => hv.1.finals pv τ ρf hv.2) w)
  | [], [], o, env, w, .nil => by
    show Val _ (Lin.const zero) (linComb zero [] w)
    rw [show linComb zero ([] : List R) w = zero by cases w <;> rfl]
    exact Val.const _ zero
  | h :: hs, gh :: ghs, o, env, w, .cons hrel hrest => by
    simp only [List.zip_cons_cons, List.flatMap_cons, svVals]
    rw [PortChecks.linComb_append, PortChecks.GHost.finals_length]
    have hw : gh.weights = h.prods := by
      unfold PortChecks.GHost.weights AdjHost.prods
      cases hact : gh.act <;> rw [hact] at hrel <;> simp_all
    rw [hw]
    cases hc : h.chain
    · have hact : gh.act = none := by cases ha : gh.act <;> simp_all
      have hp : h.prods = 1 := by unfold AdjHost.prods; rw [hc]; rfl
      let p1 := mul (sv o) (add (sv (o + 1)) (sv (o + 2)))
      have ih := sumForm_val h2 pv τ ρf sv hs ghs (o + h.vals) (env ++ [p1]) (w.drop h.prods) hrest
      simp only [sumForm, hc, prodVals, ite_eq_right Bool.false_ne_true, List.nil_append]
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at ih
      rw [hp] at ih ⊢
      refine val_eq (((val_mid env _ p1).smul _).plus ih) ?_
      unfold PortChecks.GHost.finals
      rw [hact, PortChecks.linComb_one]
      congr 1
      show mul (mul (w.getD 0 zero) (eqPoints τ ρf)) (mul (sv o) (add (sv (o + 1)) (sv (o + 2))))
        = mul (w.getD 0 zero) (mul (eqPoints τ ρf) (mul (sv o) (sub (sv (o + 2)) (sv (o + 1)))))
      rw [sub_char2 h2]; field_alg
    · obtain ⟨act, hact⟩ : ∃ act, gh.act = some act := by
        cases ha : gh.act with
        | none => rw [ha] at hrel; simp [hc] at hrel
        | some a => exact ⟨a, rfl⟩
      have hp : h.prods = 2 := by unfold AdjHost.prods; rw [hc]; rfl
      let δ0 := eqPoints (List.replicate pv zero) (ρf.take pv)
      let p1 := mul (sv o) (add (sv (o + 1)) (sv (o + 2)))
      let p2 := mul (sv (o + 3)) (add (sv o) δ0)
      have ih := sumForm_val h2 pv τ ρf sv hs ghs (o + h.vals) (env ++ [p1, p2]) (w.drop h.prods) hrest
      simp only [sumForm, hc, prodVals]
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
        List.nil_append] at ih
      rw [hp] at ih ⊢
      refine val_eq ((((val_mid env _ p1).smul _).plus ((val_mid1 env _ p1 p2).smul _)).plus
        (by simpa [Nat.add_assoc] using ih)) ?_
      unfold PortChecks.GHost.finals
      rw [hact, PortChecks.linComb_two]
      congr 1
      show add (mul (mul (w.getD 0 zero) (eqPoints τ ρf)) (mul (sv o) (add (sv (o + 1)) (sv (o + 2)))))
          (mul (mul (w.getD 1 zero) (eqPoints (τ.drop pv) (ρf.drop pv))) (mul (sv (o + 3)) (add (sv o) δ0)))
        = add (mul (w.getD 0 zero) (mul (eqPoints τ ρf) (mul (sv o) (sub (sv (o + 2)) (sv (o + 1))))))
          (mul (w.getD 1 zero) (mul (eqPoints (τ.drop pv) (ρf.drop pv)) (mul (sv (o + 3)) (sub δ0 (sv o)))))
      rw [sub_char2 h2, sub_char2 h2]; field_alg

/-! ### The lane batch -/

/-- The lane batch's summand as terms: `Σ_i β^i W_i(v) T_i(v)`, `T_i` the gather read on lane `v`. -/
def laneTerms (V : Nat → R) (nv : Nat) (g : Geo) (β : R) : List (LClaim R) → List (Term R)
  | [] => []
  | c :: cs => (one, [Factor.full c.W, Factor.full (laneT V nv g c.L)]) ::
      (laneTerms V nv g β cs).map fun t => (mul β t.1, t.2)

/-- The true value of a lane claim: `Σ_v W(v) T(v)` over the segment's lanes. -/
def laneTruth (V : Nat → R) (nv : Nat) (g : Geo) (c : LClaim R) : R :=
  sumTo (fun v => mul (c.W v) (laneT V nv g c.L v)) (2 ^ g.m)

omit [DecidableEq R] in
theorem evalTerms_scale (β : R) (x : Nat) : ∀ ts : List (Term R),
    Dsig.Piop.Twist.evalTerms (ts.map fun t => (mul β t.1, t.2)) x = mul β (Dsig.Piop.Twist.evalTerms ts x)
  | [] => (LawfulCommRing.mul_zero β).symm
  | t :: ts => by
    show add (mul (mul β t.1) (prodAt t.2 x)) (Dsig.Piop.Twist.evalTerms (ts.map _) x)
      = mul β (add (mul t.1 (prodAt t.2 x)) (Dsig.Piop.Twist.evalTerms ts x))
    rw [evalTerms_scale β x ts, left_distrib, mul_assoc]

omit [DecidableEq R] in
theorem evalMle_scale (β : R) (ρ : List R) : ∀ ts : List (Term R),
    evalMle (ts.map fun t => (mul β t.1, t.2)) ρ = mul β (evalMle ts ρ)
  | [] => (LawfulCommRing.mul_zero β).symm
  | t :: ts => by
    show add (mul (mul β t.1) (prodMle t.2 ρ)) (evalMle (ts.map _) ρ) = mul β (add (mul t.1 (prodMle t.2 ρ)) (evalMle ts ρ))
    rw [evalMle_scale β ρ ts, left_distrib, mul_assoc]

omit [DecidableEq R] in
theorem laneTerms_cube (V : Nat → R) (nv : Nat) (g : Geo) (β : R) : ∀ cl : List (LClaim R),
    cubeSum (laneTerms V nv g β cl) g.m = Dsig.Spine.rlc β (cl.map (laneTruth V nv g))
  | [] => sumTo_eq_zero _ (fun _ _ => rfl)
  | c :: cs => by
    have ih := laneTerms_cube V nv g β cs
    unfold cubeSum at ih ⊢
    unfold laneTruth
    show sumTo (fun x => add (mul one (mul (c.W x) (mul (laneT V nv g c.L x) one)))
        (Dsig.Piop.Twist.evalTerms ((laneTerms V nv g β cs).map _) x)) (2 ^ g.m)
      = add (sumTo (fun v => mul (c.W v) (laneT V nv g c.L v)) (2 ^ g.m))
          (mul β (Dsig.Spine.rlc β (cs.map (laneTruth V nv g))))
    rw [← ih, ← Shared.sumTo_scale, ← sumTo_add]
    exact sumTo_congr _ (fun x _ => by rw [evalTerms_scale, one_mul, mul_one])

omit [DecidableEq R] in
theorem laneTerms_mle (V : Nat → R) (nv : Nat) (g : Geo) (β : R) (ρ2 : List R) : ∀ cl : List (LClaim R),
    evalMle (laneTerms V nv g β cl) ρ2
      = sumTo (fun x => mul (laneK β ρ2 cl x) (hostTab nv g.ah ρ2 V x)) (2 ^ g.stride)
  | [] => (sumTo_eq_zero _ (fun _ _ => LawfulCommRing.zero_mul _)).symm
  | c :: cs => by
    show add (mul one (mul (mle c.W ρ2) (mul (mle (laneT V nv g c.L) ρ2) one)))
        (evalMle ((laneTerms V nv g β cs).map _) ρ2) = _
    rw [evalMle_scale, laneTerms_mle V nv g β ρ2 cs, one_mul, mul_one, mle_laneT, ← Shared.sumTo_scale,
      ← Shared.sumTo_scale, ← sumTo_add]
    refine sumTo_congr _ (fun x _ => ?_)
    show _ = mul (add (mul (mle c.W ρ2) (c.L x)) (mul β (laneK β ρ2 cs x))) (hostTab nv g.ah ρ2 V x)
    field_alg

omit [DecidableEq R] in
theorem laneTerms_valid (V : Nat → R) (nv : Nat) (g : Geo) (β : R) : ∀ cl : List (LClaim R),
    TermsValid (laneTerms V nv g β cl) ∧ ∀ t ∈ laneTerms V nv g β cl, ∀ i, termDeg t i ≤ 2
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs => by
    obtain ⟨ih1, ih2⟩ := laneTerms_valid V nv g β cs
    refine ⟨fun t ht f hf => ?_, fun t ht i => ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact Factor.full_valid _
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact ih1 t' ht' f hf
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp [termDeg, Factor.full]
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact ih2 t' ht' i

/-- **The lane batch passes its continuation's bound on.** -/
theorem laneProg_any (h2 : Char2 R) (node : Nat → R) (nv : Nat) (g : Geo) (cl : List (LClaim R))
    {kk : Nat → VProg R (List R)} {N Y : Nat} (i : Nat) (dr env : List R) (hi : ∀ c ∈ cl, c.i < env.length)
    (hk : ∀ i' dr' ext, Bound Q msg S (kk (env ++ ext).length) i' dr' (env ++ ext) N Y) :
    Bound Q msg S (laneProg node nv g cl env.length kk) i dr env (1 + (g.m + (1 + (g.stride + N)))) Y := by
  have hv : ClaimVals env (cl.map LClaim.bc) (cl.map fun c => env.getD c.i zero) :=
    ClaimVals.map _ _ _ fun c hc => Val.at (hi c hc)
  unfold laneProg
  rw [show Y = 0 + Y from (Nat.zero_add Y).symm]
  refine Bound.coin (fun _ => false) (by simp) (fun β _ _ => ?_)
  refine Bound.rounds_any h2 node (deg := 2) (v := g.m) (by decide) (bTarget_val β hv)
    (fun ρ2 _ ext f' c' _ hf' => ?_)
  refine Bound.segBatch_any h2 node (ClaimVals.cons hf' .nil) (fun i' dr' ext' => ?_)
  have := hk i' dr' (ext ++ ext')
  simpa [List.append_assoc] using this

/-- **A lane claim whose value is not its true value** makes the lane and word batches accepted on
at most `(K - 1 + 2 m + 2 stride) / |S|` of their coins, whatever follows: `K - 1` values of `β`
hide it, the lane sum-check reaches a false claim except on `2 m / |S|` of its points, and the word
batch's one claim is then false. -/
theorem laneProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (nv : Nat) (g : Geo) (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e)
    (cl : List (LClaim R)) {kk : Nat → VProg R (List R)} {N : Nat} (i : Nat) (dr env : List R)
    (hi : ∀ c ∈ cl, c.i < env.length) (hbad : ∃ c ∈ cl, env.getD c.i zero ≠ laneTruth V nv g c) :
    Bound Q msg S (laneProg node nv g cl env.length kk) i dr env (1 + (g.m + (1 + (g.stride + N))))
      ((cl.length - 1) + (g.m * 2 + ((1 - 1) + g.stride * 2))) := by
  have hv : ClaimVals env (cl.map LClaim.bc) (cl.map fun c => env.getD c.i zero) :=
    ClaimVals.map _ _ _ fun c hc => Val.at (hi c hc)
  have hne : (cl.map fun c => env.getD c.i zero) ≠ cl.map (laneTruth V nv g) := by
    intro heq
    obtain ⟨c, hc, hcne⟩ := hbad
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have := congrArg (fun l => l[j]?) heq
    simp [hj] at this
    exact hcne this
  have hA := Dsig.Spine.batch_bad_challenges_le _ _ (by simp) hne S hS
  rw [List.length_map] at hA
  refine Bound.coin _ hA fun β _ hβ => ?_
  have hfalse : Dsig.Spine.rlc β (cl.map fun c => env.getD c.i zero) ≠ cubeSum (laneTerms V nv g β cl) g.m := by
    rw [laneTerms_cube]
    intro h
    rw [h] at hβ
    exact absurd hβ (by simp)
  obtain ⟨hval, hdeg⟩ := laneTerms_valid V nv g β cl
  refine Bound.rounds h2 hS node h0 h1 (deg := 2) (v := g.m) (by decide) hnd (bTarget_val β hv)
    (laneTerms V nv g β cl) hval hdeg hfalse (fun ρ2 hρ2 ext f' c' _ hf' hc' => ?_)
  have hρl : ρ2.length = g.m := tuples_length S g.m ρ2 hρ2
  refine Bound.segBatch h2 hS node h0 h1 hnd (hostTab nv g.ah ρ2 V)
    (fun x hx e he => by rw [← hostPt_mle nv g.ah V hρl hx]; exact hQ _ e he)
    (ClaimVals.cons hf' .nil) ?_ N
  intro heq
  apply hc'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  rw [laneTerms_mle]
  exact heq

end Pieces

/-! ## 7. A group, the groups, the link -/

/-- The lane claims of a host. -/
def AdjHost.nLane (h : AdjHost) : Nat := 2 + ((if h.isLocal then 1 else 0) + (if h.chain then 1 else 0))

def nLane : List AdjHost → Nat
  | [] => 0
  | h :: hs => h.nLane + nLane hs

/-- The cost of a group's lane and word batches. -/
def laneCost (G : AdjGroup) : Nat := (nLane G.hosts - 1) + (G.g.m * 2 + ((1 - 1) + G.g.stride * 2))

section Group

variable {R : Type} [LawfulField R] [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R}
  {S : List R}

omit [DecidableEq R] in
theorem laneClaims_length (τb γ π ρ : List R) : ∀ (hs : List AdjHost) (o : Nat),
    (laneClaims τb γ π ρ hs o).length = nLane hs
  | [], _ => rfl
  | h :: hs, o => by
    unfold laneClaims nLane
    rw [List.length_append, laneClaims_length τb γ π ρ hs]
    congr 1
    unfold hostLane AdjHost.nLane
    cases h.isLocal <;> cases h.chain <;> simp

omit [DecidableEq R] in
theorem laneClaims_lt (τb γ π ρ : List R) : ∀ (hs : List AdjHost) (o : Nat),
    ∀ c ∈ laneClaims τb γ π ρ hs o, c.i < o + sumVals hs
  | [], _, c, hc => absurd hc List.not_mem_nil
  | h :: hs, o, c, hc => by
    unfold laneClaims at hc
    have h3 := vals_pos h
    rcases List.mem_append.mp hc with hc | hc
    · unfold hostLane at hc
      simp only [sumVals]
      have hv : h.chain = true → 4 ≤ h.vals := fun hc => by unfold AdjHost.vals; rw [hc]; decide
      cases hl : h.isLocal <;> cases hch : h.chain <;> simp [hl, hch] at hc <;>
        rcases hc with rfl | rfl | rfl | rfl <;> simp <;> first | omega | (have := hv hch; omega)
    · have := laneClaims_lt τb γ π ρ hs (o + h.vals) c hc
      simp only [sumVals]; omega

omit [DecidableEq R] in
theorem wts_eq {V : Nat → R} {nv : Nat} {g : Geo} : ∀ {hs : List AdjHost} {ghs : List (GHost R)},
    Both (HostHolds V nv g) hs ghs → wts hs = groupWeights ghs
  | [], [], .nil => rfl
  | h :: hs, gh :: ghs, .cons hh hrest => by
    have ih := wts_eq hrest
    show h.prods + wts hs = gh.weights + (ghs.map GHost.weights).sum
    rw [ih]
    congr 1
    have h4 := hh.2.2.2
    unfold AdjHost.prods PortChecks.GHost.weights
    cases hact : gh.act <;> rw [hact] at h4 <;> simp at h4
    · rw [h4]; rfl
    · rw [h4.1]; rfl

omit [DecidableEq R] in
theorem act_chain {V : Nat → R} {nv : Nat} {g : Geo} {hs : List AdjHost} {ghs : List (GHost R)}
    (h : Both (HostHolds V nv g) hs ghs) : Both (fun h gh => gh.act.isSome = h.chain) hs ghs :=
  h.imp fun {h gh} hh => by
    have h4 := hh.2.2.2
    cases hact : gh.act <;> rw [hact] at h4 <;> simp at h4
    · simp [h4]
    · simp [h4.1]

omit [DecidableEq R] in
/-- **A sent value that is not the true one** is a lane claim's, a public table's or another
segment's `N~(ρ)`. -/
theorem bad_cases (V : Nat → R) (nv : Nat) (G : Geo) (pv : Nat) (τb γ ρf : List R) (hτb : τb.length = 6)
    (hpt : ρf.length = pv + G.m) (sv : Nat → R) :
    ∀ (hs : List AdjHost) (ghs : List (GHost R)) (o : Nat), Both (HostHolds V nv G) hs ghs →
      (∀ h ∈ hs, h.WF G) → (∀ gh ∈ ghs, gh.P ≤ 2 ^ pv) →
      svVals sv hs o ≠ ghs.map (fun gh => gh.trueVals pv G.m τb γ ρf) →
      (∃ c ∈ laneClaims τb γ (ρf.take pv) (ρf.drop pv) hs o, sv c.i ≠ laneTruth V nv G c) ∨
      (∃ q, q < hs.length ∧ ∃ hq : q < hs.length, ∃ ent, hs[q].src = .pub ent ∧
        sv (o + sumVals (hs.take q) + 2) ≠ pubN τb γ (ρf.drop pv) hs[q].tgt ent) ∨
      (∃ q, ∃ hq : q < hs.length, ∃ g', hs[q].src = .seg g' ∧ (∀ r, hs[q].tgt = .row r → r < 2 ^ g'.m) ∧
        sv (o + sumVals (hs.take q) + 2) ≠ segTrue V nv τb γ (ρf.drop pv) hs[q] g')
  | [], [], _, .nil, _, _, hne => absurd rfl hne
  | h :: hs, gh :: ghs, o, .cons hh hrest, hwf, hP, hne => by
    have hmem : ∀ c ∈ hostLane τb γ (ρf.take pv) (ρf.drop pv) h o,
        c ∈ laneClaims τb γ (ρf.take pv) (ρf.drop pv) (h :: hs) o := fun c hc => List.mem_append_left _ hc
    by_cases hhead : (sv o, sv (o + 1), sv (o + 2), if h.chain then sv (o + 3) else zero)
        = gh.trueVals pv G.m τb γ ρf
    · have htail : svVals sv hs (o + h.vals) ≠ ghs.map (fun gh => gh.trueVals pv G.m τb γ ρf) := by
        intro heq; apply hne; simp only [svVals, List.map_cons]; rw [hhead, heq]
      rcases bad_cases V nv G pv τb γ ρf hτb hpt sv hs ghs (o + h.vals) hrest
          (fun h' hh' => hwf h' (List.mem_cons_of_mem _ hh')) (fun g' hg' => hP g' (List.mem_cons_of_mem _ hg'))
          htail with ⟨c, hc, hcne⟩ | ⟨q, _, hq, ent, hsrc, hq'⟩ | ⟨q, hq, g', hsrc, hrow, hq'⟩
      · exact Or.inl ⟨c, List.mem_append_right _ hc, hcne⟩
      · refine Or.inr (Or.inl ⟨q + 1, by simpa using hq, by simpa using hq, ent, by simpa using hsrc, ?_⟩)
        simpa [List.take_succ_cons, sumVals, Nat.add_assoc] using hq'
      · refine Or.inr (Or.inr ⟨q + 1, by simpa using hq, g', by simpa using hsrc, by simpa using hrow, ?_⟩)
        simpa [List.take_succ_cons, sumVals, Nat.add_assoc] using hq'
    have hw := hwf h List.mem_cons_self
    have hPh := hP gh List.mem_cons_self
    have hρ : (ρf.drop pv).length = G.m := by simp [hpt]
    by_cases e1 : sv o = mle (gh.enT pv) ρf
    · by_cases e2 : sv (o + 1) = mle (gh.portT pv τb γ) ρf
      · by_cases e3 : sv (o + 2) = mle (gh.entryT pv τb γ) ρf
        · -- the active-lane value
          left
          have h4 := hh.2.2.2
          cases hact : gh.act with
          | none =>
            rw [hact] at h4
            exfalso; apply hhead
            unfold PortChecks.GHost.trueVals
            rw [hact, e1, e2, e3, h4]; rfl
          | some act =>
            rw [hact] at h4
            refine ⟨⟨o + 3, laneW (ρf.drop pv) (.shift 1), actG h.record⟩, hmem _ (by
              unfold hostLane; simp [h4.1]), ?_⟩
            intro e4
            apply hhead
            unfold PortChecks.GHost.trueVals
            rw [hact, e1, e2, e3, ite_eq_left h4.1]
            show _ = (_, _, _, mle (PortChecks.actT pv G.m act) ρf)
            rw [trueVals_act V nv G pv h gh hh hw act hact ρf hpt]
            exact congrArg _ (congrArg _ (congrArg _ e4))
        · -- the entry value, by source
          have he := hh.2.2.1
          have hwfs := hw.2.1
          cases hsrc : h.src with
          | host =>
            left
            refine ⟨⟨o + 2, laneW (ρf.drop pv) h.tgt, tupG τb γ h.record⟩, hmem _ (by
              unfold hostLane AdjHost.isLocal; simp [hsrc]), ?_⟩
            intro e
            apply e3
            rw [hsrc] at hwfs
            show sv (o + 2) = _
            rw [trueVals_entry_seg V nv G pv h gh G (fun u hu => by
                have := he u hu; unfold EntryHolds at this; rw [hsrc] at this; exact this)
              hwfs.1 hwfs.2 τb γ hτb ρf hpt]
            exact e
          | seg g' =>
            rw [hsrc] at hwfs
            refine Or.inr (Or.inr ⟨0, by simp, g', hsrc, hwfs.2, ?_⟩)
            intro e
            apply e3
            simp only [List.take_zero, sumVals, Nat.add_zero] at e
            rw [trueVals_entry_seg V nv G pv h gh g' (fun u hu => by
                have := he u hu; unfold EntryHolds at this; rw [hsrc] at this; exact this)
              hwfs.1 hwfs.2 τb γ hτb ρf hpt]
            exact e
          | pub ent =>
            refine Or.inr (Or.inl ⟨0, by simp, by simp, ent, hsrc, ?_⟩)
            intro e
            apply e3
            simp only [List.take_zero, sumVals, Nat.add_zero] at e
            rw [trueVals_entry_pub V nv G pv h gh ent hsrc hh τb γ ρf hpt]
            exact e
      · left
        refine ⟨⟨o + 1, eqTab (ρf.drop pv), portG τb γ (ρf.take pv) h.ports⟩, hmem _ (by unfold hostLane; simp), ?_⟩
        intro e; apply e2
        rw [trueVals_port V nv G pv h gh hh hw hPh τb γ hτb ρf hpt]
        exact e
    · left
      refine ⟨⟨o, eqTab (ρf.drop pv), enG (ρf.take pv) h.ports⟩, hmem _ (by unfold hostLane; simp), ?_⟩
      intro e; apply e1
      rw [trueVals_en V nv G pv h gh hh hw hPh ρf hpt]
      exact e

omit [LawfulField R] [DecidableEq R] in
theorem zparts {τb γ τ w : List R} {C pv m : Nat} (h1 : τb.length = 6) (h2 : γ.length = C) (h3 : τ.length = pv + m) :
    (((τb ++ γ ++ τ ++ w).take ((6 + C) + (pv + m))).take (6 + C)).take 6 = τb ∧
    (((τb ++ γ ++ τ ++ w).take ((6 + C) + (pv + m))).take (6 + C)).drop 6 = γ ∧
    ((τb ++ γ ++ τ ++ w).take ((6 + C) + (pv + m))).drop (6 + C) = τ ∧
    (τb ++ γ ++ τ ++ w).drop ((6 + C) + (pv + m)) = w := by
  have l1 : (τb ++ γ).length = 6 + C := by simp [h1, h2]
  have l2 : (τb ++ γ ++ τ).length = (6 + C) + (pv + m) := by simp [h1, h2, h3]; omega
  rw [List.take_left' l2, List.take_left' l1, List.drop_left' l2, List.drop_left' l1, List.take_left' h1,
    List.drop_left' h1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A group passes its continuation's bound on.** -/
theorem groupProg_any (h2 : Char2 R) (node : Nat → R) (nv : Nat) (τb γ : List R) (G : AdjGroup) (τ w : List R)
    {k : Nat → VProg R (List R)} {N Y : Nat} (hk : ∀ i' dr' env', Bound Q msg S (k env'.length) i' dr' env' N Y)
    (i : Nat) (dr env : List R) :
    Bound Q msg S (groupProg node nv τb γ G τ w env.length k) i dr env (G.coins + N) Y := by
  unfold groupProg
  rw [show G.coins + N = (G.pv + G.g.m) + (1 + (G.g.m + (1 + (G.g.stride + (srcsN G.hosts + N))))) by
    unfold AdjGroup.coins; omega]
  refine Bound.rounds_any h2 node (deg := 3) (v := G.pv + G.g.m) (by decide) (Val.const env zero)
    (fun ρf _ ext f' c' _ _ => ?_)
  refine Bound.recvs ?_
  generalize hE1 : env ++ ext ++ (List.range (sumVals G.hosts)).map
    (fun j => msg (i + 3 * (G.pv + G.g.m) + j) (dr ++ ρf)) = env1
  have hl1 : env1.length = (env ++ ext).length + sumVals G.hosts := by rw [← hE1]; simp; omega
  refine Bound.muls0 _ G.hosts _ _ _ env1 (by omega) ?_
  generalize hE2 : env1 ++ prodVals (fun j => env1.getD j zero) (eqPoints (List.replicate G.pv zero) (ρf.take G.pv))
    G.hosts (env ++ ext).length = env2
  have hl2 : env2.length = env1.length + wts G.hosts := by rw [← hE2]; simp [prodVals_length]
  refine Bound.check fun _ => pubProg_any _ _ _ ?_ _ _
  rw [show (env ++ ext).length + sumVals G.hosts + wts G.hosts = env2.length by omega]
  have hci := laneClaims_lt τb γ (ρf.take G.pv) (ρf.drop G.pv) G.hosts (env ++ ext).length
  refine laneProg_any h2 node nv G.g _ _ _ _ (fun c hc => by have := hci c hc; omega) (fun i' dr' ext' => ?_)
  exact srcsProg_any h2 node nv τb γ _ hk G.hosts _ i' dr' _ (by have : (env2 ++ ext').length = env2.length + ext'.length := List.length_append; omega)

/-- **A group whose defect is not zero at the bind coins** is accepted on at most
`(3 (pv + m) + X) / |S|` of its coins, whatever follows: the shift check from the claim `0` reaches
a false claim except on `3 (pv + m) / |S|` of its points, and then a sent value is not its true
value (`bad_cases`): a lane claim's (`laneProg_bad`), a public table's (refused) or another
segment's (`srcsProg_bad`). -/
theorem groupProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (nv C : Nat) (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e)
    (G : AdjGroup) (ghs : List (GHost R)) (hhold : Both (HostHolds V nv G.g) G.hosts ghs)
    (hwf : ∀ h ∈ G.hosts, h.WF G.g) (hP : ∀ gh ∈ ghs, gh.P ≤ 2 ^ G.pv)
    (τb γ τ w : List R) (hτb : τb.length = 6) (hγ : γ.length = C) (hτ : τ.length = G.pv + G.g.m)
    (hw : w.length = groupWeights ghs) (hdef : groupDefect G.pv G.g.m C ghs (τb ++ γ ++ τ ++ w) ≠ zero)
    {X : Nat} (hX : laneCost G ≤ X) (hXs : ∀ h ∈ G.hosts, srcCost h ≤ X) {k : Nat → VProg R (List R)} {N : Nat}
    (i : Nat) (dr env : List R) :
    Bound Q msg S (groupProg node nv τb γ G τ w env.length k) i dr env (G.coins + N) ((G.pv + G.g.m) * 3 + X) := by
  have hnd3 : NodesDistinct node 3 := fun a b ha hb hab => hnd a b (by omega) (by omega) hab
  have hzl : (τb ++ γ ++ τ ++ w).length = ((6 + C) + (G.pv + G.g.m)) + groupWeights ghs := by
    simp [hτb, hγ, hτ, hw]; omega
  obtain ⟨e1, e2, e3, e4⟩ := zparts (w := w) hτb hγ hτ
  have hcube := PortChecks.cubeSum_groupTerms G.pv G.g.m C ghs hP _ hzl
  rw [e1, e2, e3, e4] at hcube
  obtain ⟨hval, hdeg⟩ := PortChecks.groupTerms_valid G.pv G.g.m ghs τb γ τ w
  unfold groupProg
  rw [show G.coins + N = (G.pv + G.g.m) + (1 + (G.g.m + (1 + (G.g.stride + (srcsN G.hosts + N))))) by
    unfold AdjGroup.coins; omega]
  refine Bound.rounds h2 hS node h0 h1 (deg := 3) (v := G.pv + G.g.m) (by decide) hnd (Val.const env zero)
    (groupTerms G.pv G.g.m ghs τb γ τ w) hval hdeg (by rw [hcube]; exact fun h => hdef h.symm)
    (fun ρf hρf ext f' c' _ hf' hc' => ?_)
  have hρl : ρf.length = G.pv + G.g.m := tuples_length S _ ρf hρf
  have hev := PortChecks.evalMle_groupTerms G.pv G.g.m C ghs _ ρf hzl hρl
  unfold PortChecks.groupFinal PortChecks.groupTrueVals at hev
  rw [e1, e2, e3, e4] at hev
  rw [hev] at hc'
  refine Bound.recvs ?_
  generalize hE1 : env ++ ext ++ (List.range (sumVals G.hosts)).map
    (fun j => msg (i + 3 * (G.pv + G.g.m) + j) (dr ++ ρf)) = env1
  have hl1 : env1.length = (env ++ ext).length + sumVals G.hosts := by rw [← hE1]; simp; omega
  refine Bound.muls0 _ G.hosts _ _ _ env1 (by omega) ?_
  generalize hE2 : env1 ++ prodVals (fun j => env1.getD j zero) (eqPoints (List.replicate G.pv zero) (ρf.take G.pv))
    G.hosts (env ++ ext).length = env2
  have hl2 : env2.length = env1.length + wts G.hosts := by rw [← hE2]; simp [prodVals_length]
  refine Bound.check fun hchk => ?_
  -- the final on the sent values is the reduced claim, which is not the final on the true values
  have hsum := sumForm_val h2 G.pv τ ρf (fun j => env1.getD j zero) G.hosts ghs (env ++ ext).length env1 w
    (act_chain hhold)
  rw [hE2, hl1] at hsum
  have hf2 : f'.eval (wire zero env2) = c' := by
    rw [← hE2, ← hE1]
    have := (hf'.ext ((List.range (sumVals G.hosts)).map (fun j => msg (i + 3 * (G.pv + G.g.m) + j) (dr ++ ρf)) ++
      prodVals (fun j => env1.getD j zero) (eqPoints (List.replicate G.pv zero) (ρf.take G.pv)) G.hosts
        (env ++ ext).length)).here
    rw [← hE1] at this
    simpa [List.append_assoc] using this
  rw [Lin.eval_plus, hf2, hsum.here] at hchk
  have hsv : svVals (fun j => env1.getD j zero) G.hosts (env ++ ext).length
      ≠ ghs.map (fun gh => gh.trueVals G.pv G.g.m τb γ ρf) := by
    intro heq
    apply hc'
    rw [eq_of_add_char2 h2 hchk, heq]
  have hlt : ∀ j, j < env1.length → env2.getD j zero = env1.getD j zero := fun j hj => by
    rw [← hE2]; exact HiddenAligned.getD_append_lt hj
  have hci := laneClaims_lt τb γ (ρf.take G.pv) (ρf.drop G.pv) G.hosts (env ++ ext).length
  have hlen : (env ++ ext).length + sumVals G.hosts + wts G.hosts = env2.length := by omega
  rcases bad_cases V nv G.g G.pv τb γ ρf hτb hρl _ G.hosts ghs _ hhold hwf hP hsv with
    ⟨c, hc, hcne⟩ | ⟨q, _, hq, ent, hsrc, hne⟩ | ⟨q, hq, g', hsrc, hrow, hne⟩
  · refine pubProg_any _ _ _ ?_ _ _
    rw [hlen]
    refine Bound.mono (laneProg_bad h2 hS node h0 h1 hnd3 nv G.g V hQ _ _ _ env2
      (fun c hc => by have := hci c hc; omega)
      ⟨c, hc, by rw [hlt _ (by have := hci c hc; omega)]; exact hcne⟩) ?_
    rw [laneClaims_length]; exact hX
  · refine pubProg_bad h2 _ _ _ G.hosts _ q hq ent hsrc ?_
    have h3 := vals_pos G.hosts[q]
    have := sumVals_take_lt G.hosts q hq
    rw [hlt _ (by omega)]; exact hne
  · refine pubProg_any _ _ _ ?_ _ _
    rw [hlen]
    refine laneProg_any h2 node nv G.g _ _ _ _ (fun c hc => by have := hci c hc; omega) (fun i' dr' ext' => ?_)
    have h3 := vals_pos G.hosts[q]
    have := sumVals_take_lt G.hosts q hq
    refine srcsProg_bad h2 hS node h0 h1 hnd3 nv τb γ _ V hQ G.hosts _ i' dr' (env2 ++ ext') q hq g' hsrc hrow
      (hXs _ (List.getElem_mem hq)) (by have : (env2 ++ ext').length = env2.length + ext'.length := List.length_append; omega) ?_
    rw [HiddenAligned.getD_append_lt (by omega), hlt _ (by omega)]
    exact hne

/-! ### The groups and the link -/

theorem slice_split {α : Type} : ∀ (l : List α) (a b : Nat), l.take a ++ (l.drop a).take b = l.take (a + b)
  | [], a, b => by simp
  | x :: l, 0, b => by simp
  | x :: l, a + 1, b => by
    rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, slice_split l a b,
      show a + 1 + b = (a + b) + 1 by omega, List.take_succ_cons]

theorem drop_drop' {α : Type} : ∀ (l : List α) (a b : Nat), (l.drop a).drop b = l.drop (a + b)
  | l, 0, b => by simp
  | [], a + 1, b => by simp
  | x :: l, a + 1, b => by
    rw [List.drop_succ_cons, drop_drop' l a b, show a + 1 + b = (a + b) + 1 by omega, List.drop_succ_cons]

theorem bindN_take_lt : ∀ (Gs : List AdjGroup) (gi : Nat) (hgi : gi < Gs.length),
    bindN (Gs.take gi) + Gs[gi].bind ≤ bindN Gs
  | G :: Gs, 0, _ => by simp [bindN]
  | G :: Gs, gi + 1, hgi => by
    simp only [List.take_succ_cons, bindN, List.getElem_cons_succ]
    have := bindN_take_lt Gs gi (by simpa using hgi); omega

/-- **The groups**: if group `gi`'s defect is not zero at its bind coins, the groups are accepted on
at most `(3 (pv + m) + X) / |S|` of their coins. -/
theorem groupsProg_bad (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (nv C : Nat) (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e)
    (τb γ zs : List R) (hτb : τb.length = 6) (hγ : γ.length = C) {X : Nat} :
    ∀ (Gs : List AdjGroup) (off gi : Nat) (hgi : gi < Gs.length) (ghs : List (GHost R)),
      Both (HostHolds V nv Gs[gi].g) Gs[gi].hosts ghs → (∀ h ∈ Gs[gi].hosts, h.WF Gs[gi].g) →
      (∀ gh ∈ ghs, gh.P ≤ 2 ^ Gs[gi].pv) → off + bindN Gs ≤ zs.length →
      groupDefect Gs[gi].pv Gs[gi].g.m C ghs (τb ++ γ ++
          (zs.drop (off + bindN (Gs.take gi))).take (Gs[gi].pv + Gs[gi].g.m) ++
          (zs.drop (off + bindN (Gs.take gi) + (Gs[gi].pv + Gs[gi].g.m))).take (wts Gs[gi].hosts)) ≠ zero →
      laneCost Gs[gi] ≤ X → (∀ h ∈ Gs[gi].hosts, srcCost h ≤ X) →
      ∀ (i : Nat) (dr env : List R), Bound Q msg S (groupsProg node nv τb γ zs Gs off env.length) i dr env
        (groupsN Gs) ((Gs[gi].pv + Gs[gi].g.m) * 3 + X)
  | G :: Gs, off, 0, _, ghs, hhold, hwf, hP, hl, hdef, hX, hXs, i, dr, env => by
    simp only [List.getElem_cons_zero, List.take_zero, bindN, Nat.add_zero] at hhold hwf hP hl hdef hX hXs ⊢
    have hb : off + G.bind ≤ zs.length := by omega
    unfold AdjGroup.bind at hb
    exact groupProg_bad h2 hS node h0 h1 hnd nv C V hQ G ghs hhold hwf hP τb γ _ _ hτb hγ
      (by simp only [List.length_take, List.length_drop]; omega)
      (by rw [← wts_eq hhold]; simp only [List.length_take, List.length_drop]; omega) hdef hX hXs i dr env
  | G :: Gs, off, gi + 1, hgi, ghs, hhold, hwf, hP, hl, hdef, hX, hXs, i, dr, env => by
    have hgi' : gi < Gs.length := by simpa using hgi
    simp only [List.getElem_cons_succ] at hhold hwf hP hdef hX hXs ⊢
    simp only [bindN] at hl
    refine groupProg_any h2 node nv τb γ G _ _ (fun i' dr' env' => ?_) i dr env
    refine groupsProg_bad h2 hS node h0 h1 hnd nv C V hQ τb γ zs hτb hγ Gs (off + G.bind) gi hgi' ghs hhold hwf hP
      (by omega) ?_ hX hXs i' dr' env'
    simpa [List.take_succ_cons, bindN, Nat.add_assoc] using hdef

/-- **The adjacent link's bound.** If group `gi`'s check passes on few coins (`groupCheck … Small`,
the statement `SemVmLinks.region_rejects` gives for a region with a link that does not hold) and
the table holds its hosts, then on any strategy the verifier is accepted on at most
`(n_g + 3 (pv + m) + X) / |S|` of its coins, `n_g` the coins of the group check and `X` a bound on
the group's lane batch and on each of its reductions on other segments. -/
theorem adjProg_bound (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (L : AdjLink) (V : Nat → R) (hQ : ∀ x e, Q x e = true → mle V x = e)
    (gi : Nat) (hgi : gi < L.groups.length) (ghs : List (GHost R))
    (hhold : Both (HostHolds V L.nv L.groups[gi].g) L.groups[gi].hosts ghs)
    (hwf : ∀ h ∈ L.groups[gi].hosts, h.WF L.groups[gi].g) (hP : ∀ gh ∈ ghs, gh.P ≤ 2 ^ L.groups[gi].pv)
    (hsmall : (SemVmLinks.groupCheck L.groups[gi].pv L.groups[gi].g.m L.C ghs).Small S)
    {X : Nat} (hX : laneCost L.groups[gi] ≤ X) (hXs : ∀ h ∈ L.groups[gi].hosts, srcCost h ≤ X) :
    Bound Q msg S (adjProg node L) 0 [] [] L.coins
      ((SemVmLinks.groupCheck L.groups[gi].pv L.groups[gi].g.m L.C ghs).coins
        + ((L.groups[gi].pv + L.groups[gi].g.m) * 3 + X)) := by
  have hw := wts_eq hhold
  have hoff := bindN_take_lt L.groups gi hgi
  have hcoins : (SemVmLinks.groupCheck L.groups[gi].pv L.groups[gi].g.m L.C ghs).coins
      = (6 + L.C) + ((L.groups[gi].pv + L.groups[gi].g.m) + wts L.groups[gi].hosts) := by
    show ((6 + L.C) + (L.groups[gi].pv + L.groups[gi].g.m)) + groupWeights ghs = _
    rw [hw]; omega
  have hs' : ((tuples S ((6 + L.C) + ((L.groups[gi].pv + L.groups[gi].g.m) + wts L.groups[gi].hosts))).filter
        fun y => decide (groupDefect L.groups[gi].pv L.groups[gi].g.m L.C ghs y = zero)).length
        * S.length
      ≤ (SemVmLinks.groupCheck L.groups[gi].pv L.groups[gi].g.m L.C ghs).coins
        * S.length ^ ((6 + L.C) + ((L.groups[gi].pv + L.groups[gi].g.m) + wts L.groups[gi].hosts)) := by
    have := hsmall
    unfold SemVmLinks.CoinCheck.Small at this
    rw [hcoins] at this ⊢
    exact this
  have hA := count_gap S (6 + L.C) (bindN (L.groups.take gi))
    ((L.groups[gi].pv + L.groups[gi].g.m) + wts L.groups[gi].hosts)
    (bindN L.groups - bindN (L.groups.take gi) - L.groups[gi].bind) _ _ hs'
  rw [show (6 + L.C) + (bindN (L.groups.take gi) + ((L.groups[gi].pv + L.groups[gi].g.m) + wts L.groups[gi].hosts +
      (bindN L.groups - bindN (L.groups.take gi) - L.groups[gi].bind))) = 6 + (L.C + bindN L.groups) by
    unfold AdjGroup.bind at hoff ⊢; omega] at hA
  unfold adjProg AdjLink.coins
  refine Bound.coins _ hA (fun z hz hAz => ?_)
  have hzl : z.length = 6 + (L.C + bindN L.groups) := tuples_length S _ z hz
  have hdef := of_decide_eq_false hAz
  refine groupsProg_bad h2 hS node h0 h1 hnd L.nv L.C V hQ (z.take 6) ((z.drop 6).take L.C) (z.drop (6 + L.C))
    (by simp only [List.length_take, hzl]; omega) (by simp only [List.length_take, List.length_drop, hzl]; omega)
    L.groups 0 gi hgi ghs hhold hwf hP (by simp only [List.length_drop, hzl]; omega) ?_ hX hXs 0 ([] ++ z) []
  rw [Nat.zero_add, List.append_assoc (z.take 6 ++ _), slice_split,
    ← drop_drop' (z.drop (6 + L.C)) (bindN (L.groups.take gi)), slice_split]
  exact hdef

end Group

/-! ## 8. The adjacent, static and table links of a `sem_vm` trace -/

section Trace

open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine

variable {R : Type} [LawfulField R] [DecidableEq R] {S : List R}

theorem both_map {α β γ' : Type} {r : α → γ' → Prop} (f : β → γ') :
    ∀ {as : List α} {bs : List β}, Both (fun a b => r a (f b)) as bs → Both r as (bs.map f)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (both_map f hs)

/-- Word `w` of lane `u` of a region's table, `0` past its lanes. -/
def laneWord (t : SemSrc × List (Nat → BitVec 64)) (u w : Nat) : BitVec 64 :=
  match t.2[u]? with
  | some l => l w
  | none => 0

/-- **The committed table holds a link of region `t`** as host `h` of the group on segment `G`: the
host's ports are the link's and its chain check the region's; at every lane `u < 2^m` the table's
bits of each port's `en` and value words are the bits of the lane's words (zero past the region's
lanes); the entry each lane names is held at its target row (`EntryHolds`: the record's bits in the
source's lane, or the public table's row); a chain host's record starts with the `en` word, whose
bit 0 the table holds. -/
def LinkHolds (V : Nat → R) (nv : Nat) (G : Geo) (t : SemSrc × List (Nat → BitVec 64)) (h : AdjHost)
    (l : Link × Bool) : Prop :=
  h.ports = (l.1.hostAt 0).ports ∧ h.chain = l.2 ∧
  (∀ u, u < 2 ^ G.m → ∀ q ∈ h.ports, ∀ w ∈ q.en :: q.vals, ∀ b, b < 64 →
    V (Geo.idx nv G u (b + 64 * w)) = bitVal ((laneWord t u w).getLsbD b)) ∧
  (∀ u, u < 2 ^ G.m → EntryHolds V nv G h u (l.1.entry (l.1.ptr 0 0 u))) ∧
  (h.chain = true → h.record.headD 0 = wEn ∧
    ∀ v, v < 2 ^ G.m → V (Geo.idx nv G v (64 * wEn)) = bitVal ((laneWord t v wEn).getLsbD 0))

/-- **The committed table holds a trace's static links.** For each region with a lane and a link
of `adjacent_co`, some group of the adjacent link is on its segment, with its lane variables, the
port variables and the width of `γ` of `SemVmLinks.regionCheck`, and one host per link of
`regionLinks`, in order, that the table holds (`LinkHolds`). -/
def AdjHolds (L : AdjLink) (V : Nat → R) (b : SemBook) (T : Trace) : Prop :=
  ∀ t ∈ T.tabs, t.2 ≠ [] → regionLinks b T t ≠ [] →
    ∃ gi, ∃ hgi : gi < L.groups.length,
      L.groups[gi].g.m = lg t.2.length ∧ L.groups[gi].pv = regionPv b T t ∧ L.C = adjC b T ∧
      Both (LinkHolds V L.nv L.groups[gi].g t) L.groups[gi].hosts (regionLinks b T t)

/-- The ports of a region's static links have no indexed coordinate. -/
theorem regionLinks_addr (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) :
    ∀ l ∈ regionLinks b T t, ∀ q ∈ (l.1.hostAt 0).ports, q.addr = none := by
  intro l hl q hq
  unfold regionLinks at hl
  rcases List.mem_append.mp hl with h | h
  · split at h
    · exact absurd h List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp h
      exact (exec_shape ((execPorts_kinds _ q).mpr (Or.inr (Or.inl hq)))).1
  rcases List.mem_append.mp h with h | h
  · obtain ⟨W, _, rfl⟩ := List.mem_map.mp h
    exact (exec_shape ((execPorts_kinds _ q).mpr (Or.inl (List.mem_filter.mp hq).1))).1
  rcases List.mem_append.mp h with h | h
  · obtain ⟨tp, _, rfl⟩ := List.mem_map.mp h
    have hq' : q ∈ [(⟨tp.en, none, tp.portVals⟩ : Port)] := hq
    rw [List.mem_singleton.mp hq']
  · obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨e, _, he⟩ := mem_staticGroup hq
    exact staticPortOf_addr he

/-- The ports of a region's static links have their link's width, when the region has a lane. -/
theorem regionLinks_width (b : SemBook) (hbook : LinksWF b) (T : Trace)
    (hsrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs) (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ T.tabs)
    (hne : t.2 ≠ []) : ∀ l ∈ regionLinks b T t, ∀ q ∈ (l.1.hostAt 0).ports, q.vals.length = l.1.C := by
  intro l hl q hq
  have haddr := regionLinks_addr b T t l hl q hq
  unfold regionLinks at hl
  rcases List.mem_append.mp hl with h | h
  · split at h
    · exact absurd h List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp h
      rw [← portWidth_none haddr]
      exact (adjLink_wf b hbook t (fun _ => src_of_lanes hsrc ht hne)).1 _ List.mem_cons_self hne q hq
  rcases List.mem_append.mp h with h | h
  · obtain ⟨W, _, rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  rcases List.mem_append.mp h with h | h
  · obtain ⟨tp, htp, rfl⟩ := List.mem_map.mp h
    obtain ⟨e, he, het⟩ := List.mem_filterMap.mp htp
    have hte : Effect.tread tp ∈ (compile t.1).effects := by
      cases e <;> simp [treadOf] at het
      rw [← het]; exact he
    rw [← portWidth_none haddr]
    exact (tableLink_wf b hbook t (src_of_lanes hsrc ht hne) tp hte).1 _ List.mem_cons_self hne q hq
  · obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    rw [← portWidth_none haddr]
    exact (staticLink_wf b hbook T.tabs hsrc t ht key hq hne).1 _ List.mem_cons_self hne q hq

omit [DecidableEq R] in
theorem bitVal_zero_word (b : Nat) : (bitVal ((0#64 : BitVec 64).getLsbD b) : R) = zero := by
  simp [bitVal]

omit [DecidableEq R] in
/-- **A link the table holds is a host it holds**: `LinkHolds` gives `HostHolds` of the link's
`PortChecks.GHost` (`Link.gHost`, the region's active lanes for the chain host). -/
theorem link_host_holds (V : Nat → R) (nv : Nat) (G : Geo) (b : SemBook) (T : Trace)
    (t : SemSrc × List (Nat → BitVec 64)) (h : AdjHost) (l : Link × Bool) (hl : l ∈ regionLinks b T t)
    (hwidth : ∀ q ∈ (l.1.hostAt 0).ports, q.vals.length = l.1.C) (hlh : LinkHolds V nv G t h l) :
    HostHolds V nv G h (l.1.gHost (if l.2 then some (laneAct t) else none)) := by
  obtain ⟨ports, C, σ, entry, he⟩ := regionLinks_static b T t l hl
  have haddr := regionLinks_addr b T t l hl
  obtain ⟨L1, c⟩ := l
  simp only at he haddr hwidth hlh ⊢
  subst he
  obtain ⟨hp, hc, hbits, hent, hch⟩ := hlh
  have hp' : h.ports = ports := hp
  have haddr' : ∀ q ∈ ports, q.addr = none := haddr
  have hwidth' : ∀ q ∈ ports, q.vals.length = C := hwidth
  refine ⟨by show ports.length = h.ports.length; rw [hp'], fun p u hpP hu => ?_, fun u hu => hent u hu, ?_⟩
  · have hpP' : p < ports.length := hpP
    have hmem : ports[p] ∈ ports := List.getElem_mem hpP'
    have hpa : portAt h.ports p = ports[p] := by
      rw [hp']; unfold portAt; simp [List.getD_eq_getElem?_getD, hpP']
    have hq : ports[p] ∈ h.ports := by rw [hp']; exact hmem
    rw [hpa]
    have hb := hbits u hu _ hq
    refine ⟨?_, ?_, fun c hc b hb' => ?_⟩
    · have h0 := hb ports[p].en List.mem_cons_self 0 (by decide)
      rw [Nat.zero_add] at h0
      rw [h0]
      show Host.en ⟨t.2, ports⟩ p u = _
      unfold Host.en laneWord
      simp only [List.getElem?_eq_getElem hpP']
      cases t.2[u]? with
      | none => exact (bitVal_zero_word 0).symm
      | some w => rfl
    · show (Host.port ⟨t.2, ports⟩ C p u).length = ports[p].vals.length
      unfold Host.port
      simp only [List.getElem?_eq_getElem hpP']
      cases t.2[u]? with
      | none => simp [hwidth' _ hmem]
      | some w => simp [portWords_none (haddr' _ hmem)]
    · have hw : ports[p].vals.getD c 0 ∈ ports[p].en :: ports[p].vals :=
        List.mem_cons_of_mem _ (by simp [List.getD_eq_getElem?_getD, hc])
      rw [hb _ hw b hb']
      show bitVal (((Host.port ⟨t.2, ports⟩ C p u).getD c 0).testBit b) = _
      unfold Host.port laneWord
      simp only [List.getElem?_eq_getElem hpP']
      cases t.2[u]? with
      | none =>
        have hz : (List.replicate C 0).getD c 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
        show bitVal (((List.replicate C 0).getD c 0).testBit b) = bitVal ((0#64 : BitVec 64).getLsbD b)
        rw [hz]
        simp
      | some w => simp [portWords_none (haddr' _ hmem), List.getD_eq_getElem?_getD, hc, BitVec.getLsbD]
  · cases c with
    | false => exact hc
    | true =>
      refine ⟨hc, fun v hv => ?_⟩
      obtain ⟨hr, hV⟩ := hch hc
      rw [hr, hV v hv]
      unfold laneAct laneWord
      cases t.2[v]? with
      | none => exact (bitVal_zero_word 0).symm
      | some w => rfl

theorem Both.imp_mem {α β : Type} {r s : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, (∀ a b, b ∈ bs → r a b → s a b) → Both r as bs → Both s as bs
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, f, .cons h hs =>
    .cons (f _ _ List.mem_cons_self h) (Both.imp_mem (fun a b hb => f a b (List.mem_cons_of_mem _ hb)) hs)

/-- **A region's link that does not hold makes the adjacent link's run sound**: run `i` of the
proof is `adjProg node L` on a table that holds the trace's static links. -/
theorem region_checked (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (L : AdjLink) (V : Nat → R) (b : SemBook) (T : Trace)
    {Q : List R → R → Bool} (hQ : ∀ x e, Q x e = true → mle V x = e)
    (hwfL : ∀ G ∈ L.groups, ∀ h ∈ G.hosts, h.WF G.g)
    (cs : List (Co R (List R))) (i : Nat) (hi : i < cs.length) (hprog : cs[i].prog = adjProg node L)
    (hn : cs[i].n = L.coins) {Xg X : Nat}
    (hXg : ∀ G ∈ L.groups, laneCost G ≤ Xg ∧ ∀ h ∈ G.hosts, srcCost h ≤ Xg)
    (hX : ∀ G ∈ L.groups, ((6 + L.C) + (G.pv + G.g.m) + wts G.hosts) + ((G.pv + G.g.m) * 3 + Xg) ≤ X)
    (hbook : LinksWF b) (hsrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
    (hold : AdjHolds L V b T) (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ T.tabs) (hne2 : t.2 ≠ [])
    (l : Link × Bool) (hl : l ∈ regionLinks b T t) (hwf : l.1.WF) (hbad : ¬ l.1.Ok) :
    ∃ i, SoundRun S Q cs X i := by
  have hne : regionLinks b T t ≠ [] := fun h => by rw [h] at hl; exact absurd hl List.not_mem_nil
  obtain ⟨gi, hgi, hm, hpv, hC, hboth⟩ := hold t ht hne2 hne
  have hsmall := region_rejects (R := R) S hS b T t ht l hl hwf hbad
  unfold regionCheck at hsmall
  rw [← hm, ← hpv, ← hC] at hsmall
  have hhold := both_map (r := HostHolds V L.nv L.groups[gi].g)
    (fun l : Link × Bool => l.1.gHost (if l.2 then some (laneAct (R := R) t) else none))
    (Both.imp_mem (fun h l' hl' hlh => link_host_holds V L.nv L.groups[gi].g b T t h l' hl'
      (regionLinks_width b hbook T hsrc t ht hne2 l' hl') hlh) hboth)
  have hP : ∀ gh ∈ regionHosts (R := R) b T t, gh.P ≤ 2 ^ L.groups[gi].pv := by
    rw [hpv]; exact regionHosts_fit b T t
  have hG := List.getElem_mem hgi
  obtain ⟨hX1, hX2⟩ := hXg _ hG
  refine ⟨i, hi, fun msg => ?_⟩
  have hB := adjProg_bound (Q := Q) (msg := msg) h2 hS node h0 h1 hnd L V hQ gi hgi (regionHosts b T t) hhold
    (hwfL _ hG) hP hsmall hX1 hX2
  rw [hprog, hn]
  refine Nat.le_trans hB (Nat.mul_le_mul_right _ ?_)
  have := hX _ hG
  have hw : wts L.groups[gi].hosts = groupWeights (regionHosts (R := R) b T t) := wts_eq hhold
  show ((6 + L.C) + (L.groups[gi].pv + L.groups[gi].g.m)) + groupWeights (regionHosts (R := R) b T t) + _ ≤ X
  rw [← hw]; exact this

variable (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
  (hnd : NodesDistinct node 4) (L : AdjLink) (V : Nat → R) (b : SemBook) (T : Trace)
  {Q : List R → R → Bool} (hQ : ∀ x e, Q x e = true → mle V x = e)
  (hwfL : ∀ G ∈ L.groups, ∀ h ∈ G.hosts, h.WF G.g) (hbook : LinksWF b)
  (hsrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs)
  (cs : List (Co R (List R))) (i : Nat) (hi : i < cs.length) (hprog : cs[i].prog = adjProg node L)
  (hn : cs[i].n = L.coins) {Xg X : Nat}
  (hXg : ∀ G ∈ L.groups, laneCost G ≤ Xg ∧ ∀ h ∈ G.hosts, srcCost h ≤ Xg)
  (hX : ∀ G ∈ L.groups, ((6 + L.C) + (G.pv + G.g.m) + wts G.hosts) + ((G.pv + G.g.m) * 3 + Xg) ≤ X)
  (hold : AdjHolds L V b T)
include h2 hS h0 h1 hnd hQ hwfL hbook hsrc hi hprog hn hXg hX hold

/-- **`LinkRuns.adj`**: run `i` of the proof is the adjacent link's verifier `adjProg node L` on a
table that holds the trace's static links (`AdjHolds`), so a region whose adjacent ports do not
hold their next lane makes that run sound with `X` at least `n_g + 3 (pv + m) + X_g` for every
group, `n_g` the coins of its group check. -/
theorem adj_checked : ∀ t ∈ T.tabs, Checked S Q cs X (adjLink t).Ok := by
  intro t ht hbad
  by_cases hemp : (compile t.1).adjPorts.isEmpty = true
  · exact absurd (Link.static_ok_of_no_ports (H := ⟨t.2, (compile t.1).adjPorts⟩)
      (C := (compile t.1).record.length) (σ := (· + 1)) (entry := tabRec (compile t.1).record.length t)
      (List.isEmpty_iff.mp hemp)) hbad
  have hl : (adjLink t, chainOf b t.1) ∈ regionLinks b T t := by
    unfold regionLinks
    rw [ite_eq_right hemp]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨_, _, u, hu, _, _⟩ := Link.static_not_ok (H := ⟨t.2, (compile t.1).adjPorts⟩)
    (C := (compile t.1).record.length) (σ := (· + 1)) (entry := tabRec (compile t.1).record.length t) hbad
  exact region_checked h2 hS node h0 h1 hnd L V b T hQ hwfL cs i hi hprog hn hXg hX hbook hsrc hold t ht
    (ne_nil_of_lt hu) _ hl (adjLink_wf b hbook t (fun hne => src_of_lanes hsrc ht hne)) hbad

/-- **`LinkRuns.static`**: a static group of a region that does not hold its source's rows makes
the adjacent link's run sound. -/
theorem static_checked : ∀ t ∈ T.tabs, ∀ key, Checked S Q cs X (staticLink b T.tabs t key).Ok := by
  intro t ht key hbad
  obtain ⟨p, hp, u, hu, _, _⟩ := Link.static_not_ok (H := ⟨t.2, staticGroup (compile t.1) key⟩)
    (C := bookWidth b key.1) (σ := key.2.rowOf) (entry := staticEntry T.tabs (bookWidth b key.1) key.1) hbad
  have hq : (⟨t.2, staticGroup (compile t.1) key⟩ : Host).ports[p] ∈ staticGroup (compile t.1) key :=
    List.getElem_mem hp
  have hk : key ∈ staticKeys (compile t.1) := by
    apply Classical.byContradiction
    intro hk
    have h0' := staticGroup_nil (compile t.1) key hk
    simp [h0'] at hp
  have hl : (staticLink b T.tabs t key, false) ∈ regionLinks b T t := by
    unfold regionLinks
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨key, hk, rfl⟩)))
  exact region_checked h2 hS node h0 h1 hnd L V b T hQ hwfL cs i hi hprog hn hXg hX hbook hsrc hold t ht
    (ne_nil_of_lt hu) _ hl (staticLink_wf b hbook T.tabs hsrc t ht key hq (ne_nil_of_lt hu)) hbad

/-- **`LinkRuns.table`**: a table read of a region that does not hold its public table's row makes
the adjacent link's run sound. -/
theorem table_checked : ∀ t ∈ T.tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects →
    Checked S Q cs X (tableLink t tp).Ok := by
  intro t ht tp htp hbad
  obtain ⟨p, hp, u, hu, _, _⟩ := Link.static_not_ok (H := ⟨t.2, [⟨tp.en, none, tp.portVals⟩]⟩)
    (C := 2 + tp.vals.length) (σ := tp.pos.rowOf) (entry := tableEntry tp) hbad
  have hl : (tableLink t tp, false) ∈ regionLinks b T t := by
    unfold regionLinks
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨tp, List.mem_filterMap.mpr ⟨_, htp, rfl⟩, rfl⟩)))
  exact region_checked h2 hS node h0 h1 hnd L V b T hQ hwfL cs i hi hprog hn hXg hX hbook hsrc hold t ht
    (ne_nil_of_lt hu) _ hl (tableLink_wf b hbook t (src_of_lanes hsrc ht (ne_nil_of_lt hu)) tp htp) hbad

end Trace

#assert_std_axioms count_gap trueVals_en trueVals_port trueVals_entry_seg trueVals_entry_pub trueVals_act
  srcsProg_any srcsProg_bad pubProg_any pubProg_bad Bound.muls sumForm_val laneProg_any laneProg_bad
  bad_cases groupProg_any groupProg_bad groupsProg_bad adjProg_bound regionLinks_addr regionLinks_width
  link_host_holds region_checked adj_checked
  static_checked table_checked

end PanZk.Zkvm.HiddenAdjacent

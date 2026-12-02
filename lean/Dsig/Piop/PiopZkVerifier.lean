/-
# `Dsig.Piop.PiopZkVerifier` — the hiding-mode `dsig-piop` verifier, step for step

`crates/dsig-piop/src/zk.rs::verify_zk` up to its WHIR openings (`verify_zk_piop`), over a
`CanonicalDescriptor`, written once against an abstract channel (`ZChan`) like
`Dsig.Piop.Verifier.verify`:

* `zInteractive P`: the interactive verifier the soundness theorems are about; message `k` is
  `P pre k` for the challenges `pre` drawn before it.
* `Dsig.Piop.PiopZkFs.zfsChan`: the Fiat-Shamir channel over the proof bytes, used by the
  differential KAT (`PiopZkKat.lean`) against `zk::verify_zk_unopened`.

The protocol (`zk.rs`, module doc): every committed column `C` on `n` row variables is extended
to a blinded `C^` on `max(n, 3) + 2 = max(n + 2, 5)` variables (`C^(x, 0, ..., 0) = C(x)`,
giving at least 24 base-field blinders for up to three extension-field openings even on small
tables `n ≤ 2`), and every sum-check is Libra-masked. The row selector `sliceMask n pt` is
`Π_{i ≥ n} (1 - pt[i])`, which collapses to `(1 - z0)(1 - z1)` for `n ≥ 3` and additionally
zero-selects the padding coordinates `n .. 2` for `n ≤ 2`. After the
batch commitment, `alpha` and `beta` are drawn and the blinded inverses `psi^` are committed: the
bus terms of each table are cut into consecutive groups of at most `K` (`groupsOf`, Rust's
`PsiGroups`), and group `j` has one `psi_j^` with `psi_j^(x, 0, ..., 0) = 1 / D_j(x)`,
`D_j = Π_{i ∈ j} den_i`. Then, in order:

1. per table with a gate: a masked zerocheck over `m_t = max(n_t, 3) + 2` variables of
   `eq(tau, ·) · sliceMask(n_t, ·) · Σ_j gamma^j gate_j(C^)`;
2. per table with a bus term: the inverse check over `m_t = max(n_t, 3) + 2` variables, a masked
   zerocheck of `eq(tau, ·) · sliceMask(n_t, ·) · Σ_j iota^j (D_j psi_j - 1)` over its groups, of
   degree `3 + max |group|`;
3. the channel check: one masked sum-check over `n_max + 2` variables (`n_max = max(max_t n_t, 3)`)
   of `Σ_groups sliceMask(n_t, sub_pt) · 2^-(n_max - max(n_t, 3)) · N_j · psi_j` (plus the
   corresponding `evalChecks` terms) against `0`, with `sub_pt = (pt_bus[..max(n_t, 3)], zeta)`
   and `N_j = Σ_{i ∈ j} lambda^bus_i num_i Π_{i' ∈ j, i' ≠ i} den_i'` (`groupFrac`), of degree
   `2 + max |group|`. With `K = 1` every group is one term and `N_j = lambda^bus num`.

A masked sum-check (`replay_masked_sumcheck`) receives `S_G`, draws `rho`, runs the rounds from
`rho S_G` with `d_zk = 2^ell - 1` values each, receives the mask values `g_i(r_i)` and returns
`F(r) = reduced - rho Σ g_i(r_i)`. The output is the claims the WHIR openings then check: on the
committed columns `C^` (`ColClaim`), on the Libra mask of each slot (`LibraClaim`), and on each
base-field limb of each group's `psi^` (`PsiClaim`); `combine` is `Σ_l limb_l v_l` with `limb l`
the `l`-th basis element of the field over `F_p` (`X^l` in `Ext5`).

A descriptor with a second phase (`Dsig.Ir.SecondPhase`) has, between the batch commitment and
`alpha`: the external bytes (a commitment the caller binds, received like one), the second-phase
challenge `c`, the second-phase public columns `pub2 c` (computed by the verifier, absorbed, never
received), and the commitment to the second-phase committed columns. Every later step reads the
public columns `phaseMerge d pub (pub2 c)`.

Scope: `verifyZk` models bus-balance (`gkrTables`), `evalChecks` (`evalTables`, drawing `rho` and
`eps` / `eval_channel_weights` inside `channelZ`), two-phase descriptors (`phase2Z`), and
small-table blinding (`max(n, 3) + 2 = max(n + 2, 5)` matching `zk.rs::blinded_column_vars`).
The WHIR schedule lookup (`whir_plan`, a `Shape` error for sizes without a shipped schedule),
the WHIR openings, and `keccakCalls` are outside this model. As in `PiopVerifier`, the model is
total where Rust is not on descriptors `validateDescriptor` or `validateEvalChecks` reject.
-/
import Dsig.Piop.PiopVerifier
import Dsig.Ir.SecondPhase

namespace Dsig.Piop.ZkVerifier

open Dsig.Ir Dsig.Piop.Twist Dsig.Piop.Verifier CommRingOps

set_option autoImplicit false

/-- Why the hiding-mode verifier rejected (`ZkVerifyError`, with table indices). -/
inductive ZErr where
  | shape
  | parse (what : String)
  | zerocheck (table : Nat)
  | inverse (table : Nat)
  | channel
  | unmodelled (what : String)
  deriving DecidableEq, Repr

/-- A source of prover messages and challenges. `recv σ label n` delivers a list of `n` field
elements (`label` is its transcript label), `count σ n` a list length the verifier expects to be
`n`, `blob σ label` a commitment, `pubs σ label cols` binds public columns the verifier computed. -/
structure ZChan (F σ : Type) where
  recv : σ → List UInt8 → Nat → Except ZErr (List F × σ)
  count : σ → Nat → Except ZErr σ
  blob : σ → List UInt8 → Except ZErr σ
  draw : σ → Except ZErr (F × σ)
  pubs : σ → List UInt8 → List (List Fp61) → Except ZErr σ

/-- The interactive channel: message `k` is `P pre k` and must have the length the verifier
expects; challenges are read off the tuple. -/
def zInteractive {F : Type} (P : List F → Nat → List F) : ZChan F (ISt F) where
  recv s _ n :=
    let m := P s.pre s.k
    if m.length = n then .ok (m, { s with k := s.k + 1 }) else .error .shape
  count s _ := .ok s
  blob s _ := .ok s
  draw s := match s.rest with
    | r :: rs => .ok (r, { s with pre := s.pre ++ [r], rest := rs })
    | [] => .error (.parse "challenges")
  pubs s _ _ := .ok s

/-- A claim on committed column `column` of table `table`: `C^` has `value` at `point`. -/
structure ColClaim (F : Type) where
  table : Nat
  column : Nat
  point : List F
  value : F

/-- A claim on the Libra mask of `slot`, a polynomial of degree `2^ell - 1`: `g(r) = value`. -/
structure LibraClaim (F : Type) where
  slot : Nat
  ell : Nat
  r : F
  value : F

/-- A claim on limb `limb` of the blinded inverse `psi^` of group `group` of bus terms (groups
numbered table by table, in `gkrTables` order). -/
structure PsiClaim (F : Type) where
  group : Nat
  limb : Nat
  point : List F
  value : F

structure ZClaims (F : Type) where
  cols : List (ColClaim F)
  libra : List (LibraClaim F)
  psi : List (PsiClaim F)

def ZClaims.empty {F : Type} : ZClaims F := ⟨[], [], []⟩

def ZClaims.app {F : Type} (a b : ZClaims F) : ZClaims F :=
  ⟨a.cols ++ b.cols, a.libra ++ b.libra, a.psi ++ b.psi⟩

def labelBatch : List UInt8 := "dsig-piop/zk/batch-commit".toUTF8.toList
def labelPsiCommit : List UInt8 := "dsig-piop/zk/psi-commit".toUTF8.toList
def labelMaskSum : List UInt8 := "dsig-piop/zk/mask-sum".toUTF8.toList
def labelRound : List UInt8 := "dsig-piop/zk/sc-round".toUTF8.toList
def labelLibra : List UInt8 := "dsig-piop/zk/libra-evals".toUTF8.toList
def labelZcEvals : List UInt8 := "dsig-piop/zk/zc-evals".toUTF8.toList
def labelInvCol : List UInt8 := "dsig-piop/zk/inv-col-evals".toUTF8.toList
def labelInvPsi : List UInt8 := "dsig-piop/zk/inv-psi-evals".toUTF8.toList
def labelBusCol : List UInt8 := "dsig-piop/zk/bus-col-evals".toUTF8.toList
def labelBusPsi : List UInt8 := "dsig-piop/zk/bus-psi-evals".toUTF8.toList
def labelEvalCol : List UInt8 := "dsig-piop/zk/eval-col-evals".toUTF8.toList
def labelPhase2External : List UInt8 := "dsig-piop/zk/phase2-external".toUTF8.toList
def labelPhase2Public : List UInt8 := "dsig-piop/zk/phase2-public".toUTF8.toList
def labelPhase2Commit : List UInt8 := "dsig-piop/zk/phase2-commit".toUTF8.toList

/-- The second-phase columns of kind `pred`, in the descriptor's (table, column) order. -/
def secondColumns (d : CanonicalDescriptor) (pred : EmitColumn → Bool) : List (EmitTable × EmitColumn) :=
  match d.secondPhase with
  | none => []
  | some sp => sp.columns.filterMap (fun (tn, cn) => do
      let t ← findTable d tn
      let c ← findColumn t cn
      if pred c then some (t, c) else none)

/-- The rows of every second-phase public column of `pub`, as `absorb_second_public` absorbs them. -/
def secondPublicRows (d : CanonicalDescriptor) (pub : TableAssignment) : List (List Fp61) :=
  (secondColumns d isPubCol).map (fun (t, c) => (List.range (2 ^ t.logRows)).map (pub t.name c.name))

/-- `power_mask_degree`'s `ell`: the least `ell` with `2^ell > rawDeg`. -/
def ellOf (rawDeg : Nat) : Nat := Nat.log2 (rawDeg + 1).nextPowerOfTwo

/-- `d_zk = 2^ell - 1`, the masked round degree. -/
def dzkOf (rawDeg : Nat) : Nat := 2 ^ ellOf rawDeg - 1

/-- Minimum padded row width (`MIN_BLINDED_ROW_VARS` in `zk.rs`), guaranteeing at least 24 base-field
blinders (`3 * 2^3`) for up to three extension-field openings per column. -/
def minBlindedRowVars : Nat := 3

/-- Padded row-variable width of a table with `logRows` rows (`log_rows.max(MIN_BLINDED_ROW_VARS)`). -/
def rowVars (logRows : Nat) : Nat := max logRows minBlindedRowVars

/-- The largest padded row width (`max(max_t log_rows, 3)`, matching `zk.rs`). -/
def nMax (d : CanonicalDescriptor) : Nat :=
  max (if d.tables.isEmpty then 0 else (d.tables.map (·.logRows)).foldr max 0) minBlindedRowVars

/-- Padded row-variable width of table `ti`. -/
def rOf (d : CanonicalDescriptor) (ti : Nat) : Nat := rowVars (d.tables.getD ti ⟨"", 0, []⟩).logRows

/-- The number of sum-check rounds of the zerocheck or inverse check of table `ti`
(`blinded_column_vars(log_rows) = max(log_rows, 3) + 2 = max(log_rows + 2, 5)`). -/
def mOf (d : CanonicalDescriptor) (ti : Nat) : Nat := rOf d ti + 2

/-- `xs` cut into consecutive runs of `K` (the last one shorter); `K = 0` is read as `1`
(Rust refuses it before any proof is made or read). -/
def groupsOf {α : Type} (K : Nat) (xs : List α) : List (List α) :=
  if _h : xs.length ≤ max K 1 then (if xs.isEmpty then [] else [xs])
  else xs.take (max K 1) :: groupsOf K (xs.drop (max K 1))
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

/-- The groups of table `ti`'s bus terms. -/
def groupsAt (d : CanonicalDescriptor) (K ti : Nat) : List (List (Nat × Nat)) := groupsOf K (termsOf d ti)

/-- The largest group of table `ti` (`1` without any). -/
def maxGroup (d : CanonicalDescriptor) (K ti : Nat) : Nat := ((groupsAt d K ti).map List.length).foldr max 1

section Verifier

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (limb : Nat → F)
  {σ : Type} (ch : ZChan F σ)

def sumF (xs : List F) : F := xs.foldr add zero

/-- `combine_ext5_limbs`: `Σ_l limb_l v_l`. -/
def combine (vs : List F) : F := sumF ((List.range 5).map (fun l => mul (limb l) (vs.getD l zero)))

def drawN : Nat → σ → Except ZErr (List F × σ)
  | 0, s => .ok ([], s)
  | n + 1, s => do
    let (r, s) ← ch.draw s
    let (rs, s) ← drawN n s
    .ok (r :: rs, s)

/-- The rounds of a masked sum-check: `rounds` messages of `deg` values each (`evals[0]`,
`evals[2..]`), the value at `1` derived from the claim. -/
def scZ (deg : Nat) : Nat → F → List F → σ → Except ZErr ((List F × F) × σ)
  | 0, c, pt, s => .ok ((pt, c), s)
  | n + 1, c, pt, s => do
    let (msg, s) ← ch.recv s labelRound deg
    let (r, s) ← ch.draw s
    scZ deg n (nodeNextRust (node ι) c msg r) (pt ++ [r]) s

/-- **`replay_masked_sumcheck`**: `S_G`, `rho`, the rounds from `rho S_G`, the mask values. Returns
the point, `F(r) = reduced - rho Σ g_i(r_i)`, and the Libra claims of slots `slot0 + i`. -/
def maskedSc (rounds rawDeg slot0 : Nat) (s : σ) :
    Except ZErr (((List F × F) × List (LibraClaim F)) × σ) := do
  let s ← ch.count s rounds
  let (ms, s) ← ch.recv s labelMaskSum 1
  let (rho, s) ← ch.draw s
  let ((pt, red), s) ← scZ ι ch (dzkOf rawDeg) rounds (mul rho (ms.getD 0 zero)) [] s
  let (ge, s) ← ch.recv s labelLibra rounds
  let lc := (pt.zip ge).zipIdx.map (fun ((r, g), i) => (⟨slot0 + i, ellOf rawDeg, r, g⟩ : LibraClaim F))
  .ok (((pt, sub red (mul rho (sumF ge))), lc), s)

/-- Multilinear selector of the original rows inside a blinded column:
`Π_{i ≥ n} (1 - pt[i])` (`row_selector` in `zk.rs`). -/
def sliceMask (n : Nat) (pt : List F) : F :=
  (pt.drop n).foldl (fun acc z => mul acc (sub one z)) one

/-- `eval_col_ext` over `refs`: committed columns' values are received (and become claims on
`C^`); public and preprocessed ones are their multilinear extension times `(1 - z0)(1 - z1)`. -/
def readZ (d : CanonicalDescriptor) (pub : TableAssignment) (ti : Nat) (refs : List Nat)
    (pt : List F) (label : List UInt8) (s : σ) :
    Except ZErr (((Nat → F) × List (ColClaim F)) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let sentRefs := refs.filter (fun c => isSent t [] ti c)
  let (vals, s) ← ch.recv s label sentRefs.length
  let sentVal : Nat → F := fun c => vals.getD (sentRefs.idxOf c) zero
  let value : Nat → F := fun c =>
    if isSent t [] ti c then sentVal c
    else mul (sliceMask t.logRows pt)
      (mle (fixedTable ι pub t (t.columns.getD c (.committed ""))) (pt.take t.logRows))
  .ok ((value, sentRefs.map (fun c => ⟨ti, c, pt, sentVal c⟩)), s)

/-- One table's masked zerocheck; `slot0` is its first Libra slot. -/
def zcZ (d : CanonicalDescriptor) (pub : TableAssignment) (ti slot0 : Nat) (s : σ) :
    Except ZErr (ZClaims F × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let m := mOf d ti
  let gs := gatesOf d ti
  let (g, s) ← ch.draw s
  let gp := powers g gs.length
  let (tau, s) ← drawN ch m s
  let rawDeg := (gs.map (fun g => exprDegree g.expr)).foldr max 0 + 2
  let (((pt, f), lc), s) ← maskedSc ι ch m rawDeg slot0 s
  let refs := refsOf t (gs.flatMap (fun g => exprNames g.expr))
  let ((value, cls), s) ← readZ ι ch d pub ti refs pt labelZcEvals s
  if f = mul (mul (eqPt tau pt) (sliceMask t.logRows pt)) (gateComb ι gs gp (envOf t value)) then
    .ok (⟨cls, lc, []⟩, s)
  else .error (.zerocheck ti)

/-- Receive the `5 G` limb values of `G` groups' `psi` at `pt`: the combined values and the
claims (groups `group0 + j`). -/
def readPsi (G group0 : Nat) (pt : List F) (label : List UInt8) (s : σ) :
    Except ZErr ((List F × List (PsiClaim F)) × σ) := do
  let (pe, s) ← ch.recv s label (5 * G)
  let comb := (List.range G).map (fun k => combine limb ((List.range 5).map (fun l => pe.getD (5 * k + l) zero)))
  let cls := (List.range G).flatMap (fun k =>
    (List.range 5).map (fun l => (⟨group0 + k, l, pt, pe.getD (5 * k + l) zero⟩ : PsiClaim F)))
  .ok ((comb, cls), s)

/-- `Π_i den_i` of a group's terms. -/
def groupDen (d : CanonicalDescriptor) (alpha : F) (bp : List F) (env : String → F)
    (g : List (Nat × Nat)) : F :=
  g.foldl (fun acc bk => mul acc (leaf ι (termAt d bk) alpha bp env).2) one

/-- `(N, D)` of a group (`group_fraction`): folding term `(w, n, d)` into `(N, D)` gives
`(N d + w n D, D d)`, so `N = Σ_i w_i n_i Π_{i' ≠ i} d_i'` with `w_i = lambda^bus_i`. -/
def groupFrac (d : CanonicalDescriptor) (lp : List F) (alpha : F) (bp : List F) (env : String → F)
    (g : List (Nat × Nat)) : F × F :=
  g.foldl (fun (nd : F × F) bk =>
    let (n, den) := leaf ι (termAt d bk) alpha bp env
    (add (mul nd.1 den) (mul (mul (lp.getD bk.1 zero) n) nd.2), mul nd.2 den)) (zero, one)

/-- One table's inverse check; `group0` is the global index of its first group. -/
def invZ (d : CanonicalDescriptor) (pub : TableAssignment) (K : Nat) (alpha : F) (bp : List F)
    (ti slot0 group0 : Nat) (s : σ) : Except ZErr (ZClaims F × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let m := mOf d ti
  let tms := termsOf d ti
  let gs := groupsAt d K ti
  let (io, s) ← ch.draw s
  let ip := powers io gs.length
  let (tau, s) ← drawN ch m s
  let (((pt, f), lc), s) ← maskedSc ι ch m (3 + maxGroup d K ti) slot0 s
  let refs := refsOf t (tms.flatMap (fun bk => termNames (termAt d bk)))
  let ((value, cls), s) ← readZ ι ch d pub ti refs pt labelInvCol s
  let ((psi, pcl), s) ← readPsi limb ch gs.length group0 pt labelInvPsi s
  let inv := sumF ((gs.zipIdx).map (fun (g, j) =>
    mul (ip.getD j zero)
      (sub (mul (groupDen ι d alpha bp (envOf t value) g) (psi.getD j zero)) one)))
  if f = mul (mul (eqPt tau pt) (sliceMask t.logRows pt)) inv then .ok (⟨cls, lc, pcl⟩, s)
  else .error (.inverse ti)

/-- The tables' Libra slot offsets: table `i` of `ts` starts after the rounds of those before. -/
def offsets (d : CanonicalDescriptor) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | ti :: ts, o => (ti, o) :: offsets d ts (o + mOf d ti)

/-- The tables' first global group indices. -/
def groupOffsets (d : CanonicalDescriptor) (K : Nat) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | ti :: ts, o => (ti, o) :: groupOffsets d K ts (o + (groupsAt d K ti).length)

/-- Run `f` over `xs`, collecting claims. -/
def mapZ {α : Type} (f : α → σ → Except ZErr (ZClaims F × σ)) :
    List α → σ → Except ZErr (ZClaims F × σ)
  | [], s => .ok (.empty, s)
  | x :: xs, s => do
    let (a, s) ← f x s
    let (b, s) ← mapZ f xs s
    .ok (a.app b, s)

/-- One table's part of the channel check at the bus point `ptb`: its column and `psi` values
at `(ptb[..r_t], zeta)`, and `Σ_j sliceMask(n_t, sub') · 2^-(n_max - r_t) · N_j · psi_j` over its groups. -/
def chanTable (d : CanonicalDescriptor) (pub : TableAssignment) (K : Nat) (lp : List F) (alpha : F)
    (bp : List F) (ptb : List F) (tt : Nat × Nat) (s : σ) : Except ZErr ((F × ZClaims F) × σ) := do
  let (ti, group0) := tt
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let rt := rOf d ti
  let tms := termsOf d ti
  let gs := groupsAt d K ti
  let sub' := ptb.take rt ++ (ptb.drop (nMax d)).take 2
  let refs := refsOf t (tms.flatMap (fun bk => termNames (termAt d bk)))
  let ((value, cls), s) ← readZ ι ch d pub ti refs sub' labelBusCol s
  let ((psi, pcl), s) ← readPsi limb ch gs.length group0 sub' labelBusPsi s
  let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rt))
  let maskVal := sliceMask t.logRows sub'
  let tot := sumF ((gs.zipIdx).map (fun (g, j) =>
    mul (mul (mul maskVal invRep) (groupFrac ι d lp alpha bp (envOf t value) g).1) (psi.getD j zero)))
  .ok ((tot, ⟨cls, [], pcl⟩), s)

def chanTables (d : CanonicalDescriptor) (pub : TableAssignment) (K : Nat) (lp : List F) (alpha : F)
    (bp ptb : List F) : List (Nat × Nat) → σ → Except ZErr ((F × ZClaims F) × σ)
  | [], s => .ok ((zero, .empty), s)
  | tt :: tts, s => do
    let ((a, ca), s) ← chanTable ι limb ch d pub K lp alpha bp ptb tt s
    let ((b, cb), s) ← chanTables d pub K lp alpha bp ptb tts s
    .ok ((add a b, ca.app cb), s)

/-- One eval table's part of the channel check at the bus point `ptb`: its column values at
`(ptb[..r_t], zeta)`, an empty `psi` list check (`ch.count 0`), and
`Σ_terms sliceMask(n_t, sub') · 2^-(n_max - r_t) · value(vals) · (W~(ptb[..n_t]) · sliceMask(n_t, sub'))`. -/
def chanEvalTable (d : CanonicalDescriptor) (pub : TableAssignment) (rho : F) (cw : List F)
    (ptb : List F) (ti : Nat) (s : σ) : Except ZErr ((F × ZClaims F) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let rt := rOf d ti
  let sub' := ptb.take rt ++ (ptb.drop (nMax d)).take 2
  let refs := refsOf t ((evalTermsOf d ti).flatMap (fun ct => exprNames ct.2.poly.value))
  let ((value, cls), s) ← readZ ι ch d pub ti refs sub' labelEvalCol s
  let s ← ch.count s 0
  let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rt))
  let maskVal := sliceMask t.logRows sub'
  let tot := sumF ((evalTermsOf d ti).map (fun ct =>
    mul (mul (mul maskVal invRep) (evalF ι (envOf t value) ct.2.poly.value))
      (mul (mle (evalWeight ι pub d rho cw ct) (ptb.take t.logRows)) maskVal)))
  .ok ((tot, ⟨cls, [], []⟩), s)

def chanEvalTables (d : CanonicalDescriptor) (pub : TableAssignment) (rho : F) (cw : List F)
    (ptb : List F) : List Nat → σ → Except ZErr ((F × ZClaims F) × σ)
  | [], s => .ok ((zero, .empty), s)
  | ti :: tis, s => do
    let ((a, ca), s) ← chanEvalTable ι ch d pub rho cw ptb ti s
    let ((b, cb), s) ← chanEvalTables d pub rho cw ptb tis s
    .ok ((add a b, ca.app cb), s)

/-- The channel check's degree: the slice mask, `psi` and a group's `N` (`|group|`). -/
def chanDeg (d : CanonicalDescriptor) (K : Nat) : Nat :=
  2 + ((gkrTables d).map (maxGroup d K)).foldr max 1

/-- The channel check (buses and eval checks combined); `slot0` is its first Libra slot. -/
def channelZ (d : CanonicalDescriptor) (pub : TableAssignment) (K : Nat) (alpha : F) (bp : List F)
    (slot0 : Nat) (s : σ) : Except ZErr (ZClaims F × σ) := do
  let (lp, s) ← if (gkrTables d).isEmpty then .ok ([], s) else do
    let (lam, s) ← ch.draw s
    .ok (powers lam (buses d).length, s)
  let ((rho, cw), s) ← if (evalTables d).isEmpty then .ok ((zero, []), s) else do
    let (rho, s) ← ch.draw s
    let (eps, s) ← ch.draw s
    .ok ((rho, (powers eps (d.evalChecks.length + 1)).drop 1), s)
  let s ← ch.count s ((gkrTables d).length + (evalTables d).length)
  let (((ptb, f), lc), s) ← maskedSc ι ch (nMax d + 2) (chanDeg d K) slot0 s
  let ((totB, clsB), s) ← chanTables ι limb ch d pub K lp alpha bp ptb (groupOffsets d K (gkrTables d) 0) s
  let ((totE, clsE), s) ← chanEvalTables ι ch d pub rho cw ptb (evalTables d) s
  if f = add totB totE then
    .ok (⟨clsB.cols ++ clsE.cols, lc, clsB.psi ++ clsE.psi⟩, s)
  else .error .channel

/-- The Libra slots used by the zerochecks, then by the inverse checks. -/
def zcRounds (d : CanonicalDescriptor) : Nat := ((zcTables d).map (mOf d)).sum
def invRounds (d : CanonicalDescriptor) : Nat := ((gkrTables d).map (mOf d)).sum

/-- The second phase, after the batch commitment: the external bytes, the challenge `c`, the
public columns at `c`, the second-phase commitment. Returns the public columns of every later
step. -/
def phase2Z (d : CanonicalDescriptor) (pub : TableAssignment) (pub2 : F → TableAssignment) (s : σ) :
    Except ZErr (TableAssignment × σ) :=
  match d.secondPhase with
  | none => .ok (pub, s)
  | some _ => do
    let s ← ch.blob s labelPhase2External
    let (c, s) ← ch.draw s
    let pubC := phaseMerge d pub (pub2 c)
    let s ← ch.pubs s labelPhase2Public (secondPublicRows d pubC)
    let s ← if (secondColumns d isCommittedCol).isEmpty then pure s else ch.blob s labelPhase2Commit
    .ok (pubC, s)

/-- **`verify_zk` up to its openings**, with `K` bus terms per committed inverse (covering both
bus balance and `evalChecks`). On success, the claims left for the commitment scheme. `pub2` is
the verifier's second-phase public columns as a function of the challenge (unused without a
second phase). -/
def verifyZk (d : CanonicalDescriptor) (pub : TableAssignment) (K : Nat) (pub2 : F → TableAssignment) (s : σ) :
    Except ZErr (ZClaims F) := do
  let s ← ch.blob s labelBatch
  let (pub, s) ← phase2Z ch d pub pub2 s
  let (alpha, s) ← ch.draw s
  let (beta, s) ← ch.draw s
  let bp := powers beta (maxArity d)
  let s ← if (gkrTables d).isEmpty then pure s else ch.blob s labelPsiCommit
  let (zc, s) ← mapZ (fun (ti, o) s => zcZ ι ch d pub ti o s) (offsets d (zcTables d) 0) s
  let (ic, s) ← mapZ (fun ((ti, o), (_, g0)) s => invZ ι limb ch d pub K alpha bp ti o g0 s)
    ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) s
  if (gkrTables d).isEmpty && (evalTables d).isEmpty then .ok (zc.app ic)
  else do
    let (cc, _) ← channelZ ι limb ch d pub K alpha bp (zcRounds d + invRounds d) s
    .ok ((zc.app ic).app cc)

end Verifier

end Dsig.Piop.ZkVerifier

import PanZk.Zkvm.SemVmLinks
import PanZk.Zkvm.SemVmRefineCanaries
import PanZk.Zkvm.PortChecks

/-! # `PanZk.Zkvm.SemVmLinkChecks` — a `sem_vm` trace is in the book's semantics, or a link check passes on few coins

`SemVmLinks` builds the links of a trace from a book's compiled regions and proves that, when
every link holds (`Link.Ok`), every enabled lane's record and the entry's are in `BookSem`. This
module instantiates the protocol's defects with those same links and applies the counting
theorems of `Dsig.Piop.PointerLink` and `PortChecks` to them.

## The checks (`CoinCheck`: a number of coins and a predicate of the coin tuple)

* `Link.pointerCheck`: a pointer link of `PointerLinkCo` (ports as rows, `pointer-link/v4`). The
  defect is `Dsig.Piop.PointerLink.rowsDefect` with host `k`'s `pv`, `m`, `P`, `en`, `port` read off
  the link's hosts (`Host.pv`, `Host.m`, `Host.en`, `Host.port`), `σ` the link's pointers and
  `entry` its entries, at the coins `(τ_b, γ, τ_1 … τ_K, μ)`. Used for `execLink T W`, `arenaLink T`
  and `hashLink T`.
* `regionCheck b T t`: the ONE group of `AdjacentLinkCo` on region `t`'s segment
  (`adjacent-link/v3`: the hosts of one segment take one shift check). Its hosts are the static
  links `adjacent_co` builds there (`regionLinks`: the adjacent link, with `AdjacentHost::chain`
  where `chainOf b` asks; the lookup call ports with no active target, `emptyTargetLink`, the
  Rust's `empty_target_ports`; the table reads; the static groups), each as a `PortChecks.GHost`
  (`Link.gHost`). The defect is `PortChecks.groupDefect` over rows of the group's port variables
  (`regionPv`, the largest of the hosts') and the region's lane variables, compressed with the
  link's `γ` (`adjC`, the widest record of the trace's hosts), at the coins `(τ_b, γ, τ, w)`, `w`
  the hosts' weights.
* `alignedCheck`: one column of one aligned sponge port: the host's and the companion's compressed
  columns agree at `(τ_b, ρ)` (`PortChecks.alignedVal`).

`Trace.checks` lists every check of a trace.

## What is proved

* `Link.pointer_rejects`, `region_rejects`, `aligned_rejects`: a link that does not hold makes
  its check (for a static link, its region's group check) pass on at most
  `coins · |S|^(coins - 1)` of the coin tuples (`rows_lookup_rejects`,
  `PortChecks.group_defect_rejects` through `Link.static_broken`, `aligned_link_rejects`). The 64-bit range premises of those theorems are discharged here: every
  word is a `BitVec 64`. Their width premises are `Link.WF`, proved for every link of a trace from
  `LinksWF b`, a decidable property of the book.
* `trace_sound`: the composed statement. `trace_sound_joint`: the same with one bound on the coin
  tuples on which every check passes. `trace_sound_real`: over the Keccak-p sponge.
  `trace_sound_binExt`: over `GF(2^320)`, the fraction is `coins / 2^320`.
* `Link.pointer_complete`, `region_complete`, `aligned_complete`: links that hold pass their
  checks at every coin (a region's group with its chain host's lanes one chain), so the bound is
  not met for want of passing.
* `allSemBooks_linksWF`: the fourteen pinned books meet `LinksWF`.
* The `example`s of section 9: the two-lane trace of `tinyBook` with concrete pointers meets every
  hypothesis and every link of it holds; with `caller`'s pointer at its own record the exec link
  does not hold.

The hiding mode builds the same coprocessors (`exec_zk_link`, `build_zk_link`, `adjacent_co`,
`aligned_co_mode`, run by `run_hidden`); the masking of their messages is not modelled here.
-/

namespace PanZk.Zkvm.SemVmLinks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.PortChecks
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Checks and their coins -/

/-- A check of the protocol: how many coins it draws and whether it passes at a coin tuple (its
defect is zero there). -/
structure CoinCheck (R : Type) where
  coins : Nat
  pass : List R → Bool

/-- **A check passes on few coins**: on at most `coins · |S|^(coins - 1)` of the `|S|^coins` tuples
of coins drawn from `S`. -/
def CoinCheck.Small {R : Type} (c : CoinCheck R) (S : List R) : Prop :=
  ((tuples S c.coins).filter c.pass).length * S.length ≤ c.coins * S.length ^ c.coins

/-- The lane variables of a host. -/
def Host.m (H : Host) : Nat := lg H.lanes.length

/-- The port variables of a host. -/
def Host.pv (H : Host) : Nat := lg H.ports.length

section Hosts

variable {R : Type} [LawfulIntegralDomain R]

/-- The protocol's `en`: bit 0 of port `p`'s `en` word in lane `u`, zero past the ports or lanes. -/
def Host.en (H : Host) (p u : Nat) : R :=
  match H.ports[p]?, H.lanes[u]? with
  | some q, some w => bitVal ((w q.en).getLsbD 0)
  | _, _ => zero

/-- The protocol's `port`: the tuple of port `p` in lane `u`, the zero tuple past the ports or lanes. -/
def Host.port (H : Host) (C p u : Nat) : List Nat :=
  match H.ports[p]?, H.lanes[u]? with
  | some q, some w => portWords q w
  | _, _ => List.replicate C 0

theorem Host.en_at (H : Host) {p u : Nat} (hp : p < H.ports.length) (hu : u < H.lanes.length) :
    (H.en p u : R) = bitVal ((H.lanes[u] H.ports[p].en).getLsbD 0) := by
  simp [Host.en, hp, hu]

theorem Host.port_at (H : Host) (C : Nat) {p u : Nat} (hp : p < H.ports.length) (hu : u < H.lanes.length) :
    H.port C p u = portWords H.ports[p] H.lanes[u] := by
  simp [Host.port, hp, hu]

theorem bitVal_true_ne : (bitVal true : R) ≠ zero :=
  fun h => LawfulIntegralDomain.zero_ne_one (R := R) h.symm

end Hosts

/-- Host `k` of a link, the empty host past the last. -/
def Link.hostAt (L : Link) (k : Nat) : Host := L.hosts.getD k ⟨[], []⟩

theorem Link.hostAt_lt (L : Link) {k : Nat} (hk : k < L.hosts.length) : L.hostAt k = L.hosts[k] := by
  simp [Link.hostAt, List.getD_eq_getElem?_getD, hk]

/-- The row variables of a pointer link's hosts. -/
def Link.rv (L : Link) : List Nat :=
  rowVars L.hosts.length (fun k => (L.hostAt k).pv) (fun k => (L.hostAt k).m)

/-- **A link's widths agree**: every port's tuple (in a host that has a lane) and every entry has
`C` words, and the entries' words are below `2^64`. -/
def Link.WF (L : Link) : Prop :=
  (∀ H ∈ L.hosts, H.lanes ≠ [] → ∀ p ∈ H.ports, portWidth p = L.C) ∧
  ∀ j, (L.entry j).length = L.C ∧ ∀ x ∈ L.entry j, x < 2 ^ 64

theorem portWidth_none {p : Port} (h : p.addr = none) : portWidth p = p.vals.length := by
  unfold portWidth; rw [h]; rfl

theorem ne_nil_of_lt {α : Type} {l : List α} {u : Nat} (h : u < l.length) : l ≠ [] := by
  intro h0; rw [h0] at h; exact Nat.not_lt_zero _ h

/-- A link that does not hold has an enabled port holding another tuple than its entry. -/
theorem Link.not_ok {L : Link} (h : ¬ L.Ok) :
    ∃ (k : Nat) (hk : k < L.hosts.length) (p : Nat) (hp : p < L.hosts[k].ports.length)
      (u : Nat) (hu : u < L.hosts[k].lanes.length),
      (L.hosts[k].lanes[u] L.hosts[k].ports[p].en).getLsbD 0 = true ∧
        L.entry (L.ptr k p u) ≠ portWords L.hosts[k].ports[p] L.hosts[k].lanes[u] := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro k hk p hp u hu hen
  apply Classical.byContradiction
  intro hne
  exact hn ⟨k, hk, p, hp, u, hu, hen, hne⟩

/-- A static read by position of region `id` (`SOp.peek`: not keyed). -/
def readsByPosition (id : Nat) : Effect → Bool
  | .look lp => !lp.keyed && lp.src == id
  | _ => false

/-- A static read by position, at a shift, of another region than `id`. -/
def shiftsAcross (id : Nat) : Effect → Bool
  | .look lp => !lp.keyed && lp.src != id && (match lp.pos with | .shift _ => true | .row _ => false)
  | _ => false

/-- **Whether a region's adjacent link runs the single-chain check** (`AdjacentHost::chain` as
`adjacent_co` sets it): some region of the book reads it by position (`read_by_position`), or it
has one adjacent port and reads another region by position at a shift
(`shifts_by_position_across_regions`). -/
def chainOf (b : SemBook) (src : SemSrc) : Bool :=
  b.srcs.any (fun s => (compile s).effects.any (readsByPosition src.regionId)) ||
    ((compile src).adjPorts.length == 1 && (compile src).effects.any (shiftsAcross src.regionId))

section Checks

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-! ## 2. The pointer link -/

/-- **The check of a pointer link** (`PointerLinkCo`): the lookup defect over rows of the link's
hosts, pointers and entries vanishes at the coins `(τ_b, γ, τ_1 … τ_K, μ)`. -/
def Link.pointerCheck (L : Link) : CoinCheck R where
  coins := (6 + L.C) + (L.rv.sum + L.hosts.length)
  pass z := decide (rowsDefect L.hosts.length (fun k => (L.hostAt k).pv) (fun k => (L.hostAt k).m)
    (fun k => (L.hostAt k).ports.length) (fun k => (L.hostAt k).en) L.ptr (fun k => (L.hostAt k).port L.C)
    L.entry ((z.take (6 + L.C)).take 6) ((z.take (6 + L.C)).drop 6)
    ((z.drop (6 + L.C)).take L.rv.sum) ((z.drop (6 + L.C)).drop L.rv.sum) = zero)

/-- **A pointer link that does not hold passes on few coins** (`rows_lookup_rejects` on the link's
own hosts, pointers and entries). -/
theorem Link.pointer_rejects (S : List R) (hS : S.Nodup) (L : Link) (hwf : L.WF) (hbad : ¬ L.Ok) :
    (L.pointerCheck (R := R)).Small S := by
  obtain ⟨k, hk, p, hp, u, hu, hen, hne⟩ := Link.not_ok hbad
  have hH := L.hostAt_lt hk
  have hmem : L.hosts[k] ∈ L.hosts := List.getElem_mem hk
  have h := rows_lookup_rejects S hS L.hosts.length (fun k => (L.hostAt k).pv) (fun k => (L.hostAt k).m)
    (fun k => (L.hostAt k).ports.length) L.C (fun k => (L.hostAt k).en) L.ptr (fun k => (L.hostAt k).port L.C)
    L.entry k p u hk (by simp only [hH]; exact hp) (by simp only [hH]; exact le_two_pow_lg _)
    (by simp only [hH]; exact Nat.lt_of_lt_of_le hu (le_two_pow_lg _))
    (by simp only [hH]; rw [Host.en_at _ hp hu, hen]; exact bitVal_true_ne)
    (by simp only [hH]; rw [Host.port_at _ _ hp hu, portWords_length]
        exact hwf.1 _ hmem (ne_nil_of_lt hu) _ (List.getElem_mem hp))
    (hwf.2 _).1
    (by simp only [hH]; rw [Host.port_at _ _ hp hu]; exact portWords_lt _ _)
    (hwf.2 _).2
    (by simp only [hH]; rw [Host.port_at _ _ hp hu]; exact hne)
  have hk' : k < L.rv.length := by simp [Link.rv, rowVars, hk]
  obtain ⟨c, hc⟩ := offset_split L.rv k hk'
  have hg : L.rv.getD k 0 = (L.hostAt k).pv + (L.hostAt k).m := rowVars_getD _ _ _ k hk
  refine Nat.le_trans h (Nat.mul_le_mul_right _ ?_)
  show 6 + L.C + ((L.hostAt k).pv + (L.hostAt k).m + L.hosts.length) ≤ 6 + L.C + (L.rv.sum + L.hosts.length)
  omega

/-! ## 3. A static link as a host of its segment's group (`AdjacentLinkCo`) -/

/-- **A static link (one host, ports as rows) as a host of a group**: its `en`, the tuples its
ports hold, its pointer and its entries; `act` the active-lane table when the host has
`AdjacentHost::chain`. -/
def Link.gHost (L : Link) (act : Option (Nat → R)) : GHost R where
  P := (L.hostAt 0).ports.length
  en := (L.hostAt 0).en
  port := (L.hostAt 0).port L.C
  σ := fun u => L.ptr 0 0 u
  entry := L.entry
  act := act

/-- **The check of a group of `AdjacentLinkCo`** (`adjacent-link/v3`: the hosts of one segment, one
shift check): the group defect of `PortChecks` vanishes at the coins `(τ_b, γ, τ, w)`, `w` the
hosts' weights `μ_k` (and `μ_c,k` for a chain host). -/
def groupCheck (pv m C : Nat) (hs : List (GHost R)) : CoinCheck R where
  coins := ((6 + C) + (pv + m)) + groupWeights hs
  pass z := decide (groupDefect pv m C hs z = zero)

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem groupWeights_pos {hs : List (GHost R)} {h : GHost R} (hh : h ∈ hs) : 1 ≤ groupWeights hs := by
  unfold groupWeights
  induction hs with
  | nil => exact absurd hh List.not_mem_nil
  | cons a as _ =>
    rw [List.map_cons, List.sum_cons]
    have : 1 ≤ a.weights := by
      unfold GHost.weights
      cases a.act with
      | none => exact Nat.le_refl 1
      | some _ => exact Nat.le_succ 1
    omega

/-- **A group with a broken host passes on few coins** (`PortChecks.group_defect_rejects`). -/
theorem groupCheck_small (S : List R) (hS : S.Nodup) (pv m C : Nat) (hs : List (GHost R))
    (hP : ∀ h ∈ hs, h.P ≤ 2 ^ pv) (hbad : ∃ h ∈ hs, h.Broken m C) : (groupCheck pv m C hs).Small S := by
  have hw : 1 ≤ groupWeights hs := by
    obtain ⟨h, hh, _⟩ := hbad
    exact groupWeights_pos hh
  show ((tuples S (((6 + C) + (pv + m)) + groupWeights hs)).filter
      (fun z => decide (groupDefect pv m C hs z = zero))).length * S.length
    ≤ (((6 + C) + (pv + m)) + groupWeights hs) * S.length ^ (((6 + C) + (pv + m)) + groupWeights hs)
  exact Nat.le_trans (group_defect_rejects S hS pv m C hs hP hbad) (Nat.mul_le_mul_right _ (by omega))

/-- A static link that does not hold has an enabled port of a lane holding another tuple than
the entry its lane names. -/
theorem Link.static_not_ok {H : Host} {C : Nat} {σ : Nat → Nat} {entry : Nat → List Nat}
    (hbad : ¬ (Link.static H C σ entry).Ok) :
    ∃ (p : Nat) (hp : p < H.ports.length) (u : Nat) (hu : u < H.lanes.length),
      (H.lanes[u] H.ports[p].en).getLsbD 0 = true ∧ entry (σ u) ≠ portWords H.ports[p] H.lanes[u] := by
  obtain ⟨k, hk, p, hp, u, hu, hen, hne⟩ := Link.not_ok hbad
  have hk0 : k = 0 := by simp [Link.static] at hk; exact hk
  subst hk0
  exact ⟨p, hp, u, hu, hen, hne⟩

omit [DecidableEq R] in
/-- **A static link that does not hold is a broken host** of any group over its lanes whose `γ`
has at least its record's width. -/
theorem Link.static_broken (H : Host) (C : Nat) (σ : Nat → Nat) (entry : Nat → List Nat)
    (hwf : (Link.static H C σ entry).WF) (hbad : ¬ (Link.static H C σ entry).Ok)
    (act : Option (Nat → R)) (Cg : Nat) (hC : C ≤ Cg) :
    ((Link.static H C σ entry).gHost act).Broken H.m Cg := by
  obtain ⟨p, hp, u, hu, hen, hne⟩ := Link.static_not_ok hbad
  have hw : portWidth H.ports[p] = C :=
    hwf.1 H List.mem_cons_self (ne_nil_of_lt hu) _ (List.getElem_mem hp)
  have hpl : (H.port C p u).length = C := by rw [Host.port_at _ _ hp hu, portWords_length, hw]
  have hel : (entry (σ u)).length = C := (hwf.2 (σ u)).1
  refine Or.inl ⟨p, u, hp, Nat.lt_of_lt_of_le hu (le_two_pow_lg _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (H.en p u : R) ≠ zero
    rw [Host.en_at _ hp hu, hen]; exact bitVal_true_ne
  · show (H.port C p u).length ≤ Cg
    rw [hpl]; exact hC
  · show (entry (σ u)).length = (H.port C p u).length
    rw [hel, hpl]
  · show ∀ x ∈ H.port C p u, x < 2 ^ 64
    rw [Host.port_at _ _ hp hu]; exact portWords_lt _ _
  · exact (hwf.2 (σ u)).2
  · show entry (σ u) ≠ H.port C p u
    rw [Host.port_at _ _ hp hu]; exact hne

/-! ## 4. The single-chain check's table -/

/-- `a(v)`: bit 0 of lane `v`'s `en` word, the first word of its record. -/
def laneAct (t : SemSrc × List (Nat → BitVec 64)) (v : Nat) : R :=
  match t.2[v]? with
  | some w => bitVal ((w wEn).getLsbD 0)
  | none => zero

/-! ## 5. The aligned link -/

/-- Column `c` of an aligned port over the lanes of its host. -/
def hostCol (t : SemSrc × List (Nat → BitVec 64)) (p : Port) (c u : Nat) : Nat :=
  match t.2[u]? with
  | some w => (w (p.vals.getD c 0)).toNat
  | none => 0

/-- Column `c` of its companion. -/
def compCol (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) (p : Port) (c u : Nat) : Nat :=
  if u < t.2.length then (T.comp t.1 p u c).toNat else 0

/-- **The check of one column of an aligned sponge port** (`AlignedLinkCo`): the host's and the
companion's compressed columns have one value at the coins `(τ_b, ρ)`. -/
def alignedCheck (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) (p : Port) (c : Nat) : CoinCheck R where
  coins := 6 + lg t.2.length
  pass z := decide (alignedVal (z.take 6) (z.drop 6) (hostCol t p c) = alignedVal (z.take 6) (z.drop 6) (compCol T t p c))

/-- **An aligned port that does not hold its companion passes on few coins** in one of its
columns (`aligned_link_rejects`). -/
theorem aligned_rejects (S : List R) (hS : S.Nodup) (T : Trace) (t : SemSrc × List (Nat → BitVec 64))
    (p : Port) (hbad : ¬ AlignedOk T t p) :
    ∃ c, c < p.vals.length ∧ (alignedCheck (R := R) T t p c).Small S := by
  have : ∃ c, c < p.vals.length ∧ ∃ (i : Nat) (hi : i < t.2.length),
      t.2[i] (p.vals.getD c 0) ≠ T.comp t.1 p i c := by
    apply Classical.byContradiction
    intro hn
    apply hbad
    intro c hc i hi
    apply Classical.byContradiction
    intro hne
    exact hn ⟨c, hc, i, hi, hne⟩
  obtain ⟨c, hc, i, hi, hne⟩ := this
  refine ⟨c, hc, ?_⟩
  have hh : hostCol t p c i = (t.2[i] (p.vals.getD c 0)).toNat := by simp [hostCol, hi]
  have hcm : compCol T t p c i = (T.comp t.1 p i c).toNat := by simp [compCol, hi]
  exact aligned_link_rejects S hS (lg t.2.length) (hostCol t p c) (compCol T t p c) i
    (Nat.lt_of_lt_of_le hi (le_two_pow_lg _)) (by rw [hh]; exact (t.2[i] _).isLt)
    (by rw [hcm]; exact (T.comp t.1 p i c).isLt)
    (by rw [hh, hcm]; exact fun h => hne (BitVec.eq_of_toNat_eq h))

/-- Excluding the explicit small-pass alternative for each checked column
identifies every host word with the corresponding companion word. -/
theorem aligned_of_columns (S : List R) (hS : S.Nodup) (T : Trace)
    (t : SemSrc × List (Nat → BitVec 64)) (p : Port)
    (hc : ∀ c, c < p.vals.length → ¬ (alignedCheck (R := R) T t p c).Small S) :
    AlignedOk T t p := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨c, lt, small⟩ := aligned_rejects S hS T t p bad
  exact hc c lt small

/-! ## 5b. Completeness: a link that holds passes its check at every coin

So a check is not small for want of passing: on a trace whose links hold, the lookup and aligned
checks pass at every coin tuple, and so does a region's group check (`region_complete`, section 7;
its chain host's single-chain term asks more than `AdjFact`, that the active lanes are one chain,
which is `region_complete`'s `hchain`). A lane past a table's last is disabled in `Host.en`, which
is why the padding of this model is harmless. -/

omit [DecidableEq R] in
theorem Host.en_ne_zero (H : Host) {p u : Nat} (h : (H.en p u : R) ≠ zero) :
    ∃ (hp : p < H.ports.length) (hu : u < H.lanes.length), (H.lanes[u] H.ports[p].en).getLsbD 0 = true := by
  by_cases hp : p < H.ports.length
  · by_cases hu : u < H.lanes.length
    · refine ⟨hp, hu, ?_⟩
      rw [Host.en_at _ hp hu] at h
      cases hb : (H.lanes[u] H.ports[p].en).getLsbD 0 with
      | true => rfl
      | false => rw [hb] at h; exact absurd rfl h
    · exact absurd (by simp [Host.en, hu]) h
  · exact absurd (by simp [Host.en, hp]) h

/-- **A pointer link that holds passes its check at every coin** (`rows_lookup_complete`). -/
theorem Link.pointer_complete (L : Link) (hok : L.Ok) (z : List R) : (L.pointerCheck (R := R)).pass z = true := by
  apply decide_eq_true
  apply rows_lookup_complete
  intro k p u hk _ hen
  have hH := L.hostAt_lt hk
  simp only [hH] at hen ⊢
  obtain ⟨hp, hu, hb⟩ := Host.en_ne_zero _ hen
  rw [Host.port_at _ _ hp hu]
  exact hok k hk p hp u hu hb

omit [DecidableEq R] in
/-- **A static link that holds**: every enabled port of its host holds the entry its lane names. -/
theorem Link.static_holds (H : Host) (C : Nat) (σ : Nat → Nat) (entry : Nat → List Nat)
    (hok : (Link.static H C σ entry).Ok) (p u : Nat) (hen : (H.en p u : R) ≠ zero) :
    H.port C p u = entry (σ u) := by
  obtain ⟨hp, hu, hb⟩ := Host.en_ne_zero _ hen
  rw [Host.port_at _ _ hp hu, Link.static_ok hok (List.getElem_mem hp) _ hu hb]

/-- **An aligned port that holds its companion passes every column's check at every coin.** -/
theorem aligned_complete (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) (p : Port) (hok : AlignedOk T t p)
    (c : Nat) (hc : c < p.vals.length) (z : List R) : (alignedCheck (R := R) T t p c).pass z = true := by
  apply decide_eq_true
  have : hostCol t p c = compCol T t p c := by
    funext u
    unfold hostCol compCol
    by_cases hu : u < t.2.length
    · have h := hok c hc u hu
      rw [List.getD_eq_getElem?_getD] at h
      simp [hu, h]
    · simp [hu]
  rw [this]

end Checks

/-! ## 6. The widths of a book's links -/

/-- The table read of an effect. -/
def treadOf : Effect → Option TablePort
  | .tread tp => some tp
  | _ => none

/-- **A region's ports have their links' widths**: an adjacent call holds a record of its own
region; a lookup hash port holds a sponge record; a table's rows have the width of its reads; a
static read or row-0 call names a region of the book and holds a record of it. -/
def RegionWF (b : SemBook) (r : CompiledSemRegion) : Prop :=
  (∀ p ∈ r.adjPorts, p.vals.length = r.record.length) ∧
  (∀ p ∈ r.lookupHashPorts, p.vals.length = 12) ∧
  (∀ e ∈ r.effects, ∀ tp ∈ treadOf e, ∀ row ∈ tp.tbl, row.length = tp.vals.length) ∧
  (∀ e ∈ r.effects, ∀ kp ∈ staticPortOf e, (∃ s ∈ b.srcs, s.regionId = kp.1.1) ∧
    ∀ s ∈ b.srcs, s.regionId = kp.1.1 → (compile s).record.length = kp.2.vals.length)

instance (b : SemBook) (r : CompiledSemRegion) : Decidable (RegionWF b r) := by
  unfold RegionWF; infer_instance

/-- **The widths of a book's links agree** (`RegionWF` of every region): what `check_ports`,
`PointerLinkCo::new` and `AdjacentLinkCo::new` check when `sem_vm.rs` loads a book and builds its
links. Decidable: `by decide` for a pinned book. -/
def LinksWF (b : SemBook) : Prop := ∀ src ∈ b.srcs, RegionWF b (compile src)

instance (b : SemBook) : Decidable (LinksWF b) := by unfold LinksWF; infer_instance

theorem recWords_length (src : SemSrc) (w : Nat → BitVec 64) :
    (recWords src w).length = (compile src).record.length := by simp [recWords]

theorem recWords_lt (src : SemSrc) (w : Nat → BitVec 64) : ∀ x ∈ recWords src w, x < 2 ^ 64 := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  exact v.isLt

theorem replicate_wf (C : Nat) : (List.replicate C 0).length = C ∧ ∀ x ∈ List.replicate C 0, x < 2 ^ 64 :=
  ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact Nat.two_pow_pos 64⟩

/-- A table's records have `C` words when its lanes' records do. -/
theorem tabRec_wf (C : Nat) (t : SemSrc × List (Nat → BitVec 64)) (j : Nat)
    (hC : t.2 ≠ [] → (compile t.1).record.length = C) :
    (tabRec C t j).length = C ∧ ∀ x ∈ tabRec C t j, x < 2 ^ 64 := by
  unfold tabRec
  split
  · rename_i w hw
    have hne : t.2 ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? hw)
    exact ⟨by rw [recWords_length, hC hne], recWords_lt _ _⟩
  · exact replicate_wf C

theorem execLink_wf (T : Trace) (W : Nat) : (execLink T W).WF := by
  refine ⟨fun H hH _ p hp => ?_, fun j => ?_⟩
  · obtain ⟨lp, hlp, hsome⟩ := List.mem_filterMap.mp hH
    have hHe := hostOf_some hsome
    subst hHe
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    have hw : p.vals.length = W := of_decide_eq_true hp2
    have hadd : p.addr = none := by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hlp
      exact (exec_shape ((execPorts_kinds _ p).mpr (Or.inl hp1))).1
    show portWidth p = W
    rw [portWidth_none hadd, hw]
  · show (execEntry T.tabs W j).length = W ∧ ∀ x ∈ execEntry T.tabs W j, x < 2 ^ 64
    unfold execEntry entryAt
    split
    · unfold execRec
      split
      · rename_i t ht
        have := (List.mem_filter.mp (List.mem_of_getElem? ht)).2
        exact tabRec_wf W t _ (fun _ => of_decide_eq_true this)
      · exact replicate_wf W
    · exact replicate_wf W

theorem arenaLink_wf (T : Trace) : (arenaLink T).WF := by
  refine ⟨fun H hH _ p hp => ?_, fun j => ⟨rfl, fun x hx => ?_⟩⟩
  · obtain ⟨lp, hlp, hsome⟩ := List.mem_filterMap.mp hH
    have hHe := hostOf_some hsome
    subst hHe
    show portWidth p = 3
    rcases List.mem_cons.mp hlp with rfl | hlp
    · exact entry_width T hp
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hlp
      rcases mem_arenaPorts.mp hp with ⟨en, a, f, s, _, rfl⟩ | ⟨en, ptr, cells, c, _, _, rfl⟩ <;> rfl
  · simp only [arenaLink, arenaEntry, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact BitVec.isLt _

/-- A table with a lane is a table of a region of the book. -/
theorem src_of_lanes {b : SemBook} {tabs : List (SemSrc × List (Nat → BitVec 64))}
    (hSrc : ∀ l ∈ tableLanes tabs, l.1 ∈ b.srcs) {t : SemSrc × List (Nat → BitVec 64)} (ht : t ∈ tabs)
    (hne : t.2 ≠ []) : t.1 ∈ b.srcs := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact hSrc (t.1, t.2[i]) (mem_tableLanes.mpr ⟨t, ht, i, hi, rfl⟩)

theorem hashLink_wf (b : SemBook) (hwf : LinksWF b) (T : Trace) (hSrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs) :
    (hashLink T).WF := by
  refine ⟨fun H hH hne p hp => ?_, fun j => ⟨by simp [hashLink, hashEntry, spongeRec], fun x hx => ?_⟩⟩
  · obtain ⟨lp, hlp, hsome⟩ := List.mem_filterMap.mp hH
    have hHe := hostOf_some hsome
    subst hHe
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hlp
    show portWidth p = 12
    have hw := (hwf t.1 (src_of_lanes hSrc ht hne)).2.1 _ hp
    obtain ⟨en, ins, outs, _, rfl⟩ := mem_lookupHashPorts hp
    unfold portWidth
    simpa using hw
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact v.isLt

theorem adjLink_wf (b : SemBook) (hwf : LinksWF b) (t : SemSrc × List (Nat → BitVec 64))
    (hsrc : t.2 ≠ [] → t.1 ∈ b.srcs) : (adjLink t).WF := by
  refine ⟨fun H hH hne p hp => ?_, fun j => tabRec_wf _ t j (fun _ => rfl)⟩
  have hHe : H = ⟨t.2, (compile t.1).adjPorts⟩ := by simpa [adjLink, Link.static] using hH
  subst hHe
  show portWidth p = (compile t.1).record.length
  have hw := (hwf t.1 (hsrc hne)).1 _ hp
  have hadd := (exec_shape ((execPorts_kinds _ p).mpr (Or.inr (Or.inl hp)))).1
  rw [portWidth_none hadd, hw]

theorem mem_staticGroup {r : CompiledSemRegion} {key : Nat × StaticAt} {q : Port} (h : q ∈ staticGroup r key) :
    ∃ e ∈ r.effects, staticPortOf e = some (key, q) := by
  obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp h
  refine ⟨e, he, ?_⟩
  cases hsp : staticPortOf e with
  | none => rw [hsp] at hq; simp at hq
  | some kp =>
    rw [hsp] at hq
    simp only [Option.bind_some] at hq
    split at hq
    · rename_i hk
      simp only [Option.some.injEq] at hq
      rw [← hk, ← hq]
    · simp at hq

theorem staticPortOf_addr {e : Effect} {kp : (Nat × StaticAt) × Port} (h : staticPortOf e = some kp) :
    kp.2.addr = none := by
  cases e with
  | look lp => simp [staticPortOf] at h; rw [← h]
  | call cp =>
    simp only [staticPortOf] at h
    split at h
    · simp at h
    · cases hr : cp.row0 with
      | none => rw [hr] at h; simp at h
      | some target => rw [hr] at h; simp at h; rw [← h]
  | _ => simp [staticPortOf] at h

theorem bookWidth_eq {b : SemBook} {id n : Nat} (hex : ∃ s ∈ b.srcs, s.regionId = id)
    (hall : ∀ s ∈ b.srcs, s.regionId = id → (compile s).record.length = n) : bookWidth b id = n := by
  unfold bookWidth
  split
  · rename_i s hs
    have hb := List.find?_some hs
    exact hall s (List.mem_of_find?_eq_some hs) (eq_of_beq hb)
  · rename_i hnone
    obtain ⟨s, hs, hid⟩ := hex
    have := List.find?_eq_none.mp hnone s hs
    simp [hid] at this

/-- The widths of a static link agree once its group has a port and its region a lane. -/
theorem staticLink_wf (b : SemBook) (hwf : LinksWF b) (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (hSrc : ∀ l ∈ tableLanes tabs, l.1 ∈ b.srcs) (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ tabs)
    (key : Nat × StaticAt) {q : Port} (hq : q ∈ staticGroup (compile t.1) key) (hne : t.2 ≠ []) :
    (staticLink b tabs t key).WF := by
  have hreg := hwf t.1 (src_of_lanes hSrc ht hne)
  have hport : ∀ p ∈ staticGroup (compile t.1) key, p.addr = none ∧
      (∃ s ∈ b.srcs, s.regionId = key.1) ∧
      ∀ s ∈ b.srcs, s.regionId = key.1 → (compile s).record.length = p.vals.length := by
    intro p hp
    obtain ⟨e, he, hsp⟩ := mem_staticGroup hp
    exact ⟨staticPortOf_addr hsp, hreg.2.2.2 e he (key, p) hsp⟩
  obtain ⟨_, hex, hall⟩ := hport q hq
  have hC : bookWidth b key.1 = q.vals.length := bookWidth_eq hex hall
  refine ⟨fun H hH _ p hp => ?_, fun j => ?_⟩
  · have hHe : H = ⟨t.2, staticGroup (compile t.1) key⟩ := by simpa [staticLink, Link.static] using hH
    subst hHe
    obtain ⟨hadd, hex', hall'⟩ := hport p hp
    show portWidth p = bookWidth b key.1
    rw [portWidth_none hadd, bookWidth_eq hex' hall']
  · show (staticEntry tabs (bookWidth b key.1) key.1 j).length = bookWidth b key.1 ∧
      ∀ x ∈ staticEntry tabs (bookWidth b key.1) key.1 j, x < 2 ^ 64
    unfold staticEntry
    split
    · rename_i t' hfind
      unfold srcTab at hfind
      have hb := List.find?_some hfind
      exact tabRec_wf _ t' j (fun hne' => by
        rw [hC]
        exact hall _ (src_of_lanes hSrc (List.mem_of_find?_eq_some hfind) hne') (eq_of_beq hb))
    · exact replicate_wf _

/-- The widths of a table link agree once its region has a lane. -/
theorem tableLink_wf (b : SemBook) (hwf : LinksWF b) (t : SemSrc × List (Nat → BitVec 64)) (hsrc : t.1 ∈ b.srcs)
    (tp : TablePort) (htp : Effect.tread tp ∈ (compile t.1).effects) : (tableLink t tp).WF := by
  refine ⟨fun H hH _ p hp => ?_, fun j => ?_⟩
  · have hHe : H = ⟨t.2, [⟨tp.en, none, tp.portVals⟩]⟩ := by simpa [tableLink, Link.static] using hH
    subst hHe
    have hpe : p = ⟨tp.en, none, tp.portVals⟩ := by simpa using hp
    subst hpe
    show portWidth ⟨tp.en, none, tp.portVals⟩ = 2 + tp.vals.length
    simp [portWidth, TablePort.portVals]
    omega
  · show (tableEntry tp j).length = 2 + tp.vals.length ∧ ∀ x ∈ tableEntry tp j, x < 2 ^ 64
    unfold tableEntry
    split
    · rename_i hj
      have hrow : (tp.tbl.getD j []).length = tp.vals.length := by
        have hmem : tp.tbl.getD j [] ∈ tp.tbl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          exact List.getElem_mem hj
        exact (hwf t.1 hsrc).2.2.1 _ htp tp rfl _ hmem
      rw [List.getD_eq_getElem?_getD] at hrow
      refine ⟨by simp [tableRec, hrow]; omega, fun x hx => ?_⟩
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact v.isLt
    · exact replicate_wf _

/-! ## 7. The checks of a trace -/

/-- The record widths of the lookup call ports of a trace: those of every lookup call of an active
region (`exec_widths`). -/
def execWidths (T : Trace) : List Nat :=
  (T.tabs.flatMap fun t => (compile t.1).lookupExecPorts.map fun p => p.vals.length).eraseDups

/-- No lookup call port has another width, so the exec link of another width has no host. -/
theorem execLink_ok_of_not_width (T : Trace) (W : Nat) (hW : W ∉ execWidths T) : (execLink T W).Ok := by
  apply Link.ok_of_no_hosts
  show execHosts T W = []
  have hW' : W ∉ (T.tabs.flatMap fun t => (compile t.1).lookupExecPorts.map fun p => p.vals.length) :=
    fun h => hW (List.mem_eraseDups.mpr h)
  apply List.filterMap_eq_nil_iff.mpr
  intro lp hlp
  have hnil : (lp.2.filter fun p => p.vals.length = W) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp hw
    have hw' : p.vals.length = W := of_decide_eq_true hw
    apply hW'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hlp
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨p, hp, hw'⟩⟩
  rw [hnil]
  rfl

/-- The groups of a region's static ports (`adjacent_co`'s `groups`). -/
def staticKeys (r : CompiledSemRegion) : List (Nat × StaticAt) :=
  (r.effects.filterMap fun e => (staticPortOf e).map fun kp => kp.1).eraseDups

/-- A group that is none of the region's has no port. -/
theorem staticGroup_nil (r : CompiledSemRegion) (key : Nat × StaticAt) (hkey : key ∉ staticKeys r) :
    staticGroup r key = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  cases hsp : staticPortOf e with
  | none => rfl
  | some kp =>
    simp only [Option.bind_some]
    split
    · rename_i hk
      exact absurd (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨e, he, by rw [hsp, ← hk]; rfl⟩)) hkey
    · rfl

/-- A link that does not hold has a host, a port of it and a lane of it, enabled, holding another
tuple than an entry of the link. -/
theorem Link.not_ok_mem {L : Link} (h : ¬ L.Ok) :
    ∃ H ∈ L.hosts, ∃ q ∈ H.ports, ∃ w ∈ H.lanes, (w q.en).getLsbD 0 = true ∧ ∃ j, L.entry j ≠ portWords q w := by
  obtain ⟨k, hk, p, hp, u, hu, hen, hne⟩ := Link.not_ok h
  exact ⟨_, List.getElem_mem hk, _, List.getElem_mem hp, _, List.getElem_mem hu, hen, _, hne⟩

/-- **The lookup call ports of `W` words of a region when no active region has records of `W`
words** (`empty_target_ports`): a static link to row 0 of the empty public table, whose record is
the zero tuple, so that no such port is enabled. -/
def emptyTargetLink (t : SemSrc × List (Nat → BitVec 64)) (W : Nat) : Link :=
  Link.static ⟨t.2, (compile t.1).lookupExecPorts.filter fun p => p.vals.length = W⟩ W (fun _ => 0)
    (fun _ => List.replicate W 0)

/-- With no part, every entry of the exec link is the zero record. -/
theorem execEntry_no_parts (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat)
    (h : (execParts tabs W).isEmpty = true) (j : Nat) : execEntry tabs W j = List.replicate W 0 := by
  have hp : execParts tabs W = [] := List.isEmpty_iff.mp h
  unfold execEntry execWs
  rw [hp]
  rfl

/-- The record widths of region `t`'s lookup call ports that no active region's records have,
ascending (`empty_target_ports`). -/
def emptyWidths (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) : List Nat :=
  ((((compile t.1).lookupExecPorts.map fun p => p.vals.length).eraseDups).filter
    fun W => (execParts T.tabs W).isEmpty).mergeSort

/-- **The hosts `adjacent_co` builds on region `t`'s segment**, in its order, each a static link
with whether it has `AdjacentHost::chain`: the adjacent link (when the region has adjacent ports;
`chainOf`), the lookup call ports with no active target by width (`empty_target_ports`), the table
reads, and the static groups. They are one group of `AdjacentLinkCo` (one segment, one geometry). -/
def regionLinks (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) : List (Link × Bool) :=
  (if (compile t.1).adjPorts.isEmpty then [] else [(adjLink t, chainOf b t.1)]) ++
  ((emptyWidths T t).map (fun W => (emptyTargetLink t W, false)) ++
  (((compile t.1).effects.filterMap treadOf).map (fun tp => (tableLink t tp, false)) ++
   (staticKeys (compile t.1)).map (fun key => (staticLink b T.tabs t key, false))))

/-- Every host of a region's group is a static link on the region's lanes. -/
theorem regionLinks_static (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) :
    ∀ l ∈ regionLinks b T t, ∃ ports C σ entry, l.1 = Link.static ⟨t.2, ports⟩ C σ entry := by
  intro l hl
  unfold regionLinks at hl
  rcases List.mem_append.mp hl with h | h
  · split at h
    · exact absurd h List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_, _, _, _, rfl⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨W, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, _, _, rfl⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨tp, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, _, _, rfl⟩

/-- Only the adjacent link has the chain check, and only where the book asks. -/
theorem regionLinks_chain (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) :
    ∀ l ∈ regionLinks b T t, l.2 = true → l.1 = adjLink t ∧ chainOf b t.1 = true := by
  intro l hl hc
  unfold regionLinks at hl
  rcases List.mem_append.mp hl with h | h
  · split at h
    · exact absurd h List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl, hc⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨W, _, rfl⟩ := List.mem_map.mp h
    exact absurd hc Bool.false_ne_true
  rcases List.mem_append.mp h with h | h
  · obtain ⟨tp, _, rfl⟩ := List.mem_map.mp h
    exact absurd hc Bool.false_ne_true
  · obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    exact absurd hc Bool.false_ne_true

/-- The largest of a list. -/
def maxOf : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxOf xs)

theorem le_maxOf : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ maxOf l
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxOf ys x h) (Nat.le_max_right _ _)

/-- The coins `γ` of a trace's `AdjacentLinkCo`: as many as its widest record (`bind`). -/
def adjC (b : SemBook) (T : Trace) : Nat :=
  maxOf (T.tabs.flatMap fun t => (regionLinks b T t).map fun l => l.1.C)

/-- The port variables of a region's group: the largest of its hosts'. -/
def regionPv (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) : Nat :=
  maxOf ((regionLinks b T t).map fun l => (l.1.hostAt 0).pv)

section Composed

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The hosts of a region's group, the adjacent host with the active-lane table where it has the
chain check. -/
def regionHosts (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) : List (GHost R) :=
  (regionLinks b T t).map fun l => l.1.gHost (if l.2 then some (laneAct t) else none)

/-- **The check of a region's group of `AdjacentLinkCo`**: ONE shift check for every static link
on the region's segment, over rows of the group's port variables and the region's lane variables,
compressed with the trace's `γ`. -/
def regionCheck (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) : CoinCheck R :=
  groupCheck (regionPv b T t) (lg t.2.length) (adjC b T) (regionHosts b T t)

omit [DecidableEq R] in
theorem regionHosts_fit (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) :
    ∀ h ∈ regionHosts (R := R) b T t, h.P ≤ 2 ^ regionPv b T t := by
  intro h hh
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hh
  show (l.1.hostAt 0).ports.length ≤ _
  exact Nat.le_trans (le_two_pow_lg _)
    (Nat.pow_le_pow_right (by decide) (le_maxOf _ _ (List.mem_map.mpr ⟨l, hl, rfl⟩)))

/-- **A region with a static link that does not hold: its group check passes on few coins.** -/
theorem region_rejects (S : List R) (hS : S.Nodup) (b : SemBook) (T : Trace)
    (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ T.tabs) (l : Link × Bool) (hl : l ∈ regionLinks b T t)
    (hwf : l.1.WF) (hbad : ¬ l.1.Ok) : (regionCheck (R := R) b T t).Small S := by
  obtain ⟨ports, C, σ, entry, he⟩ := regionLinks_static b T t l hl
  have hC : l.1.C ≤ adjC b T :=
    le_maxOf _ _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
  refine groupCheck_small S hS _ _ _ _ (regionHosts_fit b T t) ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
  rw [he] at hwf hbad hC ⊢
  exact Link.static_broken ⟨t.2, ports⟩ C σ entry hwf hbad _ _ hC

/-- **A region whose static links hold passes its group check at every coin**, the chain host's
lanes one chain where the book asks for the check (`hchain`: an active lane past the first follows
a lane whose adjacent ports' enables sum to one). -/
theorem region_complete (b : SemBook) (T : Trace) (t : SemSrc × List (Nat → BitVec 64))
    (hok : ∀ l ∈ regionLinks b T t, l.1.Ok)
    (hchain : chainOf b t.1 = true → ∀ u, u + 1 < 2 ^ lg t.2.length → (laneAct t (u + 1) : R) ≠ zero →
      rowEnSum (compile t.1).adjPorts.length (Host.en (R := R) ⟨t.2, (compile t.1).adjPorts⟩) u = one)
    (z : List R) (hz : z.length = (regionCheck (R := R) b T t).coins) :
    (regionCheck (R := R) b T t).pass z = true := by
  apply decide_eq_true
  refine group_defect_complete _ _ _ _ (fun h hh p u _ _ hen => ?_) (fun h hh act hact u hu ha => ?_) z hz
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hh
    obtain ⟨ports, C, σ, entry, he⟩ := regionLinks_static b T t l hl
    have hokl := hok l hl
    rw [he] at hokl hen ⊢
    exact Link.static_holds _ _ _ _ hokl p u hen
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hh
    have hact' : (if l.2 then some (laneAct (R := R) t) else none) = some act := hact
    have hc : l.2 = true := by
      cases hl2 : l.2 with
      | true => rfl
      | false => rw [hl2] at hact'; exact absurd hact' (by simp)
    obtain ⟨hadj, hch⟩ := regionLinks_chain b T t l hl hc
    rw [hc] at hact'
    have hae : laneAct (R := R) t = act := by simpa using hact'
    subst hae
    rw [hadj]
    exact hchain hch u hu ha

/-- **An exec link with no part that does not hold**: a region's lookup call ports of that width,
read against the zero record (`emptyTargetLink`), do not hold. -/
theorem exec_empty_bad (T : Trace) (W : Nat) (hemp : (execParts T.tabs W).isEmpty = true)
    (hbad : ¬ (execLink T W).Ok) :
    ∃ t ∈ T.tabs, W ∈ emptyWidths T t ∧ (emptyTargetLink t W).WF ∧ ¬ (emptyTargetLink t W).Ok := by
  obtain ⟨H, hH, q, hq, w, hw, hen, j, hne⟩ := Link.not_ok_mem hbad
  have hne' : List.replicate W 0 ≠ portWords q w := by
    rw [← execEntry_no_parts T.tabs W hemp j]; exact hne
  obtain ⟨lp, hlp, hsome⟩ := List.mem_filterMap.mp hH
  have hHe := hostOf_some hsome
  subst hHe
  obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hlp
  refine ⟨t, ht, ?_, ⟨fun H' hH' _ p hp => ?_, fun _ => replicate_wf W⟩, fun hok => ?_⟩
  · have hW : q.vals.length = W := of_decide_eq_true hq2
    exact List.mem_mergeSort.mpr (List.mem_filter.mpr
      ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨q, hq1, hW⟩), hemp⟩)
  · have hHe : H' = ⟨t.2, (compile t.1).lookupExecPorts.filter fun p => p.vals.length = W⟩ := by
      simpa [emptyTargetLink, Link.static] using hH'
    subst hHe
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    show portWidth p = W
    rw [portWidth_none (exec_shape ((execPorts_kinds _ p).mpr (Or.inl hp1))).1]
    exact of_decide_eq_true hp2
  · obtain ⟨j', hj'⟩ := hok.mem (H := ⟨t.2, (compile t.1).lookupExecPorts.filter fun p => p.vals.length = W⟩)
      List.mem_cons_self hq hw hen
    exact hne' hj'

/-- **Every check of a trace**: the exec pointer link of each width some active region's records
have, the arena and hash links, ONE group check per region with a static link (its adjacent link,
its lookup call ports with no active target, its table reads and its static groups: the hosts of
one segment of `AdjacentLinkCo`), and every column of its aligned sponge ports. -/
def Trace.checksWithArena (T : Trace) (b : SemBook) (arena : Link) : List (CoinCheck R) :=
  ((execWidths T).filter fun W => !(execParts T.tabs W).isEmpty).map (fun W => (execLink T W).pointerCheck) ++
  ([arena.pointerCheck, (hashLink T).pointerCheck] ++
  ((T.tabs.filter fun t => !(regionLinks b T t).isEmpty).map (fun t => regionCheck b T t) ++
   T.tabs.flatMap (fun t => ((compile t.1).alignedPorts.filter fun p => ¬ isPerm p).flatMap fun p =>
     (List.range p.vals.length).map fun c => alignedCheck T t p c)))

/-- The ordinary entry uses the arena link selected by its ABI. -/
def Trace.checks (T : Trace) (b : SemBook) : List (CoinCheck R) :=
  ((execWidths T).filter fun W => !(execParts T.tabs W).isEmpty).map (fun W => (execLink T W).pointerCheck) ++
  ([(arenaLink T).pointerCheck, (hashLink T).pointerCheck] ++
  ((T.tabs.filter fun t => !(regionLinks b T t).isEmpty).map (fun t => regionCheck b T t) ++
   T.tabs.flatMap (fun t => ((compile t.1).alignedPorts.filter fun p => ¬ isPerm p).flatMap fun p =>
     (List.range p.vals.length).map fun c => alignedCheck T t p c)))

/-- A region's static link that does not hold: the region's group check is a check of the trace
and passes on few coins. -/
theorem region_small_with_arena (arena : Link) (S : List R) (hS : S.Nodup) (b : SemBook) (T : Trace)
    (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ T.tabs) (l : Link × Bool) (hl : l ∈ regionLinks b T t)
    (hwf : l.1.WF) (hbad : ¬ l.1.Ok) : ∃ c ∈ T.checksWithArena (R := R) b arena, c.Small S := by
  refine ⟨regionCheck b T t, ?_, region_rejects S hS b T t ht l hl hwf hbad⟩
  have hne : (!(regionLinks b T t).isEmpty) = true := by
    cases hr : regionLinks b T t with
    | nil => rw [hr] at hl; exact absurd hl List.not_mem_nil
    | cons _ _ => rfl
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, hne⟩, rfl⟩)))

theorem region_small (S : List R) (hS : S.Nodup) (b : SemBook) (T : Trace)
    (t : SemSrc × List (Nat → BitVec 64)) (ht : t ∈ T.tabs) (l : Link × Bool) (hl : l ∈ regionLinks b T t)
    (hwf : l.1.WF) (hbad : ¬ l.1.Ok) : ∃ c ∈ T.checks (R := R) b, c.Small S :=
  region_small_with_arena (arenaLink T) S hS b T t ht l hl hwf hbad

/-- **Every link of a trace holds, or one of its checks passes on few coins.** -/
theorem links_with_arena_or_small (S : List R) (hS : S.Nodup) (b : SemBook) (hwf : LinksWF b) (T : Trace)
    (arena : Link) (wf : arena.WF) (reads : arena.Ok → (arenaLink T).Ok)
    (hSrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs) :
    arena.Ok ∧ T.LinksOk b ∨ ∃ c ∈ T.checksWithArena (R := R) b arena, c.Small S := by
  by_cases h1 : ∀ W, (execLink T W).Ok
  case neg =>
    obtain ⟨W, hW⟩ := Classical.not_forall.mp h1
    have hmem : W ∈ execWidths T := Classical.byContradiction fun hn => hW (execLink_ok_of_not_width T W hn)
    by_cases hemp : (execParts T.tabs W).isEmpty = true
    · obtain ⟨t, ht, hWm, hwf', hbad'⟩ := exec_empty_bad T W hemp hW
      exact Or.inr (region_small_with_arena arena S hS b T t ht (emptyTargetLink t W, false)
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨W, hWm, rfl⟩))) hwf' hbad')
    · exact Or.inr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨W, List.mem_filter.mpr
          ⟨hmem, by simpa using hemp⟩, rfl⟩),
        Link.pointer_rejects S hS _ (execLink_wf T W) hW⟩
  by_cases h2 : arena.Ok
  case neg =>
    exact Or.inr ⟨_, List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self),
      Link.pointer_rejects S hS _ wf h2⟩
  by_cases h3 : (hashLink T).Ok
  case neg =>
    exact Or.inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      Link.pointer_rejects S hS _ (hashLink_wf b hwf T hSrc) h3⟩
  by_cases h4 : ∀ t ∈ T.tabs, (adjLink t).Ok
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h4
    obtain ⟨ht, hbad⟩ := Classical.not_imp.mp ht
    obtain ⟨p, hp, _⟩ := Link.static_not_ok hbad
    have hports : ¬ (compile t.1).adjPorts.isEmpty = true := by
      intro he
      have hp' : p < (compile t.1).adjPorts.length := hp
      rw [List.isEmpty_iff.mp he] at hp'
      exact absurd hp' (Nat.not_lt_zero _)
    exact Or.inr (region_small_with_arena arena S hS b T t ht (adjLink t, chainOf b t.1)
      (List.mem_append_left _ (by rw [ite_eq_right hports]; exact List.mem_singleton_self _))
      (adjLink_wf b hwf t (src_of_lanes hSrc ht)) hbad)
  by_cases h5 : ∀ t ∈ T.tabs, ∀ key, (staticLink b T.tabs t key).Ok
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h5
    obtain ⟨ht, hk⟩ := Classical.not_imp.mp ht
    obtain ⟨key, hbad⟩ := Classical.not_forall.mp hk
    have hkey : key ∈ staticKeys (compile t.1) := Classical.byContradiction fun hn =>
      hbad (Link.static_ok_of_no_ports (staticGroup_nil _ key hn))
    obtain ⟨p, hp, u, hu, _, _⟩ := Link.static_not_ok hbad
    exact Or.inr (region_small_with_arena arena S hS b T t ht (staticLink b T.tabs t key, false)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨key, hkey, rfl⟩))))
      (staticLink_wf b hwf T.tabs hSrc t ht key (List.getElem_mem hp) (ne_nil_of_lt hu)) hbad)
  by_cases h6 : ∀ t ∈ T.tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects → (tableLink t tp).Ok
  case neg =>
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h6
    obtain ⟨ht, hk⟩ := Classical.not_imp.mp ht
    obtain ⟨tp, htp⟩ := Classical.not_forall.mp hk
    obtain ⟨htp, hbad⟩ := Classical.not_imp.mp htp
    obtain ⟨p, hp, u, hu, _, _⟩ := Link.static_not_ok hbad
    exact Or.inr (region_small_with_arena arena S hS b T t ht (tableLink t tp, false)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨tp, List.mem_filterMap.mpr ⟨_, htp, rfl⟩, rfl⟩))))
      (tableLink_wf b hwf t (src_of_lanes hSrc ht (ne_nil_of_lt hu)) tp htp) hbad)
  by_cases small : ∃ c ∈ T.checksWithArena (R := R) b arena, c.Small S
  · exact .inr small
  refine .inl ⟨h2, h1, reads h2, h3, h4, h5, h6, ?_⟩
  intro t ht p hp hperm
  apply aligned_of_columns S hS
  intro c hc hsmall
  exact small ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht,
      List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hperm⟩,
        List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩⟩))), hsmall⟩

/-- **Every link of a trace holds, or one of its checks passes on few coins.** -/
theorem links_ok_or_small (S : List R) (hS : S.Nodup) (b : SemBook) (hwf : LinksWF b) (T : Trace)
    (hSrc : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs) :
    T.LinksOk b ∨ ∃ c ∈ T.checks (R := R) b, c.Small S :=
  (links_with_arena_or_small S hS b hwf T (arenaLink T) (arenaLink_wf T) id hSrc).imp_left And.right

/-- **A `sem_vm` trace is in the book's semantics, or a link check passes on few coins.**

For every book and every committed trace whose lanes satisfy their regions' circuits: EITHER every
enabled lane's record is in `BookSem b (heapOf T.arena) T.spongeRel` (the heap is the committed
arena, the sponge the instances of the committed sponge tables), and so is the entry's record when
its `en` word is `!0` and the wiring copies it to lane 0 of the entry region (`Trace.RootCopy`); OR some check `c` of the trace (`Trace.checks`: the lookup defect of the
exec, arena or hash link, the group defect of a region's adjacent, static and table links, or one
column of an aligned link, each instantiated from `compile src`'s ports and this trace) is zero on at most
`c.coins · |S|^(c.coins - 1)` of the `|S|^c.coins` tuples of its coins drawn from `S`.

The hypotheses that remain, and who discharges each:
* `hS`: the challenge set has no repeats (the field's elements).
* `hcost`: a property of the book (`allSemBooks_costs` for the pinned books; `sem_vm.rs` checks
  `cost ≥ 1` when it loads one).
* `hwf` (`LinksWF b`): the widths of the book's ports agree with their links' records. Decidable
  (`by decide` for a pinned book); `sem_vm.rs` refuses a book without it (`check_ports`,
  `PointerLinkCo::new`, `AdjacentLinkCo::new`).
* `hSat`: every committed lane is a lane of a region of the book, satisfying its circuit and field
  system: the regions' coprocessors (`RaggedSimdWordAndCo`, `SimdBinExtMulCo`), not derived here.

What the conclusion leaves to other layers:
* that an accepting verifier means each check's defect is zero at the coins it drew: the links'
  sum-checks, claim batches and the commitment's opening (`PortChecks.group_check_sound`,
  `PortChecks.LaneBatch.adjacent_lane_batch_sound`, `PortChecks.aligned_link_sound`, `Dsig.Piop.PointerLink.lambda_separation`,
  `Dsig.Spine.ClaimBatch.claim_batch_sound` are the pieces; they are not composed with this);
* that the committed pointer chunks are one-hot, so that a pointer is the index this statement
  takes it to be (`Dsig.Piop.PointerLink.rows_onehot_rejects`); here a pointer is a word;
* that the sponge tables hold Keccak-p instances (`trace_sound_real`'s three hypotheses).

The range premises `hwp`, `hwe` of the counting theorems are discharged: every word is a
`BitVec 64`. -/
theorem trace_sound (S : List R) (hS : S.Nodup) (b : SemBook)
    (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (hwf : LinksWF b) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) b, c.Small S := by
  rcases links_ok_or_small S hS b hwf T (fun l hl => (hSat l hl).1) with hOk | hsmall
  · exact Or.inl ⟨links_book_sound b hcost T hSat hOk, links_entry_sound b hcost T hSat hOk⟩
  · exact Or.inr hsmall

/-- **`trace_sound` over the Keccak-p sponge.** The first alternative is stated over the relation
"a one-block sponge instance or a permutation instance" (`SpongeReal`, `PermReal`). A hash query
names its reply's width, so the width picks the disjunct: a reply to an eight-word query with
four outputs is the one-block sponge of its inputs (`SemVmLinks.replyOk_hash_real`), a reply to a
25-word query with 25 outputs a permutation (`SemVmLinks.replyOk_perm_real`).

Hypotheses: `trace_sound`'s, and `hTab`, `hComp`, `hPerm`: the sponge table's and the companions'
records are records of witnesses of `keccakSponge64Circuit rounds dom`, and every permutation
port holds a permutation. The sponge coprocessors discharge them (`sponge_co`, `companion_co`,
`perm_co` of `sem_vm.rs`; hiding: the regions batch's sponge and companion regions); they are not derived here. -/
theorem trace_sound_real (S : List R) (hS : S.Nodup) (b : SemBook)
    (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (hwf : LinksWF b) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal rounds (p.vals.map w)) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
          (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
          (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := R) b, c.Small S := by
  rcases links_ok_or_small S hS b hwf T (fun l hl => (hSat l hl).1) with hOk | hsmall
  · exact Or.inl (links_book_sound_real b hcost T hSat hOk rounds dom hTab hComp hPerm)
  · exact Or.inr hsmall

/-! ## 8. Every check at once -/

/-- Every check of a list passes, each on its own slice of the coins. -/
def allPass : List (CoinCheck R) → List R → Bool
  | [], _ => true
  | c :: cs, z => c.pass (z.take c.coins) && allPass cs (z.drop c.coins)

/-- The coins of a list of checks. -/
def totalCoins : List (CoinCheck R) → Nat
  | [] => 0
  | c :: cs => c.coins + totalCoins cs

/-- The most coins of one check of a list. -/
def maxCoins : List (CoinCheck R) → Nat
  | [] => 0
  | c :: cs => max c.coins (maxCoins cs)

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem le_maxCoins : ∀ (cs : List (CoinCheck R)) (c : CoinCheck R), c ∈ cs → c.coins ≤ maxCoins cs
  | [], _, h => by simp at h
  | d :: ds, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxCoins ds c h) (Nat.le_max_right _ _)

omit [LawfulIntegralDomain R] [DecidableEq R] in
/-- **If one check of a list passes on few coins, all of them pass on few**: with independent
coins for each check, the tuples on which every check passes number at most
`c.coins · |S|^(n - 1)` of the `|S|^n`, `n` the coins of the list. -/
theorem joint_small (S : List R) : ∀ (cs : List (CoinCheck R)) (c : CoinCheck R), c ∈ cs → c.Small S →
    ((tuples S (totalCoins cs)).filter (allPass cs)).length * S.length ≤ c.coins * S.length ^ totalCoins cs
  | [], _, h, _ => by simp at h
  | d :: ds, c, h, hs => by
    rcases List.mem_cons.mp h with rfl | h
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ (fun z => c.pass (z.take c.coins))
        (fun z _ hz => ?_))) (count_take S c.coins (totalCoins ds) c.coins c.pass hs)
      simp only [allPass, Bool.and_eq_true] at hz
      exact hz.1
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _
        (fun z => allPass ds (z.drop d.coins)) (fun z _ hz => ?_)))
        (count_drop S d.coins (totalCoins ds) c.coins (allPass ds) (joint_small S ds c h hs))
      simp only [allPass, Bool.and_eq_true] at hz
      exact hz.2

/-- **`trace_sound` with one bound.** Either the trace is in the book's semantics (as in
`trace_sound`), or the coin tuples on which every check of the trace passes, each check on its own
coins, number at most `maxCoins · |S|^(n - 1)` of the `|S|^n`: a fraction `maxCoins / |S|`, with
`maxCoins` the most coins one check draws and `n` the coins of all of them. The hypotheses are
`trace_sound`'s. Where the Rust shares coins between checks (`τ_b`, `γ` within one coprocessor)
the per-check statement `trace_sound` is the one that applies. -/
theorem trace_sound_joint (S : List R) (hS : S.Nodup) (b : SemBook)
    (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (hwf : LinksWF b) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (totalCoins (T.checks (R := R) b))).filter (allPass (T.checks b))).length * S.length
      ≤ maxCoins (T.checks (R := R) b) * S.length ^ totalCoins (T.checks (R := R) b) := by
  rcases trace_sound S hS b hcost hwf T hSat with h | ⟨c, hc, hs⟩
  · exact Or.inl h
  · exact Or.inr (Nat.le_trans (joint_small S _ c hc hs)
      (Nat.mul_le_mul_right _ (le_maxCoins _ c hc)))

end Composed

/-- **`trace_sound` over `GF(2^320)`**, the field of `dsig-slab`, with every coin drawn from all
`2^320` elements: either the trace is in the book's semantics (as in `trace_sound`), or some check
of the trace passes on at most `c.coins · (2^320)^(c.coins - 1)` of the `(2^320)^c.coins` coin
tuples, a fraction `c.coins / 2^320`. The hypotheses are `trace_sound`'s without `hS`. -/
theorem trace_sound_binExt (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (hwf : LinksWF b) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ∃ c ∈ T.checks (R := Dsig.BinField.BinExt320) b,
      ((tuples Dsig.BinField.BinExt320.elems c.coins).filter c.pass).length * 2 ^ 320
        ≤ c.coins * (2 ^ 320) ^ c.coins := by
  rcases trace_sound Dsig.BinField.BinExt320.elems Dsig.BinField.BinExt320.nodup_elems b hcost hwf T hSat
    with h | ⟨c, hc, hs⟩
  · exact Or.inl h
  · refine Or.inr ⟨c, hc, ?_⟩
    unfold CoinCheck.Small at hs
    rwa [Dsig.BinField.BinExt320.length_elems] at hs

/-! ## 9. The pinned books, and a trace that meets every hypothesis -/

/-- **The pinned books' link widths agree**: `trace_sound`'s `hwf` for every book of
`allSemBooks`. -/
theorem allSemBooks_linksWF : ∀ b ∈ allSemBooks, LinksWF b := by kernel_decide

instance (L : Link) : Decidable L.Ok := by unfold Link.Ok; infer_instance

/-- The entry's words for the two-lane trace of `tinyBook`: its root call's record
`(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)` is the `caller` lane's. -/
def tinyEntry : Nat → BitVec 64 := wOf [BitVec.allOnes 64, 0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64]

/-- The two-lane trace of `tinyBook` (`SemVmRefine.tooth_book_sound_satisfiable`) as a committed
trace: `caller` and `id` each run once, with no arena cell and an unused sponge table. The entry
region is `caller` (region 0), whose lane 0 the wiring copies the entry's record to. The exec link
of width 8 has one host (`caller`) and two parts of one lane each, at entries 0 (`caller`) and 1
(`id`): `caller`'s call points at entry 1. -/
def tinyTrace : Trace where
  tabs := [(callerSrc, [wCaller]), (idSrc, [wId])]
  entry := tinyEntry
  rootMode := .retWord
  root := 0
  obl := false
  arena := []
  spongeLg := 1
  sponge := fun _ _ => 0#64
  comp := fun _ _ _ _ => 0#64
  execPtr := fun _ _ _ _ => 1#64
  arenaPtr := fun _ _ _ => 0#64
  hashPtr := fun _ _ _ => 0#64

/-- **`trace_sound`'s hypotheses hold of `tinyTrace`, and so does every link of it**: the book's
costs and widths, the lanes' circuits, the entry's `en`, the root copy, and `Trace.LinksOk` with
the committed pointers above. The `caller` lane's record and the entry's are then in the book's semantics over
the trace's own heap and sponge. -/
example :
    (∀ src ∈ tinyBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) ∧ LinksWF tinyBook ∧
    (∀ l ∈ tableLanes tinyTrace.tabs,
      l.1 ∈ tinyBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2) ∧
    tinyTrace.entry entryWEn = BitVec.allOnes 64 ∧ tinyTrace.RootCopy entryRecord ∧ tinyTrace.LinksOk tinyBook ∧
    BookSem tinyBook (heapOf tinyTrace.arena) tinyTrace.spongeRel ⟨0#64, 7#64, 0#64, 5#64, 7#64, 3#64, 0#64, []⟩ ∧
    BookSem tinyBook (heapOf tinyTrace.arena) tinyTrace.spongeRel (recOfVals (entryRecord.map tinyTrace.entry)) := by
  obtain ⟨hc, hi, _⟩ := tiny_lanes_sat
  have hmem : ∀ l, l ∈ tableLanes tinyTrace.tabs → l = (callerSrc, wCaller) ∨ l = (idSrc, wId) := by
    intro l hl; simpa [tableLanes, tinyTrace] using hl
  have htabs : ∀ t, t ∈ tinyTrace.tabs → t = (callerSrc, [wCaller]) ∨ t = (idSrc, [wId]) := by
    intro t ht; simpa [tinyTrace] using ht
  have hcost : ∀ src ∈ tinyBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by decide
  have hwf : LinksWF tinyBook := by kernel_decide
  have hSat : ∀ l ∈ tableLanes tinyTrace.tabs,
      l.1 ∈ tinyBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2 := by
    intro l hl
    rcases hmem l hl with rfl | rfl
    · exact ⟨by simp [tinyBook], hc, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩
    · exact ⟨by simp [tinyBook], hi, fieldSat_of_empty _ _ (by kernel_decide) (by kernel_decide)⟩
  have hkeys : staticKeys (compile callerSrc) = [] ∧ staticKeys (compile idSrc) = [] := by kernel_decide
  have htread : (compile callerSrc).effects.all (fun e => !Effect.isTread e) = true ∧
      (compile idSrc).effects.all (fun e => !Effect.isTread e) = true := by kernel_decide
  have hal : (compile callerSrc).alignedPorts = [] ∧ (compile idSrc).alignedPorts = [] := by kernel_decide
  have hOk : tinyTrace.LinksOk tinyBook := by
    refine ⟨fun W => ?_, by kernel_decide, by kernel_decide, fun t ht => ?_, fun t ht key => ?_,
      fun t ht tp htp => ?_, fun t ht p hp => ?_⟩
    · by_cases hW : W ∈ execWidths tinyTrace
      · have hws : execWidths tinyTrace = [8] := by kernel_decide
        rw [hws] at hW
        have h8 : W = 8 := by simpa using hW
        subst h8
        kernel_decide
      · exact execLink_ok_of_not_width _ _ hW
    · rcases htabs t ht with rfl | rfl <;> kernel_decide
    · apply Link.static_ok_of_no_ports
      apply staticGroup_nil
      rcases htabs t ht with rfl | rfl
      · rw [hkeys.1]; simp
      · rw [hkeys.2]; simp
    · exfalso
      rcases htabs t ht with rfl | rfl
      · have := List.all_eq_true.mp htread.1 _ htp
        simp [Effect.isTread] at this
      · have := List.all_eq_true.mp htread.2 _ htp
        simp [Effect.isTread] at this
    · exfalso
      rcases htabs t ht with rfl | rfl
      · rw [hal.1] at hp; simp at hp
      · rw [hal.2] at hp; simp at hp
  refine ⟨hcost, hwf, hSat, by kernel_decide, by kernel_decide, hOk, ?_,
    links_entry_sound tinyBook hcost tinyTrace hSat hOk (by kernel_decide) (by kernel_decide)⟩
  have h := links_book_sound tinyBook hcost tinyTrace hSat hOk (callerSrc, wCaller)
    (by simp [tableLanes, tinyTrace]) rfl
  rw [caller_record] at h
  exact h

/-- **The exec link has teeth**: with every pointer at entry 0, `caller`'s call names its own
record, which it does not hold, and the link does not hold. -/
example : ¬ (execLink { tinyTrace with execPtr := fun _ _ _ _ => 0#64 } 8).Ok := by kernel_decide

/-- **The root copy has teeth**: with the entry region `id`, the entry's record is not the record
of `id`'s lane 0, and with a changed `arg0` it is not `caller`'s. -/
example : ¬ { tinyTrace with root := 1 }.RootCopy entryRecord ∧
    ¬ { tinyTrace with entry := wOf [BitVec.allOnes 64, 0#64, 8#64, 0#64, 5#64, 7#64, 3#64, 0#64] }.RootCopy
      entryRecord := by kernel_decide

/-- The exec link of `tinyTrace`: one host, two parts of one lane, `caller`'s record at entry 0,
`id`'s at entry 1, and a gap after them. -/
example : (execLink tinyTrace 8).hosts.length = 1 ∧ execWs tinyTrace.tabs 8 = [0, 0] ∧
    (execLink tinyTrace 8).entry 0 = recWords callerSrc wCaller ∧
    (execLink tinyTrace 8).entry 1 = recWords idSrc wId ∧
    (execLink tinyTrace 8).entry 2 = List.replicate 8 0 := by kernel_decide

#assert_std_axioms Link.pointer_rejects groupCheck_small Link.static_broken region_rejects region_complete
  exec_empty_bad aligned_rejects links_ok_or_small trace_sound trace_sound_real joint_small trace_sound_joint
  allSemBooks_linksWF Link.pointer_complete Link.static_holds aligned_complete trace_sound_binExt

end PanZk.Zkvm.SemVmLinks

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanSound
import PanZk.Zkvm.SolanaSquaredBook.OnSolana

/-!
# Which history a custody span can explain

A closing gives at least one nonempty opening into linked batches. For each such
opening, compare the headers and crossings in order, from a supplied logical
cursor and under the instance installed *before* the settlement. The kernel
visits every intermediate root and the final state can receive the records of
`Table.Shown`. A caller still needs the records, the queue and the opening.

The width belongs to the opening. Even the same thirteen child outputs admit
a different width in `Closing.ClosedAlong`. The receipt alone cannot authenticate
a logical cursor or identify which history the network published.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-- Only the first, third and fourth fields come from the raw vault. -/
structure Cut where
  settlements : Nat
  next : Nat
  root : Dg
  consumed : Nat
  deriving DecidableEq

/-- One settlement. Its outbox, if any, is indexed by the old settlement count. -/
def advance (a : Cut) (ps : List Part) : Cut :=
  ⟨a.settlements + 1, a.next + ps.length, lastRoot a.root ps, a.consumed + (total ps).deposits.length⟩

/-- Header fields and decoded flows to compare after authentication and replay.
The header instance names the vault. The step instance is checked separately. -/
structure Row where
  vault : Dg
  seq : Nat
  pre : Dg
  post : Dg
  inbox : Nat
  deposits : List Crossing
  exits : List Crossing
  deriving DecidableEq

def rows (vault : Dg) : Nat → Dg → Nat → List Part → List Row
  | _, _, _, [] => []
  | n, pre, i, p :: ps =>
    let j := i + p.left.deposits.length
    ⟨vault, n, pre, p.post, j, p.left.deposits, p.left.exits⟩ :: rows vault (n+1) p.post j ps

theorem rows_length (vault : Dg) (n : Nat) (pre : Dg) (i : Nat) (ps : List Part) :
    (rows vault n pre i ps).length = ps.length := by
  induction ps generalizing n pre i with
  | nil => rfl
  | cons p ps ih => simp only [rows, List.length_cons, ih]

/-- An exact range check against an opening. No read at or beyond the next
logical header. All arithmetic here is over naturals, before wire encoding. -/
def check (a b : Cut) (vault installed opened : Dg) (ps : List Part) (read : Nat → Option Row) : Bool :=
  decide (0 < ps.length ∧ installed = opened ∧ b = advance a ps ∧
    (List.range ps.length).map (fun i => read (a.next + i)) =
      (rows vault a.next a.root a.consumed ps).map some)

theorem check_iff {a b : Cut} {vault installed opened : Dg} {ps : List Part} {read : Nat → Option Row} :
    check a b vault installed opened ps read = true ↔
      0 < ps.length ∧ installed = opened ∧ b = advance a ps ∧
      ∀ i, i < ps.length → read (a.next + i) = (rows vault a.next a.root a.consumed ps)[i]? := by
  simp only [check, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i hi
    have e := congrArg (fun xs => xs[i]?) h
    rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_map] at e
    have bound : i < (rows vault a.next a.root a.consumed ps).length := by rw [rows_length]; exact hi
    rw [List.getElem?_eq_getElem bound, Option.map_some] at e
    rw [List.getElem?_eq_getElem bound]
    exact Option.some.inj e
  · intro h
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, rows_length]
    · intro i hi hj
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, List.getElem_map, h i hi, List.getElem?_eq_getElem
        (by rw [rows_length]; exact hi)]

/-- With a nonempty opening the logical cursor gains at least one per receipt. -/
theorem lower_bound {a b : Cut} {vault installed opened : Dg} {ps : List Part} {read : Nat → Option Row}
    (start : a.settlements ≤ a.next) (ok : check a b vault installed opened ps read = true) :
    b.settlements ≤ b.next := by
  obtain ⟨pos, _, rfl, _⟩ := check_iff.mp ok
  simp only [advance]
  omega

private theorem rows_append (vault : Dg) (n : Nat) (pre : Dg) (i : Nat) (ps qs : List Part) :
    rows vault n pre i (ps ++ qs) = rows vault n pre i ps ++
      rows vault (n + ps.length) (lastRoot pre ps) (i + (total ps).deposits.length) qs := by
  induction ps generalizing n pre i with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, rows, List.length_cons, lastRoot, total, Left.add, List.length_append, ih]
    rw [Nat.add_assoc i, Nat.add_assoc n, Nat.add_comm 1 ps.length]

/-- Adjacent checks read one contiguous interval, even across a rotation.
Each compares against its own prior instance. They spend two settlement
numbers regardless of how many of the rows have exits. -/
theorem consecutive {a b c : Cut} {vault before after first second : Dg} {ps qs : List Part}
    {read : Nat → Option Row} (one : check a b vault before first ps read = true)
    (two : check b c vault after second qs read = true) :
    first = before ∧ second = after ∧ c.settlements = a.settlements + 2 ∧
    c.next = a.next + (ps ++ qs).length ∧ c.root = lastRoot a.root (ps ++ qs) ∧
    c.consumed = a.consumed + (total (ps ++ qs)).deposits.length ∧
    (List.range (ps ++ qs).length).map (fun i => read (a.next + i)) =
      (rows vault a.next a.root a.consumed (ps ++ qs)).map some := by
  unfold check at one two
  obtain ⟨_, h, rfl, l⟩ := of_decide_eq_true one
  obtain ⟨_, k, rfl, r⟩ := of_decide_eq_true two
  refine ⟨h.symm, k.symm, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [advance, List.length_append, Nat.add_assoc]
  · suffices ∀ (x : Dg) (xs : List Part), lastRoot (lastRoot x xs) qs = lastRoot x (xs ++ qs) from
      this a.root ps
    intro x xs
    induction xs generalizing x with
    | nil => rfl
    | cons p xs ih => exact ih p.post
  · simp only [advance, total_append, Left.add, List.length_append, Nat.add_assoc]
  · rw [List.length_append, List.range_add, List.map_append, List.map_map, rows_append, List.map_append, l]
    simp only [advance] at r
    rw [← r]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    omega

#tooth missing_inside : ∀ {a b : Cut} {vault installed opened : Dg} {ps : List Part}
    {read : Nat → Option Row} {i : Nat}, i < ps.length → read (a.next + i) = none →
    check a b vault installed opened ps read = false := by
  intro a b vault installed opened ps read i hi missing
  apply Bool.eq_false_iff.mpr
  intro ok
  have e := (check_iff.mp ok).2.2.2 i hi
  rw [missing, List.getElem?_eq_getElem (by rw [rows_length]; exact hi)] at e
  cases e

variable {H : Comp} {Q : Asked} {cfg : Config} {E : Type}

/-- Strengthen the traversal of `span_passes` with the final opening and
inbox, retaining the very same action list at every root. -/
private theorem traverse [Nonempty E] {be : Backend E} {inst : Dg}
    (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (sigs : TakesSigs H Q be inst) :
    ∀ {ps : List Part} {pre : Dg} {s : L2State}, Linked H Q inst pre ps →
      (∀ y ∈ (total ps).claims, Held H Q be inst y) → Kept H Q s → rootOf H s = pre →
      NextDeposits H Q cfg s.inbox (total ps).deposits →
      ∃ (as : List (List (Action E))) (t : L2State), Passes H cfg be s ps as t ∧
        as.length = ps.length ∧ applyAll cfg be s as.flatten = some t ∧ Kept H Q t ∧
        rootOf H t = lastRoot pre ps ∧ t.inbox = s.inbox + (total ps).deposits.length
  | [], _, s, _, _, ks, e, _ => ⟨[], s, rfl, rfl, rfl, ks, e, rfl⟩
  | p :: ps, _, s, lk, held, ks, e, nd => by
    obtain ⟨one, rest⟩ := NextDeposits.append nd
    obtain ⟨a, m, run, g, w, ri, root, len, exits⟩ :=
      (step_refines bc sigs lk.1 (fun y h => held y (List.mem_append_left _ h))
        ks.good ks.within ks.root e one).resolve_left nb
    have cursor := lk.1.inbox nb ks.good ks.within ks.root e g w ri root
    obtain ⟨as, t, pass, size, all, kt, post, endAt⟩ :=
      traverse nb bc sigs lk.2 (fun y h => held y (List.mem_append_right _ h))
        ⟨g, w, ri⟩ root (by rw [cursor]; exact rest)
    exact ⟨a :: as, t, ⟨m, run, g, root, len, exits, pass⟩, congrArg Nat.succ size,
      applyAll_append run all, kt, post, by simp only [endAt, cursor, total, Left.add, List.length_append, Nat.add_assoc]⟩

variable {P : Permutation} {C : SRec → Prop} {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}

/-- Every opening of the accepted child can be compared to a contiguous
history. The end cut uses the public post-root and consumed word. The number
of headers is the length of the traversal, independent of the number of
actions, entries or exits. The current instance must come from the caller's
pre-rotation deployment, never from the successor commitment. -/
def Explains (cfg : Config) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop)
    (r : SpanRun H Q P C mem fixed pre vault ret) (s : L2State) : Prop :=
    let opens := Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key)
    let be := Closing.insideBackend H Q ev Says r.inst
    (∃ ps, opens ps) ∧ ∀ ps, opens ps →
      ps ≠ [] ∧ Linked H Q r.inst pre ps ∧ (total ps).deposits = r.ds ∧ (total ps).exits = r.es ∧
      ∃ (as : List (List (Action E))) (t : L2State),
        Passes H cfg be s ps as t ∧ as.length = ps.length ∧ applyAll cfg be s as.flatten = some t ∧
        Kept H Q t ∧ rootOf H t = r.s.post ∧ t.inbox = s.inbox + r.rs.length ∧
        r.s.consumedTo.toNat = t.inbox ∧ as.flatten.length = r.acts.toNat ∧
        as.flatten.flatMap exitsOf = r.es.map (fun x => x.pays H) ∧
        (∀ (raw first : Nat) (b : Cut) (installed : Dg) (read : Nat → Option Row),
          check ⟨raw, first, pre, s.inbox⟩ b vault installed r.inst ps read = true ↔
          installed = r.inst ∧ b = ⟨raw + 1, first + as.length, r.s.post, r.s.consumedTo.toNat⟩ ∧
          ∀ i, i < ps.length → read (first + i) = (rows vault first pre s.inbox ps)[i]?) ∧
        (∀ {table : Table} {ws : List (List Dg)} {d reg counts sums : Dg},
          table.Has H Q s → Table.Shown H Q pre r.s.post ws d reg counts sums →
          (table.wrote ws d reg counts sums).Has H Q t)

/-- Produce the history directly from the accepted child and the queue on
the same branch on which the ledger refinement is available. -/
theorem explain [Nonempty E] (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) (r : SpanRun H Q P C mem fixed pre vault ret)
    (child : Closing.Runs H Q ev Says r.inst pre r.s.post (spanChildOuts mem r.base r.key))
    {s : L2State} (ks : Kept H Q s) (root : rootOf H s = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[s.inbox + j]? = some (spanDepositOf H r.rs[j])) :
    Explains cfg ev Says r s := by
  unfold Explains
  intro opens be
  obtain ⟨_, cursor, _⟩ := (custodySpan_settles bc r child ks.good ks.within ks.root root).resolve_left nb
  refine ⟨child.unfold, fun ps along => ?_⟩
  unfold opens at along
  rw [r.childOuts_eq] at along
  have empty : ∀ y ∈ ([] : List Dg), Held H Q be r.inst y := fun _ h => nomatch h
  obtain ⟨ne, lk, last, ds, es, _, count, _, held⟩ :=
    Closing.ClosedAlong.compared (cl := []) nb (fun _ h => Closing.ShownBy.held h) trivial empty r.hd r.he along
  have nd := r.taken.next s.inbox r.carried queue
  obtain ⟨as, t, pass, size, run, kt, post, inbox⟩ :=
    traverse nb bc (Closing.insideBackend_sigs r.inst) lk held ks root (by rw [ds]; exact nd)
  rw [last] at post
  rw [ds, ← r.taken.length] at inbox
  have word : r.s.consumedTo.toNat = t.inbox := by
    have eq : r.s.consumedTo = w64 t.inbox := by simp only [cursor, inbox, w64, BitVec.ofNat_add]
    rw [eq, w64_toNat kt.good.inbox]
  obtain ⟨len, paid⟩ := Closing.passes_totals pass
  refine ⟨ne, lk, ds, es, as, t, pass, size, run, kt, post, inbox, word, len.trans count,
    by rw [paid, es], ?_, fun kept shown => shown.has nb ks.within ks.root root kt.within kt.root post kept⟩
  intro raw first b installed read
  have pos := List.length_pos_iff.mpr ne
  simp only [check_iff, advance, pos, size, last, word, inbox, ds, ← r.taken.length, true_and]

theorem history [Nonempty E] (bc : BookCfg H Q cfg) (r : SpanRun H Q P C mem fixed pre vault ret)
    (child : Closing.Runs H Q ev Says r.inst pre r.s.post (spanChildOuts mem r.base r.key))
    {s : L2State} (ks : Kept H Q s) (root : rootOf H s = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[s.inbox + j]? = some (spanDepositOf H r.rs[j])) :
    Broken H Q ∨ Explains cfg ev Says r s := by
  by_cases nb : Broken H Q
  · exact .inl nb
  exact .inr (explain nb bc r child ks root queue)

/-- Produce the opening obligation from the entry and its extracted proof
tree. The checked child supplies the step instance, including when the
receipt names a successor. Extracting that tree from proof bytes remains
the same premise as in `custodySpanBook_settles`. -/
theorem from_book [Nonempty E] {sp : SpongeRel}
    (hs : IsComp H Q sp) (hp : IsPerm P sp) (hk : MlDsaBook.IsPerm sp)
    (bc : BookCfg H Q cfg) (entry : SRec)
    (run : BookSem (custodySpanBook fixed) mem sp entry)
    (reg : entry.region = BitVec.ofNat 64 rSpanSettle) (ok : entry.status = 0#64)
    (signed : ∀ name, (spanKeysList mem)[ordersKey]? = some name → ∀ S, Says name S → Closing.OrdersSay H Q S)
    (righted : ∀ name, (spanKeysList mem)[rightsKey]? = some name → ∀ S, Says name S → Closing.RightsSay H Q S)
    (joined : Closing.Joined H Q ev Says (spanKeysList mem))
    (proof : Closing.Proofs H Q Says sp (spanKeysList mem)
      (dgS (SpanChildChecked.stream mem (spanKidBase mem)) (nameWords + instAt))
      (dgAt entry.carry 0) (recAt mem (mem entry.ret).1) (spanChildOuts mem (spanKidBase mem) (spanKidKey mem)))
    {s : L2State} (ks : Kept H Q s) (root : rootOf H s = dgAt entry.carry 0) :
    Broken H Q ∨ ∃ r : SpanRun H Q P (BookSem (custodySpanBook fixed) mem sp) mem fixed
        (dgAt entry.carry 0) (dgAt entry.carry 4) entry.ret,
      chain H (spanKeysList mem) = fixed ∧
      dgS (SpanChildChecked.stream mem (spanKidBase mem)) (nameWords + instAt) = r.inst ∧
      ((∀ j (hj : j < r.rs.length), cfg.deposits[s.inbox + j]? = some (spanDepositOf H r.rs[j])) →
        Explains cfg ev Says r s) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨r⟩ := custodySpanBook_run hs hp hk fixed mem entry run reg ok
  have keys : blocksAt mem r.first r.cnt.toNat = spanKeysList mem := by rw [r.first_eq, r.cnt_eq]; rfl
  have named := r.named
  rw [keys] at named
  have opened : dgS (SpanChildChecked.stream mem (spanKidBase mem)) (nameWords + instAt) = r.inst := by
    rw [← r.base_eq]
    exact r.child.inst
  rw [opened, r.retPost, ← r.base_eq, ← r.key_eq] at proof
  have child := Closing.tree_runs hs nb named.2 signed righted joined proof
  exact .inr ⟨r, named.1, opened, explain nb bc r child ks root⟩

/-- A successor step instance cannot stand in for the installed instance. -/
#tooth wrong_instance : ∀ {a b : Cut} {installed opened : Dg}, installed ≠ opened →
    ∀ vault ps read, check a b vault installed opened ps read = false := by
  intro a b installed opened ne vault ps read
  exact Bool.eq_false_iff.mpr fun ok => ne (check_iff.mp ok).2.1

/-- A repeated terminal root is possible at the *same* child outputs, even
including the action count and the marks on all claims. This concerns the
semantic opening, with no assertion about producing another binary proof. -/
theorem repeated_endpoint {inst post : Dg} {By : Dg → Prop} {outs : List Word} {ps : List Part}
    (nb : ¬ Broken H Q) (h : Closing.ClosedAlong H Q By inst pre post outs ps) :
    Closing.ClosedAlong H Q By inst pre post outs (ps ++ [⟨post, {}⟩]) := by
  obtain ⟨x, l, ⟨ne, lk, last, tot, small⟩, rest⟩ := h
  have step := span_is_one_run nb lk ne
  rw [last] at step
  obtain ⟨_, _, _, _, _, _, _, run⟩ := step
  obtain ⟨c, idle, low, top, eq, _⟩ := run.ends
  have halt : BookStep H Q post inst post {} := by
    refine ⟨3, { c with inst }, idle, rfl, low, top, eq, ?_⟩
    rw [← eq]
    exact .halt _ idle low top
  obtain ⟨linked, endAt⟩ := Closing.link_spans (bs := [⟨post, {}⟩]) lk last ⟨halt, trivial⟩
  refine ⟨x, l, ⟨by simp, linked, endAt, ?_, small⟩, rest⟩
  rw [total_append, tot]
  exact Fold.Left.add_zero x

/-- A width attached to the statement alone would have to count the same
opening both with and without the final halt. -/
#tooth no_statement_width : ∀ {inst post : Dg} {By : Dg → Prop} {outs : List Word},
    ¬ Broken H Q → Closing.ClosedBy H Q By inst pre post outs →
    ¬ ∃ width : Nat, ∀ ps, Closing.ClosedAlong H Q By inst pre post outs ps → ps.length = width := by
  rintro inst post By outs nb ⟨ps, h⟩ ⟨width, unique⟩
  have one := unique ps h
  have two := unique _ (repeated_endpoint nb h)
  rw [List.length_append, List.length_singleton] at two
  omega

/-- One settlement of a deposit, then one of six ticks, another deposit
and a tick. Two entries taken, nine headers, no exit or outbox to locate
the end by. The reader has precisely the nine rows. -/
#tooth one_then_eight :
    ∀ (H : Comp) (vault inst : Dg),
    let r : Record := ⟨0#64, 0#64, Dg.zero, 5#64, Dg.zero, Dg.zero, 0#64, Dg.zero⟩
    let u := { r with seq := 1#64, amount := 7#64 }
    let cfg := { Example.cfg with
      bridged := fun a => a == native
      deposits := [spanDepositOf H r, spanDepositOf H u] }
    let s := { Example.start with accounts := [] }
    let m := Mempool.take cfg (fun _ _ => none) s (spanDepositOf H r)
    let t := fun n : Nat => { m with slot := m.slot + n }
    let v := Mempool.take cfg (fun _ _ => none) (t 6) (spanDepositOf H u)
    let z := { v with slot := v.slot + 1 }
    let first : List Part := [⟨rootOf H m, { deposits := [spanCrossing H r], acts := 1 }⟩]
    let tick := fun n : Nat => (⟨rootOf H (t n), { acts := 1 }⟩ : Part)
    let rest : List Part := [tick 1, tick 2, tick 3, tick 4, tick 5, tick 6,
      ⟨rootOf H v, { deposits := [spanCrossing H u], acts := 1 }⟩, ⟨rootOf H z, { acts := 1 }⟩]
    let a : Cut := ⟨0, 0, rootOf H s, 0⟩
    let b : Cut := ⟨1, 1, rootOf H m, 1⟩
    let c : Cut := ⟨2, 9, rootOf H z, 2⟩
    let read := fun i : Nat => (rows vault 0 a.root 0 (first ++ rest))[i]?
    applyAll cfg Example.be s [.deposit] = some m ∧
    applyAll cfg Example.be m [.tick, .tick, .tick, .tick, .tick, .tick, .deposit, .tick] = some z ∧
    z.inbox = 2 ∧ (total rest).exits = [] ∧
    SpanTaken H 0#64 1#64 [u] (total rest).deposits ∧
    check a b vault inst inst first read = true ∧ check b c vault inst inst rest read = true ∧
    read 9 = none ∧ check b { c with next := 2 } vault inst inst rest read = false ∧
    check b { c with consumed := 9 } vault inst inst rest read = false := by
  intro H vault inst r u cfg s m t v z first tick rest a b c read
  have kind : r.kind ≠ 1#64 := by
    change 0#64 &&& 0xffffffff#64 ≠ 1#64
    decide
  have p := spanDepositOf_of_no_call H r (fun h => kind h.2)
  have q := spanDepositOf_of_no_call H u (fun h => kind h.2)
  have keep : Mempool.Keeps (fun _ _ => none) := fun _ _ _ e => nomatch e
  have two : z.inbox = 2 := by
    change (Mempool.take cfg (fun _ _ => none) (t 6) (spanDepositOf H u)).inbox = 2
    rw [Mempool.take_inbox keep]
    change (Mempool.take cfg (fun _ _ => none) s (spanDepositOf H r)).inbox + 1 = 2
    rw [Mempool.take_inbox keep]
    rfl
  refine ⟨?_, ?_, two, rfl, .cons rfl (Nat.le_refl _) rfl (.nil _), ?_, ?_, rfl, ?_, ?_⟩
  · simp only [m, cfg, p, q]
    rfl
  · have firstD : spanDepositOf H r = ⟨native, 5, wide Dg.zero, none, none, none⟩ := by rw [p]; simp [depositOf, r]
    have secondD : spanDepositOf H u = ⟨native, 7, wide Dg.zero, none, none, none⟩ := by rw [q]; simp [depositOf, u, r]
    have account : (t 6).accounts = [(wide Dg.zero, .svm 5 none cfg.empty)] := by
      simp only [t, m, firstD, cfg, secondD]
      rfl
    have next : cfg.deposits[(t 6).inbox]? = some (spanDepositOf H u) := by
      change cfg.deposits[(Mempool.take cfg (fun _ _ => none) s (spanDepositOf H r)).inbox]? = _
      rw [Mempool.take_inbox keep]
      rfl
    have paid : SolanaSquared.taken cfg (t 6) (spanDepositOf H u) = some (.svm 12 none cfg.empty) := by
      rw [secondD, taken_plain rfl, account]
      simp [credited, get, creditTo, cfg]
    have plain : (spanDepositOf H u).call = none := by rw [secondD]
    have step : apply cfg Example.be (t 6) .deposit = some v := by
      rw [Mempool.apply_deposit next]
      simp only [v, Mempool.take, Mempool.credit, paid, plain, Option.map_some]
    change applyAll cfg Example.be (t 6) [.deposit, .tick] = some z
    rw [applyAll_one step]
    rfl
  · apply check_iff.mpr
    refine ⟨Nat.succ_pos _, rfl, rfl, fun i hi => ?_⟩
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    rfl
  · apply check_iff.mpr
    refine ⟨Nat.succ_pos _, rfl, rfl, fun i _ => ?_⟩
    rw [Nat.add_comm b.next i]
    rfl
  · apply Bool.eq_false_iff.mpr
    intro ok
    exact (by decide : (2 : Nat) ≠ 9) (congrArg Cut.next (check_iff.mp ok).2.2.1)
  · apply Bool.eq_false_iff.mpr
    intro ok
    exact (by decide : (9 : Nat) ≠ 2) (congrArg Cut.consumed (check_iff.mp ok).2.2.1)

#assert_std_axioms rows_length check_iff lower_bound consecutive missing_inside explain history from_book
  wrong_instance repeated_endpoint no_statement_width one_then_eight

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory

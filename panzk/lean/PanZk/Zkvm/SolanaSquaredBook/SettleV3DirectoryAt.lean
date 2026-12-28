-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3AnsweredLane
import PanZk.Zkvm.SolanaSquaredBook.SettleV3AccountLane
import PanZk.Zkvm.SolanaSquaredBook.SettleV3DirectoryProgram

/-!
# The directory's account under a root of the ledger

`DirectoryAt H Q dir root d`: under the ledger's root `root` the account at the address `dir` has the key, floor and balance that `d` says, and its state opens to the chain of the records that
it has answered and their number. The address is a constant of the program that opens it and no advice.

The account's state is a frame of four digests, the first of which is of the directory: the digest of its state's bytes and that of its eight blocks of metadata
(`DirectoryEditChild.DirectoryMeta.blocks`). `answers` is the second word of the sixth, `answered` the seventh.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- The account tree and the two header hashes in a ledger root. -/
def WholeAt (H : Comp) (Q : Asked) (root : Dg) : Prop :=
  ∃ (f : Nat → Dg) (done reg count totals : Dg), WholeIn H Q f ∧ ChainIn H Q Dg.zero [mapRoot H f, done, count] ∧
      ChainIn H Q Dg.zero [chain H [mapRoot H f, done, count], reg, totals] ∧ root = chain H [chain H [mapRoot H f, done, count], reg, totals]

/-- Use the ledger invariants already available to the settlement theorem. -/
theorem WholeAt.of_state {H : Comp} {Q : Asked} {s : L2State}
    (w : StateIn H Q s) (r : RootIn H Q s) : WholeAt H Q (rootOf H s) := by
  refine ⟨accLeaf H s.accounts, mapRoot H (setLeaf H s.done), mapRoot H (setLeaf H s.registry),
    ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩, ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩,
    w.ledger.tree, r.1, ?_, ?_⟩
  · simpa only [header, commit, nar_wide] using r.2
  · simp only [rootOf, headerRoot, header, commit, nar_wide]

/-- **One root has one directory**: the root of a ledger whose accounts are a whole map. -/
theorem DirectoryAt.unique {H : Comp} {Q : Asked} (nb : ¬ Broken H Q) {dir root : Dg} {d e : DirectoryView}
    (ledger : WholeAt H Q root)
    (h : DirectoryAt H Q dir root d) (k : DirectoryAt H Q dir root e) : d = e := by
  obtain ⟨acc, done, reg, count, totals, state, bytes, studio, doors, config, m0, m1, m2, m3, m4, m5, m7, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  obtain ⟨acc', done', reg', count', totals', state', bytes', studio', doors', config', n0, n1, n2, n3, n4, n5, n7, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := k
  have top := chain_eq nb a2 b2 (a3.symm.trans b3)
  simp only [List.cons.injEq, and_true] at top
  have mid := chain_eq nb a1 b1 top.1
  simp only [List.cons.injEq, and_true] at mid
  obtain ⟨rfl, _, _⟩ := mid
  obtain ⟨f, _, _, _, _, whole, c1, c2, c3⟩ := ledger
  have top' := chain_eq nb a2 c2 (a3.symm.trans c3)
  simp only [List.cons.injEq, and_true] at top'
  have mid' := chain_eq nb a1 c1 top'.1
  simp only [List.cons.injEq, and_true] at mid'
  have dn : dgOf (slotOf dir) = dir := dgOf_slotOf dir
  have val : ∀ {l : List Dg}, ChainIn H Q Dg.zero (dir :: l) → 1 ≤ l.length → Val H Q (slotOf dir) (chain H (dir :: l)) := fun hl two =>
    val_of rfl (by simp only [List.length_cons]; omega) hl
  have va := val a4 (by simp)
  have vb := val b4 (by simp)
  have recs := chain_eq nb a4 b4 ((put_opens nb (.inr va) va a5 whole mid'.1).1.trans (put_opens nb (.inr vb) vb b5 whole mid'.1).1.symm)
  simp only [List.cons.injEq, and_true, true_and] at recs
  obtain ⟨vk, mode, floor, st, port⟩ := recs
  have frame := chain_eq nb a9 b9 (a10.symm.trans (st.trans b10))
  simp only [List.cons.injEq, and_true] at frame
  have meta_ := chain_eq nb a7 b7 (block_inj nb a6 b6 frame.1).2
  simp only [List.cons.injEq, and_true] at meta_
  obtain ⟨_, _, _, _, _, m5e, ans, _⟩ := meta_
  cases d; cases e
  simp only at vk mode floor port ans a8 b8
  simp only [DirectoryView.mk.injEq]
  exact ⟨vk, mode, floor, port, ans, by rw [a8, b8, m5e]⟩

/-- The answer chain computed by the child and the record walk can be
opened independently. The roots, with whole account trees, identify their
endpoints. This extends the history even for batches without any names. -/
theorem DirectoryAnswers.extend {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    {dir pre post : Dg} {rs taken done as : List Record} {a b : DirectoryView}
    (settle : DirectoryAnswers H Q dir pre post rs)
    (before : WholeAt H Q pre) (after : WholeAt H Q post)
    (start : DirectoryAt H Q dir pre a) (finish : DirectoryAt H Q dir post b)
    (prior : Answering H Q dir taken done a.answered)
    (own : ∀ r ∈ as, r.recipient = dir)
    (acts : ChainIn H Q a.answered (answersOf as))
    (next : b.answered = chainFrom H a.answered (answersOf as)) :
    Answering H Q dir (taken ++ rs) (done ++ as) b.answered := by
  obtain ⟨d, e, hd, he, _, _, book, same⟩ := settle
  obtain rfl := DirectoryAt.unique nb before start hd
  obtain rfl := DirectoryAt.unique nb after finish he
  rw [next]
  exact .batch prior rs as own acts book (next.symm.trans same)

/-- An unchanged answer chain cannot consume even one record addressed to
the directory. The starting chain need not be empty. -/
theorem DirectoryAnswers.no_omission {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    {dir pre post : Dg} {rs taken done : List Record} {a b : DirectoryView}
    (settle : DirectoryAnswers H Q dir pre post rs)
    (before : WholeAt H Q pre) (after : WholeAt H Q post)
    (start : DirectoryAt H Q dir pre a) (finish : DirectoryAt H Q dir post b)
    (prior : Answering H Q dir taken done a.answered)
    (same : b.answered = a.answered) {r : Record} (mem : r ∈ rs) (to : r.recipient = dir) : False := by
  have hist := settle.extend (as := []) nb before after start finish prior (by simp) trivial same
  have eq := answered_is_ordered nb hist
  rw [List.append_nil, addressed_append, ← answered_is_ordered nb prior] at eq
  have empty : [] = addressed dir rs := List.append_cancel_left ((List.append_nil done).trans eq)
  have hit := (mem_addressed (dir := dir)).2 ⟨mem, to⟩
  rw [← empty] at hit
  exact List.not_mem_nil hit

/-- What `directoryAtM` returns, over the wires' values. -/
def viewOf (l : List Dg) : DirectoryView := ⟨l.getD 0 Dg.zero, l.getD 1 Dg.zero, l.getD 2 Dg.zero, l.getD 3 Dg.zero, l.getD 4 Dg.zero, (l.getD 5 Dg.zero).b⟩

/-- Decode the six fields returned by the opening, at the entry's pointer.
Authentication still requires the path, frame, metadata and root checks. -/
def directoryViewAt (mem : Heap) (p : Word) : DirectoryView :=
  ⟨pairAt mem (p + 10#64), pairAt mem (p + 12#64), pairAt mem (p + 14#64),
    pairAt mem (p + 16#64), pairAt mem (p + 38#64), (mem (p + 36#64)).2⟩

section
variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool}

/-- The three cells re-read by the count check are those of the very
same authenticated header. -/
def EndpointAt (mem : Heap) (p : Word) (d : DirectoryView) : Prop :=
  d.mode = pairAt mem (p + 12#64) ∧ d.port = pairAt mem (p + 16#64) ∧
  d.answers = (mem (p + 36#64)).2

theorem pairsM_bwp : ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sponge CallOk V g gVal n es (pairsM p k) (fun o n' _ => n ≤ n' ∧ o.length = k ∧
      (∀ x ∈ o, x.Lt n') ∧ (gVal = true → ∀ i, i < k → ∀ z, (o.getD i z).v V = pairAt mem (V p.id + w64 (2*i))))
  | 0, _, _, _, _ => .pure fun _ _ _ =>
      ⟨Nat.le_refl _, rfl, fun _ h => absurd h List.not_mem_nil, fun _ i hi => by omega⟩
  | k + 1, p, n, es, hp => by
    unfold pairsM
    refine SemBWP.step (sv3a_readPair hp) ?_
    intro x _ _ _ ⟨_, hx, val⟩
    bstep q hq
    refine SemBWP.step (pairsM_bwp k (by wlt)) ?_
    intro l _ _ _ ⟨_, len, all, values⟩
    refine .pure fun _ _ _ => ⟨by omega, by simp [len], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx.mono (by omega)
      · exact all y hy
    · intro on i hi z
      cases i with
      | zero => simpa [w64] using val on
      | succ i =>
        rw [List.getD_cons_succ, values on i (by omega) z, hq, BitVec.add_assoc]
        rw [show 2 * (i + 1) = 2 + 2 * i by omega, MlDsaBook.w64_add] <;> rfl

set_option maxHeartbeats 2000000 in
theorem directoryAtM_cells (hs : IsComp H Q sponge) {r : Nat} (hr : r < 2 ^ 64) (dir : Dg)
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = r → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    {root : DW} {p zero : W .u64} {n : Nat} {es : ESt} (hroot : root.Lt n) (hp : p.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (directoryAtM r dir root p zero) (fun o n' _ => n ≤ n' ∧ o.length = 6 ∧ (∀ x ∈ o, x.Lt n') ∧
      DirectoryAt H Q dir (root.v V) (viewOf (o.map (DW.v V))) ∧
      (viewOf (o.map (DW.v V))) = directoryViewAt mem (V p.id)) := by
  unfold directoryAtM
  dsimp only
  refine SemBWP.step (pairsM_bwp 21 hp) ?_
  intro l n₁ _ _ ⟨le₁, len, all, values⟩
  have hx : ∀ i, (l.getD i ⟨zero, zero, zero, zero⟩).Lt n₁ := fun i => by
    by_cases h : i < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact all _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; show DW.Lt ⟨zero, zero, zero, zero⟩ n₁; exact ⟨by wlt, by wlt, by wlt, by wlt⟩
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have x0 := hx 0; have x1 := hx 1; have x2 := hx 2; have x3 := hx 3; have x4 := hx 4; have x5 := hx 5; have x6 := hx 6
  have x7 := hx 7; have x8 := hx 8; have x9 := hx 9; have x10 := hx 10; have x11 := hx 11; have x12 := hx 12; have x13 := hx 13
  have x14 := hx 14; have x15 := hx 15; have x16 := hx 16; have x17 := hx 17; have x18 := hx 18; have x19 := hx 19; have x20 := hx 20
  clear hx all
  (try dsimp only at x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)
  bfrag chainM_bwp hs _ (x := ⟨zero, zero, zero, zero⟩) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dall) with top e1
  bfrag chainM_bwp hs _ (x := ⟨zero, zero, zero, zero⟩) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dall) with whole e2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  bfrag chainM_bwp hs _ (x := ⟨zero, zero, zero, zero⟩) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dall) with m e4
  bfrag hashD_bwp hs (by dlt) (by dlt) with own e5
  bfrag chainM_bwp hs _ (x := ⟨zero, zero, zero, zero⟩) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dall) with state e6
  bstep d0 c0
  bstep d1 c1
  bstep d2 c2
  bstep d3 c3
  bfrag chainM_bwp hs _ (x := ⟨zero, zero, zero, zero⟩) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dall) with record e7
  refine SemBWP.step (hashD_bwp hs ⟨by wlt, by wlt, by wlt, by wlt⟩ ⟨by wlt, by wlt, by wlt, by wlt⟩) ?_
  intro place _ _ _ ⟨_, _, e8⟩
  have e8 := e8 rfl
  bstep q _q1
  bstep sb _q2
  bstep k k1
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact wires_lt (by dlt) _ hw
    · exact wires_lt (by dlt) _ hw
  intro o _ _ _ ⟨_, _, call, _⟩
  bfrag readD_bwp (by wlt) with acc e9
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e10⟩
  have e10 := e10 rfl
  have vd : DW.v V ⟨d0, d1, d2, d3⟩ = dir := Dg.ext c0 c1 c2 c3
  have call := lane _ (call rfl) rfl (by rw [k1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hr)
  dsimp only at call
  rw [h0] at call
  have put := opened_put call dir (by rw [show dgAt _ 0 = place.v V from rfl, e8.1, vz, vd])
  rw [show dgAt _ 4 = record.v V from rfl, ← e9, e10] at put
  simp only [List.map_cons, List.map_nil, vz, vd] at e1 e2 e4 e6 e7
  rw [e4.1] at e5
  rw [e5.1] at e6
  rw [e6.1] at e7
  rw [e1.1] at e2
  rw [e7.1] at put
  let z : DW := ⟨zero, zero, zero, zero⟩
  refine .pure fun _ _ _ => ⟨by omega, rfl, by dall, ?_, ?_⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1.2, e2.2, e3.symm.trans e2.1, e7.2, put, e5.2, e4.2, rfl, e6.2, rfl⟩
  · simp only [viewOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      directoryViewAt, DirectoryView.mk.injEq]
    exact ⟨values rfl 5 (by decide) z, values rfl 6 (by decide) z, values rfl 7 (by decide) z,
      values rfl 8 (by decide) z, values rfl 19 (by decide) z, congrArg Dg.b (values rfl 18 (by decide) z)⟩

theorem directoryAtM_bwp (hs : IsComp H Q sponge) {r : Nat} (hr : r < 2 ^ 64) (dir : Dg)
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = r → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    {root : DW} {p zero : W .u64} {n : Nat} {es : ESt} (hroot : root.Lt n) (hp : p.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (directoryAtM r dir root p zero) (fun o n' _ => n ≤ n' ∧ o.length = 6 ∧ (∀ x ∈ o, x.Lt n') ∧
      DirectoryAt H Q dir (root.v V) (viewOf (o.map (DW.v V))) ∧
      EndpointAt mem (V p.id) (viewOf (o.map (DW.v V)))) := by
  refine (directoryAtM_cells hs hr dir lane hroot hp hz h0).weaken ?_
  intro o _ _ _ ⟨le, len, lt, opened, cells⟩
  refine ⟨le, len, lt, opened, ?_⟩
  rw [cells]
  exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **What the comparison shows**, in any book that has the two lanes. -/
theorem directoryM_cells (hs : IsComp H Q sponge) {rO rA : Nat} (hO : rO < 2 ^ 64) (hA : rA < 2 ^ 64) {cell : Word}
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rO → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    (fold : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rA → answeredC H Q directoryKey mem c.arg0 c.arg1 c.carry c.ret)
    {names nrec rtape zero : W .u64} {pre post : DW} {n : Nat} {es : ESt} (h0 : V zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) :
    SemBWP mem sponge CallOk V g true n es (directoryM rO rA cell names nrec rtape zero pre post) (fun _ n' _ => n ≤ n' ∧
      DirectoryAnswers H Q directoryKey (pre.v V) (post.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id)) ∧
      DirectoryAt H Q directoryKey (pre.v V) (directoryViewAt mem (mem (V names.id + cell)).1) ∧
      DirectoryAt H Q directoryKey (post.v V) (directoryViewAt mem (mem (V names.id + cell)).2)) := by
  obtain ⟨_, _, _, _⟩ := hw
  obtain ⟨_, _⟩ := hd
  unfold directoryM
  dsimp only
  bstep h h1
  refine (bwp_consReadW (by wlt)).step ?_
  intro ⟨p, q⟩ _ _ _ ⟨_, hp, hq, hdr, _⟩
  dsimp only [W.toConsPtr] at hp hq hdr ⊢
  have hdr := hdr rfl
  rw [h1] at hdr
  refine SemBWP.step (directoryAtM_cells hs hO directoryKey lane (by dlt) (by wlt) (by wlt) h0) ?_
  intro a _ _ _ ⟨_, la, ba, da, ea⟩
  refine SemBWP.step (directoryAtM_cells hs hO directoryKey lane (by dlt) (by wlt) (by wlt) h0) ?_
  intro b _ _ _ ⟨_, lb, bb, db, eb⟩
  match a, la with
  | [a0, a1, a2, a3, a4, a5], _ =>
  match b, lb with
  | [b0, b1, b2, b3, b4, b5], _ =>
  have x0 := ba a0 (by simp); have x2 := ba a2 (by simp); have x4 := ba a4 (by simp)
  have y0 := bb b0 (by simp); have y2 := bb b2 (by simp); have y4 := bb b4 (by simp)
  (try dsimp only [List.getD_cons_zero, List.getD_cons_succ])
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  bstep k k1
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (by sv3a_lt)) ?_
  intro o _ _ _ ⟨_, _, call, _⟩
  bfrag readD_bwp (by wlt) with e e3
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, e4⟩
  have call := (fold _ (call rfl) rfl (by rw [k1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hA)).2
  have call : ChainIn H Q (a4.v V) (answersOf (addressed directoryKey (recordsAt mem (V nrec.id).toNat (V rtape.id)))) ∧
      recAt mem (V o.id) = chainFrom H (a4.v V) (answersOf (addressed directoryKey (recordsAt mem (V nrec.id).toNat (V rtape.id)))) := call
  rw [hdr.1] at ea
  rw [hdr.2] at eb
  refine ⟨by omega, ⟨_, _, da, db, e1 rfl, e2 rfl, call.1, ((e4 rfl).trans e3).trans call.2⟩, ?_⟩
  rw [← ea, ← eb]
  exact ⟨da, db⟩

theorem directoryM_endpoints (hs : IsComp H Q sponge) {rO rA : Nat} (hO : rO < 2 ^ 64) (hA : rA < 2 ^ 64) {cell : Word}
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rO → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    (fold : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rA → answeredC H Q directoryKey mem c.arg0 c.arg1 c.carry c.ret)
    {names nrec rtape zero : W .u64} {pre post : DW} {n : Nat} {es : ESt} (h0 : V zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) :
    SemBWP mem sponge CallOk V g true n es (directoryM rO rA cell names nrec rtape zero pre post) (fun _ n' _ => n ≤ n' ∧
      DirectoryAnswers H Q directoryKey (pre.v V) (post.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id)) ∧
      ∃ d e : DirectoryView, DirectoryAt H Q directoryKey (pre.v V) d ∧ DirectoryAt H Q directoryKey (post.v V) e ∧
        EndpointAt mem (mem (V names.id + cell)).1 d ∧ EndpointAt mem (mem (V names.id + cell)).2 e) := by
  refine (directoryM_cells hs hO hA lane fold h0 hw hd).weaken ?_
  intro _ _ _ _ ⟨le, ordered, left, right⟩
  exact ⟨le, ordered, _, _, left, right, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem directoryM_bwp (hs : IsComp H Q sponge) {rO rA : Nat} (hO : rO < 2 ^ 64) (hA : rA < 2 ^ 64) {cell : Word}
    (lane : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rO → openedC H Q mem c.arg0 c.arg1 c.carry c.ret)
    (fold : ∀ c, CallOk c → c.status = 0#64 → c.region.toNat = rA → answeredC H Q directoryKey mem c.arg0 c.arg1 c.carry c.ret)
    {names nrec rtape zero : W .u64} {pre post : DW} {n : Nat} {es : ESt} (h0 : V zero.id = 0#64) (hw : names.id < n ∧ nrec.id < n ∧ rtape.id < n ∧ zero.id < n)
    (hd : pre.Lt n ∧ post.Lt n) :
    SemBWP mem sponge CallOk V g true n es (directoryM rO rA cell names nrec rtape zero pre post) (fun _ n' _ => n ≤ n' ∧
      DirectoryAnswers H Q directoryKey (pre.v V) (post.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id))) := by
  refine (directoryM_endpoints hs hO hA lane fold h0 hw hd).weaken ?_
  exact fun _ _ _ _ result => ⟨result.1, result.2.1⟩

end

#assert_std_axioms WholeAt.of_state DirectoryAt.unique DirectoryAnswers.extend DirectoryAnswers.no_omission pairsM_bwp directoryAtM_cells directoryAtM_bwp directoryM_cells directoryM_endpoints directoryM_bwp

end PanZk.Zkvm.SolanaSquared.Book

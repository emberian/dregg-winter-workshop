import PanZk.WitnessedCall.CallBook
import PanZk.WitnessedCall.RecordContracts
import PanZk.WitnessedCall.Run

/-! # `PanZk.WitnessedCall.RunBook` — a run of witnessed calls as one `sem_vm` book

`runBookOver call entry anchors` is the book `call` (the book of one witnessed call, entry
`entry`) with two more regions after its own:

* `run_step` on `(p, n)`, carried `[acc]`: `n` calls remain, their call advices listed one a cell
  from cell `p`; `acc` points to the hash record of the accumulator. With `n ≠ 0` it calls
  `entry` on `((mem p).1, 0)`, hashes the accumulator with the four words of the hash record the
  call returned (one one-block sponge hash), and goes on at `(p + 1, n - 1)` with the new record.
  It returns the last accumulator's record.
* `run_root` on `(adv, n)`, the book's entry: cell `adv` holds the list's first cell, cells
  `adv + 1` and `adv + 2` the four words the accumulator starts from (the run's identifier). It
  pins row 0 of every region in `anchors` (the tables `call`'s entry certifies there; a call
  made under `run_step`'s guard cannot anchor them for the book), allocates the starting record
  and calls `run_step`.

The book's root mode is `arenaHashPtr`: its statement's settled root is the record `run_root`
returns, `foldRoots H g [r₀, …, rₙ₋₁]` of the identifier's words `g` and the roots `rᵢ` the `n`
calls returned, and `n` is the statement's `arg1`.

## What a status-0 run establishes

`root_satisfies`, `step_satisfies`: for every heap and every contract table, when the entry's
contract is `Call`, a status-0 run of `run_root` on `(adv, n)` has `n.toNat` roots such that
`Call` holds of the advice listed at each position with a returned record holding that root
(`CallsAt`), and returns a record holding `foldRoots` of them from the identifier's words
(`rootC`). `foldRoots_pins`: two folds of equally many four-word roots with one value have the
same start and the same roots, or two different eight-word inputs among those the folds hash
have one hash.

So one proof of this book says of each call what the call's own book says of it (`callBook`'s
`call_body`: both directions' records opened, the request checked against its layout, the response
read with its reveals, `CallSound.CallFacts`), with the calls' roots in order under one root.
`RunSound.runBook_sound` states it for the book's contract table under the relation
`trace_sound_real` exports, and `RunSound.run_sealed` turns it into the sealed-run relation. What
it leaves to the verifier, outside the proof: each call's root is the one of its signed statement,
records and template (as for one call), the statements are chained (`Run.Transcript.Chained`, a
check on the public statements), and a carry's two commitments are equal (`Run.CarryOk`, a check
on the public templates and reveals). -/

namespace PanZk.WitnessedCall.Run

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.RecordBook (Hash8 spongeOf callBook ridCall ridBody callTextIds callStreamIds)

set_option autoImplicit false

/-! ## 1. The regions -/

/-- `run_step` (region `sid`), calling the call entry `cid`. -/
def stepProg (sid cid : Nat) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc ← carryInW 0
  let more ← neZeroW n
  let ret ← withGuard more (do
    let cell ← consReadW p.toConsPtr
    let z ← constW 0#64
    let c ← constW (BitVec.ofNat 64 cid)
    let r ← callW c cell.1 z []
    let a ← hashReadW acc.toHashPtr
    let x ← hashReadW r.toHashPtr
    let h ← hash8W a.1 a.2.1 a.2.2.1 a.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2
    let acc' ← hashAllocW h.1 h.2.1 h.2.2.1 h.2.2.2
    let p1 ← addKW p 1#64
    let n1 ← subKW n 1#64
    let s ← constW (BitVec.ofNat 64 sid)
    callW s p1 n1 [acc'.fromHashPtr])
  muxW more ret acc

def stepSrc (sid cid : Nat) : SemSrc := SemM.regionC sid "run_step" 1 1 (stepProg sid cid)

/-- Pin row 0 of each region `t` at `(0, 0)` with the carried word `b`. -/
def anchorAll : List (Nat × BitVec 64) → SemM Unit
  | [] => pure ()
  | (t, b) :: rest => do
    let z ← constW 0#64
    let bw ← constW b
    let _ ← callRow0W t z z [bw]
    anchorAll rest

/-- `run_root` (region `rid`), calling `run_step` (`sid`). -/
def rootProg (sid : Nat) (anchors : List (Nat × BitVec 64)) : SemM (W .u64) := do
  anchorAll anchors
  let adv ← arg0W
  let n ← arg1W
  let c0 ← consReadW adv.toConsPtr
  let a1 ← addKW adv 1#64
  let c1 ← consReadW a1.toConsPtr
  let a2 ← addKW adv 2#64
  let c2 ← consReadW a2.toConsPtr
  let acc ← hashAllocW c1.1 c1.2 c2.1 c2.2
  let s ← constW (BitVec.ofNat 64 sid)
  callW s c0.1 n [acc.fromHashPtr]

def rootSrc (rid sid : Nat) (anchors : List (Nat × BitVec 64)) : SemSrc :=
  SemM.region rid "run_root" 1 (rootProg sid anchors)

/-- **The book of a run over the call book `call`** with entry `entry`: `call`'s regions, then
`run_step` and `run_root` (the entry of the run book, `runEntry call`). -/
def runBookOver (call : SemBook) (entry : Nat) (anchors : List (Nat × BitVec 64)) : SemBook :=
  { name := "witnessed_run", hashKind := call.hashKind, rootMode := .arenaHashPtr,
    srcs := call.srcs ++ [stepSrc call.srcs.length entry, rootSrc (call.srcs.length + 1) call.srcs.length anchors] }

/-- The run book's entry: `run_root`. -/
def runEntry (call : SemBook) : Nat := call.srcs.length + 1

/-- The rows `callBook`'s entry certifies: the string automaton's table at cell `0` and the
response automaton's at cell `4096`, each at its table region's row 0. A row-0 call must be the
region's first activation in a run of the book, so the run anchors them once and runs each call's
`call_body`, not its `call_root`. -/
def runAnchors : List (Nat × BitVec 64) :=
  [(callTextIds.table, 0#64), (callStreamIds.table2, PanZk.WitnessedCall.Resp.table2Base)]

/-- **The book of a run of witnessed calls** (`witnessed_run.sembook`): each call runs the call
book's `call_body`. -/
def runBook : SemBook := runBookOver callBook ridBody runAnchors

/-- Region ids are positions, and the entry is the last region. -/
theorem runBook_ids : runBook.srcs.map SemSrc.regionId = List.range 59 ∧ runEntry callBook = 58 := by
  decide +kernel

/-! ## 2. Contracts -/

/-- The four words of the hash record at `p`. -/
def recWords (mem : Heap) (p : BitVec 64) : List (BitVec 64) :=
  [(mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2]

/-- The accumulator after the roots `roots`: one sponge hash of the accumulator and each root,
in order. -/
def foldRoots (H : Hash8) (acc : List (BitVec 64)) (roots : List (List (BitVec 64))) : List (BitVec 64) :=
  roots.foldl (fun a r => H (a ++ r)) acc

/-- The call advices listed one a cell from `p` each have a status-0 run of the call entry
(contract `Call`, on the advice and `0`, nothing carried) whose returned record holds the root at
that position. -/
def CallsAt (Call : RegionContract) (mem : Heap) : BitVec 64 → List (List (BitVec 64)) → Prop
  | _, [] => True
  | p, r :: rest =>
    (∃ ret, Call mem (mem p).1 0#64 [] ret ∧ recWords mem ret = r) ∧ CallsAt Call mem (p + 1#64) rest

/-- `run_step`'s contract on `(p, n)` carried `[acc]`. -/
def stepC (H : Hash8) (Call : RegionContract) : RegionContract := fun mem p n cs ret =>
  ∃ roots : List (List (BitVec 64)), roots.length = n.toNat ∧ CallsAt Call mem p roots ∧
    recWords mem ret = foldRoots H (recWords mem (cs.getD 0 0#64)) roots

/-- The four words the accumulator starts from: cells `adv + 1` and `adv + 2`. -/
def startWords (mem : Heap) (adv : BitVec 64) : List (BitVec 64) :=
  [(mem (adv + 1#64)).1, (mem (adv + 1#64)).2, (mem (adv + 2#64)).1, (mem (adv + 2#64)).2]

/-- The rows each anchor `(t, b)` pins hold: region `t`'s contract on `(0, 0)` carried `[b]`, for
some returned word. -/
def AnchorsHold (C : Nat → RegionContract) (mem : Heap) (anchors : List (Nat × BitVec 64)) : Prop :=
  ∀ p ∈ anchors, ∃ ret, C p.1 mem 0#64 0#64 [p.2] ret

/-- Construct `CallsAt` from return pointers satisfying `Call` at consecutive heap cells from `p`. -/
theorem callsAt_of_rets (Call : RegionContract) (mem : Heap) :
    ∀ (p : BitVec 64) (rets : List (BitVec 64)),
      (∀ i, (hi : i < rets.length) → Call mem (mem (p + BitVec.ofNat 64 i)).1 0#64 [] rets[i]) →
      CallsAt Call mem p (rets.map (recWords mem))
  | _, [], _ => trivial
  | p, ret :: rest, h => by
    refine ⟨⟨ret, ?_, rfl⟩, callsAt_of_rets Call mem (p + 1#64) rest fun i hi => ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ _)
      simpa using h0
    · have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      rw [BitVec.add_assoc]
      have heq : (1#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_comm, ← BitVec.ofNat_add]
      rw [heq]
      exact h1

/-- Construct `AnchorsHold` from per-anchor return witnesses satisfying each anchor's region contract. -/
theorem anchorsHold_of_witnesses (C : Nat → RegionContract) (mem : Heap)
    (ws : List ((Nat × BitVec 64) × BitVec 64))
    (h : ∀ w ∈ ws, C w.1.1 mem 0#64 0#64 [w.1.2] w.2) :
    AnchorsHold C mem (ws.map Prod.fst) := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  exact ⟨w.2, h w hw⟩

/-- **`run_root`'s contract** on `(adv, n)`: what the anchors certify (`Anch`), and `n` roots, each
the root a status-0 run of the call entry returned on the advice listed at its position from cell
`(mem adv).1`, and the returned record holds their fold from the starting words. -/
def rootC (H : Hash8) (Call : RegionContract) (Anch : Heap → Prop) : RegionContract := fun mem adv n _ ret =>
  Anch mem ∧ ∃ roots : List (List (BitVec 64)), roots.length = n.toNat ∧ CallsAt Call mem (mem adv).1 roots ∧
    recWords mem ret = foldRoots H (startWords mem adv) roots

/-! ## 3. The regions satisfy their contracts -/

theorem ofNat_toNat_lt (k : Nat) (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **`run_step` satisfies `stepC`**, in any book whose table gives `sid` the contract
`stepC H (C cid)`: by induction through its own contract for the call it makes to itself. -/
theorem step_satisfies (book : SemBook) (H : Hash8) (C : BookContracts book) (sid cid : Nat)
    (hs : sid < 2 ^ 64) (hc : cid < 2 ^ 64) (hC : C sid = stepC H (C cid)) :
    RegionSatisfiesContract book (spongeOf H) C (stepSrc sid cid) := by
  unfold stepSrc
  refine regionSatisfiesContract_of_bwp book (spongeOf H) C sid "run_step" 1 1 (stepProg sid cid) ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨acc, rfl⟩ : ∃ acc, cs = [acc] := by
    match cs, hcs with
    | [a], _ => exact ⟨a, rfl⟩
  have h2 : V 2 = acc := hvc 0 (by decide)
  simp only [stepProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind]
  refine (SemBWP.of_semWP (wp_neZeroW (a := (⟨1⟩ : W .u64)) (by show 1 < 3 + 1; omega))).step ?_
  intro more n1 _ _ ⟨hn1, hmore, _, hmv⟩
  refine bwp_withGuard_bind (by omega) (fun g' n2 es2 hn2 hg' => ?_)
  refine (bwp_consReadW (p := (⟨0⟩ : W .u64).toConsPtr) (by show 0 < n2; omega)).step ?_
  intro cell n3 _ _ ⟨hn3, hc1, hc2, hcT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n4 _ _ ⟨hn4, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c n5 _ _ ⟨hn5, hcid, _, hcv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by intro w hw; simp at hw)).step ?_
  intro r n6 _ _ ⟨hn6, hr, hrT, _⟩
  refine (bwp_hashReadW (p := (⟨2⟩ : W .u64).toHashPtr) (by show 2 < n6; omega)).step ?_
  intro a n7 _ _ ⟨hn7, ha0, ha1, ha2, ha3, haT, _⟩
  refine (bwp_hashReadW (p := r.toHashPtr) (by show r.id < n7; omega)).step ?_
  intro x n8 _ _ ⟨hn8, hx0, hx1, hx2, hx3, hxT, _⟩
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro h n9 _ _ ⟨hn9, hh0, hh1, hh2, hh3, hhT⟩
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro acc' n10 _ _ ⟨hn10, hacc', haccT, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨0⟩ : W .u64)) (by show 0 < n10; omega))).step ?_
  intro p1 n11 _ _ ⟨hn11, hp1, _, hp1v⟩
  refine (SemBWP.of_semWP (wp_subKW (a := (⟨1⟩ : W .u64)) (by show 1 < n11; omega))).step ?_
  intro n1w n12 _ _ ⟨hn12, hn1w, _, hn1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro s n13 _ _ ⟨hn13, hsid, _, hsv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    show acc'.id < n13
    omega)).weaken ?_
  intro ret n14 _ _ ⟨hn14, hret, hretT, hretF⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by show 2 < n14; omega))).weaken ?_
  intro out n15 _ _ ⟨_, _, _, hout⟩
  rw [hC]
  show ∃ roots : List (List (BitVec 64)), roots.length = a1.toNat ∧ CallsAt (C cid) mem a0 roots ∧
    recWords mem (V out.id) = foldRoots H (recWords mem acc) roots
  have hV1 : V 1 = a1 := h1
  have hV0 : V 0 = a0 := h0
  by_cases hz0 : a1 = 0#64
  · -- no call remains: the accumulator is returned
    have hbit : (V more.id).getLsbD 0 = false := by
      rw [hmv]; show (maskOf (decide (V 1 ≠ 0#64))).getLsbD 0 = false
      rw [hV1, hz0]; rfl
    rw [hbit, ite_eq_right (by decide)] at hout
    refine ⟨[], by rw [hz0]; rfl, trivial, ?_⟩
    rw [show V out.id = acc from hout.trans h2]
    rfl
  · have hbit : (V more.id).getLsbD 0 = true := by
      rw [hmv]; show (maskOf (decide (V 1 ≠ 0#64))).getLsbD 0 = true
      rw [hV1]; simp [hz0, maskOf]
    have hg : (true && (V more.id).getLsbD 0) = true := by rw [hbit]; rfl
    rw [hbit, ite_eq_left rfl] at hout
    have hP1 : V p1.id = a0 + 1#64 := by rw [← hV0]; exact hp1v
    have hN1 : V n1w.id = a1 - 1#64 := by rw [← hV1]; exact hn1v
    -- the call made
    have hcall := (hrT hg) rfl
    obtain ⟨hcell1, _⟩ := hcT hg
    have hcall' : C cid mem (mem a0).1 0#64 [] (V r.id) := by
      have e : (V c.id).toNat = cid := by rw [hcv]; exact ofNat_toNat_lt cid hc
      simp only [e, List.map_nil] at hcall
      rw [hcell1, hzv] at hcall
      rw [← hV0]
      exact hcall
    -- the accumulator's and the root's words, and the new record
    obtain ⟨hA0, hA1, hA2, hA3⟩ := haT hg
    obtain ⟨hX0, hX1, hX2, hX3⟩ := hxT hg
    have hsp := hhT hg
    obtain ⟨hM0, hM1⟩ := haccT hg
    have hnew : recWords mem (V acc'.id) = H (recWords mem acc ++ recWords mem (V r.id)) := by
      have hsp' : [V h.1.id, V h.2.1.id, V h.2.2.1.id, V h.2.2.2.id] =
          H [V a.1.id, V a.2.1.id, V a.2.2.1.id, V a.2.2.2.id, V x.1.id, V x.2.1.id, V x.2.2.1.id, V x.2.2.2.id] := by
        simpa [spongeOf] using hsp
      show [(mem (V acc'.id)).1, (mem (V acc'.id)).2, (mem (V acc'.id ^^^ 1#64)).1, (mem (V acc'.id ^^^ 1#64)).2] = _
      rw [hM0, hM1]
      show [V h.1.id, V h.2.1.id, V h.2.2.1.id, V h.2.2.2.id] = _
      rw [hsp', hA0, hA1, hA2, hA3, hX0, hX1, hX2, hX3]
      show _ = H (recWords mem acc ++ recWords mem (V r.id))
      rw [← h2]
      rfl
    -- the rest of the list, by the region's own contract
    have hrest := (hretT hg) rfl
    have es : (V s.id).toNat = sid := by rw [hsv]; exact ofNat_toNat_lt sid hs
    simp only [es, List.map_cons, List.map_nil] at hrest
    rw [hC] at hrest
    obtain ⟨roots, hlen, hcalls, hfold⟩ := hrest
    have hne : 1 ≤ a1.toNat := by
      apply Nat.pos_of_ne_zero
      intro h0'
      exact hz0 (BitVec.eq_of_toNat_eq (by rw [h0']; rfl))
    refine ⟨recWords mem (V r.id) :: roots, ?_, ⟨⟨V r.id, hcall', rfl⟩, ?_⟩, ?_⟩
    · rw [List.length_cons, hlen, hN1, PanZk.WitnessedCall.Text.toNat_sub_one _ hne]
      omega
    · rw [hP1] at hcalls
      exact hcalls
    · rw [hout, hfold]
      show foldRoots H (recWords mem (V acc'.id)) roots = foldRoots H (H (recWords mem acc ++ recWords mem (V r.id))) roots
      rw [hnew]

/-- The anchors' pins: on an enabled path, each anchor's row-0 call satisfied its region's
contract. -/
theorem bwp_anchorAll {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} :
    ∀ (ts : List (Nat × BitVec 64)) {g : W .mask} {n : Nat} {es : ESt}, (∀ p ∈ ts, p.1 < 2 ^ 64) →
      SemBWP mem sponge (ContractCallOk C mem) V g true n es (anchorAll ts) (fun _ _ _ => AnchorsHold C mem ts)
  | [], _, _, _, _ => by
    simp only [anchorAll]
    exact SemBWP.pure (fun _ _ _ => fun p hp => absurd hp (List.not_mem_nil))
  | (t, b) :: rest, g, n, es, hts => by
    simp only [anchorAll]
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro z n1 _ _ ⟨hn1, hz, _, hzv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro bw n2 _ _ ⟨hn2, hbw, _, hbwv⟩
    refine (bwp_callRow0W (by omega) (by omega) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      omega)).step ?_
    intro r n3 _ _ ⟨_, _, hT, _⟩
    refine (bwp_anchorAll rest (fun p hp => hts p (List.mem_cons_of_mem _ hp))).weaken ?_
    intro _ _ _ _ hrest p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have h := (hT rfl) rfl
      have ht : (BitVec.ofNat 64 t).toNat = t := ofNat_toNat_lt t (hts _ List.mem_cons_self)
      simp only [ht, List.map_cons, List.map_nil, hzv, hbwv] at h
      exact ⟨_, h⟩
    · exact hrest p hp

/-- **`run_root` satisfies `rootC`**, in any book whose table gives `sid` the contract
`stepC H Call` and `rid` the contract `rootC H Call Anch`, where the anchors' contracts give
`Anch`. -/
theorem root_satisfies (book : SemBook) (H : Hash8) (C : BookContracts book) (Call : RegionContract)
    (Anch : Heap → Prop) (rid sid : Nat) (anchors : List (Nat × BitVec 64)) (hs : sid < 2 ^ 64)
    (hts : ∀ p ∈ anchors, p.1 < 2 ^ 64) (hA : ∀ mem, AnchorsHold C mem anchors → Anch mem)
    (hCs : C sid = stepC H Call) (hCr : C rid = rootC H Call Anch) :
    RegionSatisfiesContract book (spongeOf H) C (rootSrc rid sid anchors) := by
  unfold rootSrc
  refine regionSatisfiesContract_of_bwp0 book (spongeOf H) C rid "run_root" 1 (rootProg sid anchors) ?_
  intro mem a0 a1 V es₁ h0 h1
  simp only [rootProg, arg0W, arg1W]
  refine (bwp_anchorAll anchors hts).step ?_
  intro _ m0 _ hm0 hanc
  rw [sem_pure_bind, sem_pure_bind]
  refine (bwp_consReadW (p := (⟨0⟩ : W .u64).toConsPtr) (by show 0 < m0; omega)).step ?_
  intro c0 n1 _ _ ⟨hn1, hc01, hc02, hc0T, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨0⟩ : W .u64)) (by show 0 < n1; omega))).step ?_
  intro p1 n2 _ _ ⟨hn2, hp1, _, hp1v⟩
  refine (bwp_consReadW (p := p1.toConsPtr) (by show p1.id < n2; omega)).step ?_
  intro c1 n3 _ _ ⟨hn3, hc11, hc12, hc1T, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨0⟩ : W .u64)) (by show 0 < n3; omega))).step ?_
  intro p2 n4 _ _ ⟨hn4, hp2, _, hp2v⟩
  refine (bwp_consReadW (p := p2.toConsPtr) (by show p2.id < n4; omega)).step ?_
  intro c2 n5 _ _ ⟨hn5, hc21, hc22, hc2T, _⟩
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro acc n6 _ _ ⟨hn6, hacc, haccT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro s n7 _ _ ⟨hn7, hsid, _, hsv⟩
  refine (bwp_callW (by omega) (by omega) (by show 1 < n7; omega) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    show acc.id < n7
    omega)).weaken ?_
  intro ret n8 _ _ ⟨_, _, hretT, _⟩
  rw [hCr]
  refine ⟨hA mem hanc, ?_⟩
  show ∃ roots : List (List (BitVec 64)), roots.length = a1.toNat ∧ CallsAt Call mem (mem a0).1 roots ∧
    recWords mem (V ret.id) = foldRoots H (startWords mem a0) roots
  have hV0 : V 0 = a0 := h0
  have hV1 : V 1 = a1 := h1
  have hrest := (hretT rfl) rfl
  have es : (V s.id).toNat = sid := by rw [hsv]; exact ofNat_toNat_lt sid hs
  simp only [es, List.map_cons, List.map_nil] at hrest
  rw [hCs] at hrest
  obtain ⟨roots, hlen, hcalls, hfold⟩ := hrest
  obtain ⟨hl, _⟩ := hc0T rfl
  obtain ⟨hg0, hg1⟩ := hc1T rfl
  obtain ⟨hg2, hg3⟩ := hc2T rfl
  obtain ⟨hM0, hM1⟩ := haccT rfl
  have hl' : V c0.1.id = (mem a0).1 := by rw [← hV0]; exact hl
  have hP1 : V p1.toConsPtr.id = a0 + 1#64 := by rw [← hV0]; exact hp1v
  have hP2 : V p2.toConsPtr.id = a0 + 2#64 := by rw [← hV0]; exact hp2v
  refine ⟨roots, by rw [hlen, hV1], ?_, ?_⟩
  · rw [hl'] at hcalls
    exact hcalls
  · rw [hfold]
    congr 1
    show [(mem (V acc.id)).1, (mem (V acc.id)).2, (mem (V acc.id ^^^ 1#64)).1, (mem (V acc.id ^^^ 1#64)).2] = _
    rw [hM0, hM1]
    show [V c1.1.id, V c1.2.id, V c2.1.id, V c2.2.id] = _
    rw [hg0, hg1, hg2, hg3, hP1, hP2]
    rfl

/-! ## 4. The root fixes the roots -/

theorem foldRoots_concat (H : Hash8) (a : List (BitVec 64)) (rs : List (List (BitVec 64))) (r : List (BitVec 64)) :
    foldRoots H a (rs ++ [r]) = H (foldRoots H a rs ++ r) := by
  simp [foldRoots, List.foldl_append]

/-- An input the fold of `rs` from `a` hashes: the accumulator before a root, then that root. -/
def FoldHashed (H : Hash8) (a : List (BitVec 64)) (rs : List (List (BitVec 64))) (x : List (BitVec 64)) : Prop :=
  ∃ pre r post, rs = pre ++ r :: post ∧ x = foldRoots H a pre ++ r

private theorem list_split_at {α : Type} :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), l = l.take i ++ l[i] :: l.drop (i + 1)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_split_at xs i (Nat.lt_of_succ_lt_succ hi))

/-- The `i`-th input hashed by `foldRoots H a rs` satisfies `FoldHashed`. -/
theorem foldHashed_at (H : Hash8) (a : List (BitVec 64)) (rs : List (List (BitVec 64)))
    (i : Nat) (hi : i < rs.length) :
    FoldHashed H a rs (foldRoots H a (rs.take i) ++ rs[i]) :=
  ⟨rs.take i, rs[i], rs.drop (i + 1), list_split_at rs i hi, rfl⟩

private theorem pins_rev (H : Hash8) (a a' : List (BitVec 64)) :
    ∀ (L L' : List (List (BitVec 64))), (∀ r ∈ L, r.length = 4) → (∀ r ∈ L', r.length = 4) →
      L.length = L'.length → foldRoots H a L.reverse = foldRoots H a' L'.reverse →
      (a = a' ∧ L = L') ∨
        ∃ x y, FoldHashed H a L.reverse x ∧ FoldHashed H a' L'.reverse y ∧ x ≠ y ∧ H x = H y
  | [], [], _, _, _, h => Or.inl ⟨h, rfl⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | r :: L, r' :: L', hr, hr', hl, h => by
    rw [List.reverse_cons, List.reverse_cons, foldRoots_concat, foldRoots_concat] at h
    by_cases he : foldRoots H a L.reverse ++ r = foldRoots H a' L'.reverse ++ r'
    · obtain ⟨hacc, hrr⟩ :=
        List.append_inj' he ((hr r List.mem_cons_self).trans (hr' r' List.mem_cons_self).symm)
      rcases pins_rev H a a' L L' (fun x hx => hr x (List.mem_cons_of_mem _ hx))
        (fun x hx => hr' x (List.mem_cons_of_mem _ hx)) (by simpa using hl) hacc with
        ⟨ha, hL⟩ | ⟨x, y, ⟨pre, r0, post, hp, hx⟩, ⟨pre', r0', post', hp', hy⟩, hne, hxy⟩
      · exact Or.inl ⟨ha, by rw [hrr, hL]⟩
      · refine Or.inr ⟨x, y, ⟨pre, r0, post ++ [r], ?_, hx⟩, ⟨pre', r0', post' ++ [r'], ?_, hy⟩, hne, hxy⟩
        · rw [List.reverse_cons, hp]; simp
        · rw [List.reverse_cons, hp']; simp
    · refine Or.inr ⟨_, _, ⟨L.reverse, r, [], ?_, rfl⟩, ⟨L'.reverse, r', [], ?_, rfl⟩, he, h⟩
      · rw [List.reverse_cons]
      · rw [List.reverse_cons]

/-- **One root, one list of call roots.** Two folds of equally many four-word roots with one
value start from the same words and fold the same roots in the same order, or two different
inputs among those the two folds hash (`FoldHashed`: an accumulator and the next root) have one
hash under `H`. With the statement's `arg1` fixing the number of calls, the settled root of a
run fixes the run's identifier words and every call's root. -/
theorem foldRoots_pins (H : Hash8) (a a' : List (BitVec 64)) (rs rs' : List (List (BitVec 64)))
    (hr : ∀ r ∈ rs, r.length = 4) (hr' : ∀ r ∈ rs', r.length = 4) (hl : rs.length = rs'.length)
    (h : foldRoots H a rs = foldRoots H a' rs') :
    (a = a' ∧ rs = rs') ∨ ∃ x y, FoldHashed H a rs x ∧ FoldHashed H a' rs' y ∧ x ≠ y ∧ H x = H y := by
  have key := pins_rev H a a' rs.reverse rs'.reverse (fun r h => hr r (List.mem_reverse.mp h))
    (fun r h => hr' r (List.mem_reverse.mp h)) (by rw [List.length_reverse, List.length_reverse]; exact hl)
    (by rw [List.reverse_reverse, List.reverse_reverse]; exact h)
  rw [List.reverse_reverse, List.reverse_reverse] at key
  rcases key with ⟨ha, hL⟩ | hc
  · exact Or.inl ⟨ha, List.reverse_inj.mp hL⟩
  · exact Or.inr hc

/-- The roots `CallsAt` lists are four words each. -/
theorem callsAt_length (Call : RegionContract) (mem : Heap) : ∀ (p : BitVec 64) (roots : List (List (BitVec 64))),
    CallsAt Call mem p roots → ∀ r ∈ roots, r.length = 4
  | _, [], _, r, hr => by simp at hr
  | p, r0 :: rest, h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨⟨_, _, he⟩, _⟩ := h
      rw [← he]; rfl
    · exact callsAt_length Call mem (p + 1#64) rest h.2 r hr

/-! ## 5. The book -/

theorem callBook_length : callBook.srcs.length = 57 := by decide +kernel

/-- Write `witnessed_run.sembook` into `outDir` once the whole book passes `checkBookAnchors` and
`row0Once` at its entry, and print each region's size. -/
def emitRunBook (outDir : String) : IO Unit := do
  unless checkBookAnchors runBook (runEntry callBook) && row0Once runBook (runEntry callBook) do
    throw (IO.userError "witnessed_run: checkBookAnchors or row0Once fails at run_root")
  IO.FS.createDirAll outDir
  let bytes := encodeSemBook runBook
  IO.FS.writeBinFile s!"{outDir}/witnessed_run.sembook" bytes
  IO.println s!"SEMBOOK {outDir}/witnessed_run.sembook (regions={runBook.regions.length}, entry={runEntry callBook}, bytes={bytes.size})"
  for r in runBook.regions.drop callBook.srcs.length do
    IO.println s!"  region {r.src.name}: words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"

end PanZk.WitnessedCall.Run

#assert_std_axioms PanZk.WitnessedCall.Run.step_satisfies PanZk.WitnessedCall.Run.root_satisfies
  PanZk.WitnessedCall.Run.foldRoots_pins
  PanZk.WitnessedCall.Run.callsAt_of_rets PanZk.WitnessedCall.Run.anchorsHold_of_witnesses
  PanZk.WitnessedCall.Run.foldHashed_at

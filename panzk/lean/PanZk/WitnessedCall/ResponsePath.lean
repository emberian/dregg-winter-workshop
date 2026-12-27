import PanZk.WitnessedCall.ResponseReveal

/-! # `PanZk.WitnessedCall.ResponsePath` — following a path the prover's arena holds

The reveals of a JSON-document response are at paths a call template declares when the call is
made, so a path is data in the arena, not a constant of the book. These regions walk a checked
parse tree (`ResponseTree.Tree`) along such a path (`PathAt`): object keys are compared with the
document's keys at run time, array elements are counted.

* A path is a list of cells: `(tag, next)` then `(a, b)` then `(advice list, 0)`. Tag `0` ends the
  path; tag `1` is the key whose escaped bytes are the `b` bytes of the path stream `ps` from `a`;
  tag `2` is the element whose index is `a`.
* `json_nth` on `(list cell, i)`, carried `[bb]`: the node of element `i` of an array (`nthC`).
* `json_key` on `(member cell, path cell)`, carried `[bb, ps, adv]`: the node of the first member
  whose key is the path cell's (`keyDynC`). The advice list `adv` (cells `(d, next)`, one a member
  passed) says of each member: `d = 0`, its key is the path's (the lengths agree and `copy_run`
  checks the bytes equal); `d = j + 1`, it is not (the lengths differ, or byte `j` of the two keys
  differs).
* `json_path` on `(node, path cell)`, carried `[bb, ps]`: the node the path leads to from the node
  (`pathC`), by `json_key` for a key and `json_nth` for an index. -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## 1. Paths in the arena -/

/-- The path cell `p` holds `path`, its keys' escaped bytes in the path stream `ps`. -/
def PathAt (mem : Heap) (ps : BitVec 64) : BitVec 64 → List PathSeg → Prop
  | p, [] => (mem p).1 = 0#64
  | p, .key k :: rest => (mem p).1 = 1#64 ∧
      streamBytes mem ps (mem (p + 1#64)).1.toNat (mem (p + 1#64)).2.toNat = esc k ∧ PathAt mem ps (mem p).2 rest
  | p, .idx i :: rest => (mem p).1 = 2#64 ∧ (mem (p + 1#64)).1.toNat = i ∧ PathAt mem ps (mem p).2 rest

/-- A path whose keys' escaped forms are bytes and whose indices fit a word: what a path the arena
holds is, and what a verifier checks of a public one. -/
def PathOk : List PathSeg → Prop
  | [] => True
  | .key k :: rest => ByteRange (esc k) ∧ PathOk rest
  | .idx i :: rest => i < 2 ^ 64 ∧ PathOk rest

theorem pathOk_of_pathAt (mem : Heap) (ps : BitVec 64) : ∀ (path : List PathSeg) (p : BitVec 64),
    PathAt mem ps p path → PathOk path
  | [], _, _ => trivial
  | .key k :: rest, p, ⟨_, hk, hr⟩ => ⟨hk ▸ streamBytes_byteRange _ _ _ _, pathOk_of_pathAt mem ps rest _ hr⟩
  | .idx i :: rest, p, ⟨_, hi, hr⟩ => ⟨hi ▸ BitVec.isLt _, pathOk_of_pathAt mem ps rest _ hr⟩

/-- Executable heap-layout check for `PathAt`. -/
def checkPathAt (mem : Heap) (ps : BitVec 64) : BitVec 64 → List PathSeg → Bool
  | p, [] => decide ((mem p).1 = 0#64)
  | p, .key k :: rest =>
    decide ((mem p).1 = 1#64) &&
    decide (streamBytes mem ps (mem (p + 1#64)).1.toNat (mem (p + 1#64)).2.toNat = esc k) &&
    checkPathAt mem ps (mem p).2 rest
  | p, .idx i :: rest =>
    decide ((mem p).1 = 2#64) &&
    decide ((mem (p + 1#64)).1.toNat = i) &&
    checkPathAt mem ps (mem p).2 rest

theorem checkPathAt_ok (mem : Heap) (ps : BitVec 64) :
    ∀ (path : List PathSeg) (p : BitVec 64), checkPathAt mem ps p path = true → PathAt mem ps p path
  | [], p, h => by unfold PathAt; exact of_decide_eq_true h
  | .key k :: rest, p, h => by
    simp only [checkPathAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, checkPathAt_ok mem ps rest _ h.2⟩
  | .idx i :: rest, p, h => by
    simp only [checkPathAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, checkPathAt_ok mem ps rest _ h.2⟩

/-- Executable check for `PathOk`. -/
def checkPathOk : List PathSeg → Bool
  | [] => true
  | .key k :: rest => (esc k).all (fun b => decide (b < 256)) && checkPathOk rest
  | .idx i :: rest => decide (i < 2 ^ 64) && checkPathOk rest

theorem checkPathOk_ok : ∀ {path : List PathSeg}, checkPathOk path = true → PathOk path
  | [], _ => trivial
  | .key k :: rest, h => by
    simp only [checkPathOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨fun b hb => h.1 b hb, checkPathOk_ok h.2⟩
  | .idx i :: rest, h => by
    simp only [checkPathOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, checkPathOk_ok h.2⟩

theorem pathOk_of_checkPathAt (mem : Heap) (ps : BitVec 64) (path : List PathSeg) (p : BitVec 64)
    (h : checkPathAt mem ps p path = true) : PathOk path :=
  pathOk_of_pathAt mem ps path p (checkPathAt_ok mem ps path p h)

theorem ofNat_kind_ne (v : JVal) (k : Nat) (hk : k < 7) (h : kindOf v ≠ k) :
    BitVec.ofNat 64 (kindOf v) ≠ BitVec.ofNat 64 k := by
  intro e
  have e' := congrArg BitVec.toNat e
  rw [toNat_ofNat_lt _ (by have := kindOf_le v; omega), toNat_ofNat_lt _ (by omega)] at e'
  exact h e'

/-- A node of kind `6` holds an object, its members at the node's child. -/
theorem tree_obj (mem : Heap) (bb : BitVec 64) (v : JVal) (t : BitVec 64) (hv : Tree mem bb v t)
    (hk : (mem (t + 1#64)).1 = 6#64) : ∃ ms, v = .obj ms ∧ OTree mem bb ms (mem (t + 1#64)).2 := by
  obtain ⟨c, s, e, hm, hm1, _, _, _⟩ := tree_ser mem _ v _ hv
  by_cases hobj : kindOf v = 6
  · obtain ⟨ms, rfl⟩ := (kindOf_obj v).mp hobj
    unfold Tree at hv
    obtain ⟨c', hext, hot⟩ := hv
    obtain ⟨_, _, _, hm1', _⟩ := hext
    refine ⟨ms, rfl, ?_⟩
    rw [hm1']; exact hot
  · exfalso
    rw [hm1] at hk
    exact ofNat_kind_ne v 6 (by decide) hobj (by simpa using hk)

theorem kindOf_arr (v : JVal) : kindOf v = 5 ↔ ∃ xs, v = .arr xs := by
  cases v with
  | bool b => cases b <;> simp [kindOf]
  | null => simp [kindOf]
  | num l => simp [kindOf]
  | str s => simp [kindOf]
  | arr xs => simp [kindOf]
  | obj ms => simp [kindOf]

/-- A node of kind `5` holds an array, its elements at the node's child. -/
theorem tree_arr (mem : Heap) (bb : BitVec 64) (v : JVal) (t : BitVec 64) (hv : Tree mem bb v t)
    (hk : (mem (t + 1#64)).1 = 5#64) : ∃ xs, v = .arr xs ∧ LTree mem bb xs (mem (t + 1#64)).2 := by
  obtain ⟨c, s, e, hm, hm1, _, _, _⟩ := tree_ser mem _ v _ hv
  by_cases harr : kindOf v = 5
  · obtain ⟨xs, rfl⟩ := (kindOf_arr v).mp harr
    unfold Tree at hv
    obtain ⟨c', hext, hlt⟩ := hv
    obtain ⟨_, _, _, hm1', _⟩ := hext
    refine ⟨xs, rfl, ?_⟩
    rw [hm1']; exact hlt
  · exfalso
    rw [hm1] at hk
    exact ofNat_kind_ne v 5 (by decide) harr (by simpa using hk)

theorem streamBytes_ne_of_byte (mem : Heap) (sa sc : BitVec 64) (pa pb n j : Nat) (hj : j < n)
    (h : streamByte mem sa (pa + j) ≠ streamByte mem sc (pb + j)) :
    streamBytes mem sa pa n ≠ streamBytes mem sc pb n := by
  intro e
  have e' := congrArg (fun l => l[j]?) e
  simp only [streamBytes, List.getElem?_map, List.getElem?_range hj, Option.map_some] at e'
  exact h (Option.some.inj e')

/-! ## 2. `json_nth` -/

def nthProg (id : Nat) : SemM (W .u64) := do
  let c ← arg0W
  let i ← arg1W
  let bb ← carryInW 0
  let cell ← consReadW c.toConsPtr
  let nz ← neZeroW cell.1
  requireW nz
  let last ← isZeroW i
  let more ← notW last
  let i1 ← subKW i 1#64
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard more (callW sid cell.2 i1 [bb])
  muxW last cell.1 r

def nthSrc (id : Nat) : SemSrc := SemM.regionC id "json_nth" 1 1 (nthProg id)

/-- `json_nth` on `(c, i)`, carried `[bb]`: the node of element `i` of the elements at `c`. -/
def nthC : RegionContract
  | mem, c, i, [bb], ret => ∀ xs, LTree mem bb xs c → ∃ v, xs.get? i.toNat = some v ∧ Tree mem bb v ret
  | _, _, _, _, _ => True

theorem nth_satisfies (book : SemBook) (id : Nat) (hid : id < 2 ^ 64) (C : BookContracts book)
    (hC : C id = nthC) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (nthSrc id) := by
  refine region1 book sponge C id "json_nth" (nthProg id) ?_
  intro mem a0 a1 bb V es h0 h1 h2
  simp only [nthProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro cell n1 _ _ ⟨hn1, hc0, hc1, hcT, _⟩
  obtain ⟨hc0v, hc1v⟩ := hcT rfl
  change V cell.1.id = (mem (V 0)).1 at hc0v
  change V cell.2.id = (mem (V 0)).2 at hc1v
  rw [h0] at hc0v hc1v
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro nz n2 _ _ ⟨hn2, hnz, _, hnzv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hreq⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by first | omega | (dsimp only; omega)))).step ?_
  intro last n4 _ _ ⟨hn4, hlast, _, hlastv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro more n5 _ _ ⟨hn5, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_subKW (by first | omega | (dsimp only; omega)))).step ?_
  intro i1 n6 _ _ ⟨hn6, hi1, _, hi1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n7 _ _ ⟨hn7, hsid, _, hsidv⟩
  refine bwp_guardCall (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; dsimp only; omega) ?_
  intro r n8 _ hn8 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by first | omega | (dsimp only; omega)) (by omega))).weaken ?_
  intro ret n9 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro xs hxs
  simp only [h1] at hlastv hi1v
  have hnzb := hreq rfl
  rw [hnzv, maskOf_getLsbD_zero, hc0v] at hnzb
  have hnz0 : (mem a0).1 ≠ 0#64 := by simpa using hnzb
  cases xs with
  | nil => exact absurd hxs hnz0
  | cons v rest =>
    obtain ⟨_, hvt, hrest⟩ := hxs
    rw [hretv]
    by_cases hi : a1 = 0#64
    · rw [iteT (by rw [hlastv, maskOf_getLsbD_zero]; simpa using hi), hc0v, hi]
      exact ⟨v, rfl, hvt⟩
    · have hlb : (V last.id).getLsbD 0 = false := by rw [hlastv, maskOf_getLsbD_zero]; simpa using hi
      have hmb : (V more.id).getLsbD 0 = true := by rw [hmorev, not_bit, hlb]; rfl
      rw [iteF (by rw [hlb]; decide)]
      have hc := hrT hmb
      simp only [hsidv, toNat_ofNat_lt _ hid, hC, nthC, List.map_cons, List.map_nil, h2, hc1v, hi1v] at hc
      obtain ⟨w, hw, hwt⟩ := hc rest hrest
      refine ⟨w, ?_, hwt⟩
      obtain ⟨m, hm⟩ : ∃ m, a1.toNat = m + 1 := ⟨a1.toNat - 1, by
        have : a1.toNat ≠ 0 := fun h0 => hi (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
        omega⟩
      rw [toNat_sub_one a1 hi, hm, Nat.add_sub_cancel] at hw
      rw [hm]; exact hw

/-! ## 3. `json_key` -/

def keyDynProg (copyId id : Nat) : SemM (W .u64) := do
  let c ← arg0W
  let seg ← arg1W
  let bb ← carryInW 0
  let ps ← carryInW 1
  let adv ← carryInW 2
  let cell ← consReadW c.toConsPtr
  let c1 ← addKW c 1#64
  let key ← consReadW c1.toConsPtr
  let s1 ← addKW seg 1#64
  let sk ← consReadW s1.toConsPtr
  let d ← consReadW adv.toConsPtr
  let l ← constW limit
  requireLtW key.1 l
  requireLtW key.2 l
  requireLtW sk.1 l
  requireLtW sk.2 l
  let nz ← neZeroW cell.1
  requireW nz
  let hit ← isZeroW d.1
  let lenEq ← eqW key.2 sk.2
  let nh ← notW hit
  let okLen ← orW nh lenEq
  requireW okLen
  let cid ← constW (BitVec.ofNat 64 copyId)
  let _ ← withGuard hit (callW cid key.1 sk.1 [bb, ps, key.2])
  -- On a hit `d = 0` and `j` is `0`, not `2 ^ 64 - 1`: the two byte reads stay at the keys' starts.
  let j1 ← subKW d.1 1#64
  let j ← muxW hit d.1 j1
  let jlt ← ltW j key.2
  let pa ← addW key.1 j
  let pb ← addW sk.1 j
  let ba ← byteAtW bb pa
  let bq ← byteAtW ps pb
  let beq ← eqW ba bq
  let bne ← notW beq
  let lne ← notW lenEq
  let atj ← andW jlt bne
  let diff ← orW lne atj
  let ok ← orW hit diff
  requireW ok
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard nh (callW sid cell.2 seg [bb, ps, d.2])
  muxW hit cell.1 r

def keyDynSrc (copyId id : Nat) : SemSrc := SemM.regionC id "json_key" 1 3 (keyDynProg copyId id)

/-- `json_key` on `(c, seg)`, carried `[bb, ps, adv]`: the bytes the path cell `seg` names are the
escaped form of a key `k`, and the run returns the node of the first member at `c` whose key is
`k`. -/
def keyDynC : RegionContract
  | mem, c, seg, [bb, ps, _], ret => ∀ ms, OTree mem bb ms c → ∃ k v,
      streamBytes mem ps (mem (seg + 1#64)).1.toNat (mem (seg + 1#64)).2.toNat = esc k ∧
      ms.get? k = some v ∧ Tree mem bb v ret
  | _, _, _, _, _ => True

theorem keyDyn_satisfies (book : SemBook) (copyId id : Nat) (hcid : copyId < 2 ^ 64) (hid : id < 2 ^ 64)
    (C : BookContracts book) (hCc : C copyId = copyC) (hC : C id = keyDynC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (keyDynSrc copyId id) := by
  refine region3 book sponge C id "json_key" (keyDynProg copyId id) ?_
  intro mem a0 a1 bb ps adv V es h0 h1 h2 h3 h4
  simp only [keyDynProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro cell n1 _ _ ⟨hn1, hce0, hce1, hceT, _⟩
  obtain ⟨hce0v, hce1v⟩ := hceT rfl
  change V cell.1.id = (mem (V 0)).1 at hce0v
  change V cell.2.id = (mem (V 0)).2 at hce1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro c1 n2 _ _ ⟨hn2, hc1, _, hc1v⟩
  refine (bwp_consReadW (p := c1.toConsPtr) (by exact hc1)).step ?_
  intro key n3 _ _ ⟨hn3, hk0, hk1, hkT, _⟩
  obtain ⟨hk0v, hk1v⟩ := hkT rfl
  change V key.1.id = (mem (V c1.id)).1 at hk0v
  change V key.2.id = (mem (V c1.id)).2 at hk1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro s1 n4 _ _ ⟨hn4, hs1, _, hs1v⟩
  refine (bwp_consReadW (p := s1.toConsPtr) (by exact hs1)).step ?_
  intro sk n5 _ _ ⟨hn5, hsk0, hsk1, hskT, _⟩
  obtain ⟨hsk0v, hsk1v⟩ := hskT rfl
  change V sk.1.id = (mem (V s1.id)).1 at hsk0v
  change V sk.2.id = (mem (V s1.id)).2 at hsk1v
  refine (bwp_consReadW (by show 4 < _; omega)).step ?_
  intro d n6 _ _ ⟨hn6, hd0, hd1, hdT, _⟩
  obtain ⟨hd0v, hd1v⟩ := hdT rfl
  change V d.1.id = (mem (V 4)).1 at hd0v
  change V d.2.id = (mem (V 4)).2 at hd1v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n7 _ _ ⟨hn7, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n8 _ _ ⟨hn8, _, hlt1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n9 _ _ ⟨hn9, _, hlt2⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n10 _ _ ⟨hn10, _, hlt3⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n11 _ _ ⟨hn11, _, hlt4⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro nz n12 _ _ ⟨hn12, hnz, _, hnzv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n13 _ _ ⟨hn13, _, hreqNz⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro hit n14 _ _ ⟨hn14, hhit, _, hhitv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro lenEq n15 _ _ ⟨hn15, hlenEq, _, hlenEqv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nh n16 _ _ ⟨hn16, hnh, _, hnhv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro okLen n17 _ _ ⟨hn17, hokLen, _, hokLenv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n18 _ _ ⟨hn18, _, hreqLen⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n19 _ _ ⟨hn19, hcidw, _, hcidv⟩
  refine bwp_guardCall (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro _ n20 _ hn20 _ hcpT _
  refine (SemBWP.of_semWP (wp_subKW (by omega))).step ?_
  intro j1 n21a _ _ ⟨hn21a, hj1, _, hj1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro j n21 _ _ ⟨hn21, hj, _, hjmv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro jlt n22 _ _ ⟨hn22, hjlt, _, hjltv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro pa n23 _ _ ⟨hn23, hpa, _, hpav⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro pb n24 _ _ ⟨hn24, hpb, _, hpbv⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by omega)).step ?_
  intro ba n25 _ _ ⟨hn25, hba, hbav⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by omega)).step ?_
  intro bq n26 _ _ ⟨hn26, hbq, hbqv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro beq n27 _ _ ⟨hn27, hbeq, _, hbeqv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro bne n28 _ _ ⟨hn28, hbne, _, hbnev⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro lne n29 _ _ ⟨hn29, hlne, _, hlnev⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro atj n30 _ _ ⟨hn30, hatj, _, hatjv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro diff n31 _ _ ⟨hn31, hdiff, _, hdiffv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n32 _ _ ⟨hn32, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n33 _ _ ⟨hn33, _, hreqOk⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n34 _ _ ⟨hn34, hsid, _, hsidv⟩
  refine bwp_guardCall (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n35 _ hn35 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by first | omega | (dsimp only; omega)) (by omega))).weaken ?_
  intro ret n36 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro ms hms
  simp only [h0, h1, h4] at hce0v hce1v hc1v hs1v hd0v hd1v
  rw [hc1v] at hk0v hk1v
  rw [hs1v] at hsk0v hsk1v
  obtain ⟨KS, hKS⟩ : ∃ KS, KS = (mem (a0 + 1#64)).1.toNat := ⟨_, rfl⟩
  obtain ⟨KL, hKL⟩ : ∃ KL, KL = (mem (a0 + 1#64)).2.toNat := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ PA, PA = (mem (a1 + 1#64)).1.toNat := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ PL, PL = (mem (a1 + 1#64)).2.toNat := ⟨_, rfl⟩
  have hks : KS < 2 ^ 60 := by have := hlt1 rfl; rwa [hk0v, hlv, limit_toNat, ← hKS] at this
  have hkl : KL < 2 ^ 60 := by have := hlt2 rfl; rwa [hk1v, hlv, limit_toNat, ← hKL] at this
  have hpa' : PA < 2 ^ 60 := by have := hlt3 rfl; rwa [hsk0v, hlv, limit_toNat, ← hPA] at this
  have hpl : PL < 2 ^ 60 := by have := hlt4 rfl; rwa [hsk1v, hlv, limit_toNat, ← hPL] at this
  rw [← hPA, ← hPL]
  have hnzb := hreqNz rfl
  rw [hnzv, maskOf_getLsbD_zero, hce0v] at hnzb
  have hnz0 : (mem a0).1 ≠ 0#64 := by simpa using hnzb
  have hlenb : (V lenEq.id).getLsbD 0 = decide (KL = PL) := by
    rw [hlenEqv, maskOf_getLsbD_zero, hk1v, hsk1v, hKL, hPL]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  have hhitb : (V hit.id).getLsbD 0 = decide ((mem adv).1 = 0#64) := by
    rw [hhitv, maskOf_getLsbD_zero, hd0v]
  cases ms with
  | nil => exact absurd hms hnz0
  | cons k' v rest =>
    obtain ⟨_, hkb, hvt, hrest⟩ := hms
    rw [← hKS, ← hKL] at hkb
    rw [hretv]
    by_cases hd : (mem adv).1 = 0#64
    · -- the member's key is the path's
      have hhb : (V hit.id).getLsbD 0 = true := by rw [hhitb]; simpa using hd
      have hlen : KL = PL := by
        have h := hreqLen rfl
        rw [hokLenv, BitVec.getLsbD_or, hnhv, not_bit, hhb, hlenb] at h
        simpa using h
      have hcp := hcpT hhb
      simp only [hcidv, toNat_ofNat_lt _ hcid, hCc, copyC, List.map_cons, List.map_nil, h2, h3, hk0v,
        hsk0v, hk1v] at hcp
      rw [← hKS, ← hKL, ← hPA] at hcp
      have heq := hcp (by omega) (by omega)
      rw [iteT hhb, hce0v]
      refine ⟨k', v, ?_, by simp [JObj.get?], hvt⟩
      rw [← hlen, ← heq, hkb]
    · -- it is not: the lengths differ, or a byte does
      have hhb : (V hit.id).getLsbD 0 = false := by rw [hhitb]; simpa using hd
      have hnb : (V nh.id).getLsbD 0 = true := by rw [hnhv, not_bit, hhb]; rfl
      have hjv : V j.id = V d.1.id - 1#64 := by simp only [hjmv, hhb, hj1v, Bool.false_eq_true, ite_false]
      have h := hreqOk rfl
      rw [hokv, BitVec.getLsbD_or, hhb, Bool.false_or, hdiffv, BitVec.getLsbD_or, hlnev, not_bit, hlenb,
        hatjv, BitVec.getLsbD_and, hjltv, hbnev, not_bit, hbeqv, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
        hbav, hbqv, hpav, hpbv, hjv, hk0v, hk1v, hsk0v, hd0v] at h
      rw [iteF (by rw [hhb]; decide)]
      have hc := hrT hnb
      simp only [hsidv, toNat_ofNat_lt _ hid, hC, keyDynC, List.map_cons, List.map_nil, h2, h3, h1, hce1v,
        hd1v] at hc
      rw [← hPA, ← hPL] at hc
      obtain ⟨k, w, hk, hw, hwt⟩ := hc rest hrest
      have hne : k ≠ k' := by
        intro hkk
        subst hkk
        rw [← hk] at hkb
        have hl := congrArg List.length hkb
        rw [streamBytes_length, streamBytes_length] at hl
        simp only [hl, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨hjl, hbd⟩ := h
        rw [toNat_sub_one _ hd, ← hKL] at hjl
        rw [h2, h3] at hbd
        apply streamBytes_ne_of_byte mem bb ps KS PA KL ((mem adv).1.toNat - 1) hjl ?_ (by rw [hkb, hl])
        intro hbe
        apply hbd
        have e1 : ((mem (a0 + 1#64)).1 + ((mem adv).1 - 1#64)).toNat = KS + ((mem adv).1.toNat - 1) := by
          rw [toNat_add_lt _ _ (by rw [toNat_sub_one _ hd]; omega), toNat_sub_one _ hd, ← hKS]
        have e2 : ((mem (a1 + 1#64)).1 + ((mem adv).1 - 1#64)).toNat = PA + ((mem adv).1.toNat - 1) := by
          rw [toNat_add_lt _ _ (by rw [toNat_sub_one _ hd]; omega), toNat_sub_one _ hd, ← hPA]
        rw [e1, e2, hbe]
      exact ⟨k, w, hk, by simp [JObj.get?, hne, hw], hwt⟩

/-! ## 4. `json_path` -/

def pathProg (keyId nthId id : Nat) : SemM (W .u64) := do
  let t ← arg0W
  let p ← arg1W
  let bb ← carryInW 0
  let ps ← carryInW 1
  let pc ← consReadW p.toConsPtr
  let p1 ← addKW p 1#64
  let sg ← consReadW p1.toConsPtr
  let p2 ← addKW p 2#64
  let av ← consReadW p2.toConsPtr
  let t1 ← addKW t 1#64
  let nd ← consReadW t1.toConsPtr
  let done ← isZeroW pc.1
  let k1 ← constW 1#64
  let isKey ← eqW pc.1 k1
  let k2 ← constW 2#64
  let isIdx ← eqW pc.1 k2
  let k6 ← constW 6#64
  let isObj ← eqW nd.1 k6
  let k5 ← constW 5#64
  let isArr ← eqW nd.1 k5
  let kOk ← andW isKey isObj
  let iOk ← andW isIdx isArr
  let o1 ← orW done kOk
  let ok ← orW o1 iOk
  requireW ok
  let kid ← constW (BitVec.ofNat 64 keyId)
  let wk ← withGuard isKey (callW kid nd.2 p [bb, ps, av.1])
  let nid ← constW (BitVec.ofNat 64 nthId)
  let wi ← withGuard isIdx (callW nid nd.2 sg.1 [bb])
  let w ← muxW isKey wk wi
  let more ← notW done
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard more (callW sid w pc.2 [bb, ps])
  muxW done t r

def pathSrc (keyId nthId id : Nat) : SemSrc := SemM.regionC id "json_path" 1 2 (pathProg keyId nthId id)

/-- `json_path` on `(t, p)`, carried `[bb, ps]`: the cells at `p` hold a path, and the run returns
the node it leads to from the node `t`. -/
def pathC : RegionContract
  | mem, t, p, [bb, ps], ret => ∀ v, Tree mem bb v t →
      ∃ path w, PathAt mem ps p path ∧ v.at? path = some w ∧ Tree mem bb w ret
  | _, _, _, _, _ => True

theorem path_satisfies (book : SemBook) (keyId nthId id : Nat) (hkid : keyId < 2 ^ 64)
    (hnid : nthId < 2 ^ 64) (hid : id < 2 ^ 64) (C : BookContracts book) (hCk : C keyId = keyDynC)
    (hCn : C nthId = nthC) (hC : C id = pathC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (pathSrc keyId nthId id) := by
  refine region2 book sponge C id "json_path" (pathProg keyId nthId id) ?_
  intro mem a0 a1 bb ps V es h0 h1 h2 h3
  simp only [pathProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 1 < _; omega)).step ?_
  intro pc n1 _ _ ⟨hn1, hpc0, hpc1, hpcT, _⟩
  obtain ⟨hpc0v, hpc1v⟩ := hpcT rfl
  change V pc.1.id = (mem (V 1)).1 at hpc0v
  change V pc.2.id = (mem (V 1)).2 at hpc1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro p1 n2 _ _ ⟨hn2, hp1, _, hp1v⟩
  refine (bwp_consReadW (p := p1.toConsPtr) (by exact hp1)).step ?_
  intro sg n3 _ _ ⟨hn3, hsg0, hsg1, hsgT, _⟩
  obtain ⟨hsg0v, _⟩ := hsgT rfl
  change V sg.1.id = (mem (V p1.id)).1 at hsg0v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro p2 n4 _ _ ⟨hn4, hp2, _, _⟩
  refine (bwp_consReadW (p := p2.toConsPtr) (by exact hp2)).step ?_
  intro av n5 _ _ ⟨hn5, hav0, hav1, _, _⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro t1 n6 _ _ ⟨hn6, ht1, _, ht1v⟩
  refine (bwp_consReadW (p := t1.toConsPtr) (by exact ht1)).step ?_
  intro nd n7 _ _ ⟨hn7, hnd0, hnd1, hndT, _⟩
  obtain ⟨hnd0v, hnd1v⟩ := hndT rfl
  change V nd.1.id = (mem (V t1.id)).1 at hnd0v
  change V nd.2.id = (mem (V t1.id)).2 at hnd1v
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro done n8 _ _ ⟨hn8, hdone, _, hdonev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k1 n9 _ _ ⟨hn9, hk1, _, hk1v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isKey n10 _ _ ⟨hn10, hisKey, _, hisKeyv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k2 n11 _ _ ⟨hn11, hk2, _, hk2v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isIdx n12 _ _ ⟨hn12, hisIdx, _, hisIdxv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k6 n13 _ _ ⟨hn13, hk6, _, hk6v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isObj n14 _ _ ⟨hn14, hisObj, _, hisObjv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k5 n15 _ _ ⟨hn15, hk5, _, hk5v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isArr n16 _ _ ⟨hn16, hisArr, _, hisArrv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro kOk n17 _ _ ⟨hn17, hkOk, _, hkOkv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro iOk n18 _ _ ⟨hn18, hiOk, _, hiOkv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o1 n19 _ _ ⟨hn19, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n20 _ _ ⟨hn20, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n21 _ _ ⟨hn21, _, hreq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro kid n22 _ _ ⟨hn22, hkidw, _, hkidv⟩
  refine bwp_guardCall (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro wk n23 _ hn23 hwk hwkT _
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro nid n24 _ _ ⟨hn24, hnidw, _, hnidv⟩
  refine bwp_guardCall (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; dsimp only; omega) ?_
  intro wi n25 _ hn25 hwi hwiT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro w n26 _ _ ⟨hn26, hw, _, hwv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro more n27 _ _ ⟨hn27, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n28 _ _ ⟨hn28, hsid, _, hsidv⟩
  refine bwp_guardCall (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
    (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n29 _ hn29 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by first | omega | (dsimp only; omega)) (by omega))).weaken ?_
  intro ret n30 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro v hv
  simp only [h0, h1] at hpc0v hpc1v hp1v ht1v
  rw [hp1v] at hsg0v
  rw [ht1v] at hnd0v hnd1v
  have hdoneb : (V done.id).getLsbD 0 = decide ((mem a1).1 = 0#64) := by
    rw [hdonev, maskOf_getLsbD_zero, hpc0v]
  have hkeyb : (V isKey.id).getLsbD 0 = decide ((mem a1).1 = 1#64) := by
    rw [hisKeyv, maskOf_getLsbD_zero, hpc0v, hk1v]
  have hidxb : (V isIdx.id).getLsbD 0 = decide ((mem a1).1 = 2#64) := by
    rw [hisIdxv, maskOf_getLsbD_zero, hpc0v, hk2v]
  have hreqb := hreq rfl
  rw [hokv, BitVec.getLsbD_or, ho1v, BitVec.getLsbD_or, hkOkv, BitVec.getLsbD_and, hiOkv,
    BitVec.getLsbD_and, hdoneb, hkeyb, hidxb, hisObjv, hisArrv, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
    hnd0v, hk6v, hk5v] at hreqb
  rw [hretv]
  by_cases htag0 : (mem a1).1 = 0#64
  · rw [iteT (by rw [hdoneb]; simpa using htag0), h0]
    exact ⟨[], v, htag0, rfl, hv⟩
  have hdf : (V done.id).getLsbD 0 = false := by rw [hdoneb]; simpa using htag0
  have hmt : (V more.id).getLsbD 0 = true := by rw [hmorev, not_bit, hdf]; rfl
  rw [iteF (by rw [hdf]; decide)]
  have hr' := hrT hmt
  simp only [hsidv, toNat_ofNat_lt _ hid, hC, pathC, List.map_cons, List.map_nil, h2, h3, hpc1v] at hr'
  by_cases htag1 : (mem a1).1 = 1#64
  · have hkt : (V isKey.id).getLsbD 0 = true := by rw [hkeyb, htag1]; decide
    have hobj : (mem (a0 + 1#64)).1 = 6#64 := by
      rw [htag1] at hreqb
      simpa using hreqb
    obtain ⟨ms, rfl, hot⟩ := tree_obj mem bb _ _ hv hobj
    have hc := hwkT hkt
    simp only [hkidv, toNat_ofNat_lt _ hkid, hCk, keyDynC, List.map_cons, List.map_nil, h2, h3, hnd1v,
      h1] at hc
    obtain ⟨k, v1, hk, hv1, ht1⟩ := hc ms hot
    have hwk : V w.id = V wk.id := by rw [hwv, iteT hkt]
    rw [hwk] at hr'
    obtain ⟨rest, w2, hrest, hw2, ht2⟩ := hr' v1 ht1
    refine ⟨.key k :: rest, w2, ⟨htag1, hk, hrest⟩, ?_, ht2⟩
    simp only [JVal.at?, hv1, Option.bind_some, hw2]
  · have htag2 : (mem a1).1 = 2#64 := by
      refine Classical.byContradiction fun hne => ?_
      simp [htag0, htag1, hne] at hreqb
    have hkf : (V isKey.id).getLsbD 0 = false := by rw [hkeyb]; simpa using htag1
    have hit : (V isIdx.id).getLsbD 0 = true := by rw [hidxb, htag2]; decide
    have harr : (mem (a0 + 1#64)).1 = 5#64 := by
      rw [htag2] at hreqb
      simpa using hreqb
    obtain ⟨xs, rfl, hlt⟩ := tree_arr mem bb _ _ hv harr
    have hc := hwiT hit
    simp only [hnidv, toNat_ofNat_lt _ hnid, hCn, nthC, List.map_cons, List.map_nil, h2, hnd1v, hsg0v] at hc
    obtain ⟨v1, hv1, ht1⟩ := hc xs hlt
    have hwi : V w.id = V wi.id := by rw [hwv, iteF (by rw [hkf]; decide)]
    rw [hwi] at hr'
    obtain ⟨rest, w2, hrest, hw2, ht2⟩ := hr' v1 ht1
    refine ⟨.idx (mem (a1 + 1#64)).1.toNat :: rest, w2, ⟨htag2, rfl, hrest⟩, ?_, ht2⟩
    simp only [JVal.at?, hv1, Option.bind_some, hw2]

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.nth_satisfies PanZk.WitnessedCall.Resp.keyDyn_satisfies
  PanZk.WitnessedCall.Resp.path_satisfies PanZk.WitnessedCall.Resp.checkPathAt_ok
  PanZk.WitnessedCall.Resp.checkPathOk_ok PanZk.WitnessedCall.Resp.pathOk_of_checkPathAt

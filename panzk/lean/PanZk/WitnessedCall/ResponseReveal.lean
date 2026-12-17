import PanZk.WitnessedCall.ResponseJson
import PanZk.WitnessedCall.ResponseLayout

/-! # `PanZk.WitnessedCall.ResponseReveal` — revealing parts of a hidden document

Regions that walk a checked parse tree (`ResponseTree.lean`) to what a `Reveal` names. The paths
are public and made of object keys; the values stay in the arena.

* `copy_run` on `(pa, pb)`, carried `[sa, sc, n]`: `n` bytes of the stream at `sa` from `pa` are
  the `n` bytes of the stream at `sc` from `pb` (one lane a byte).
* `find_key` for a key `k`, on a member cell, carried `[bb]`: the node of the first member whose
  key is `k`, or `0` when the object has none (`JObj.get?`).
* `pathW`: follow a path of keys from a node, by one `find_key` region for each key; `0` when the
  path leads nowhere (`JVal.at?`, `bwp_pathW`).
* `first_at` for a path, on an event list cell, carried `[bb, pv, plen]`: the first element where
  the path leads to a value has there the value whose serialization is the `plen` bytes of the
  stream at `pv` (`JList.firstAt`).
* `text_at` for a path, on `(cell, tpos)`, carried `[bb, ts]`: the escaped strings the path leads
  to in the elements, in order, are the bytes of the stream at `ts` from `tpos` to the returned
  position (`JList.textAt`), and the text is UTF-8. -/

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

/-- A region with one carried input, read through its words. -/
theorem region1 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨3⟩ true 4 es prog
        (fun retW _ _ => C id mem a0 a1 [c0] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 1 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 1 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, rfl⟩ : ∃ c0, cs = [c0] := by
    match cs, hcs with
    | [a], _ => exact ⟨a, rfl⟩
  exact h mem a0 a1 c0 V es₁ h0 h1 (hvc 0 (by decide))

/-- A region with two carried inputs, read through its words. -/
theorem region2 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 c1 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 → V 3 = c1 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨4⟩ true 5 es prog
        (fun retW _ _ => C id mem a0 a1 [c0, c1] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 2 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 2 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, cs = [c0, c1] := by
    match cs, hcs with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  exact h mem a0 a1 c0 c1 V es₁ h0 h1 (hvc 0 (by decide)) (hvc 1 (by decide))

theorem toNat_sub_one (n : BitVec 64) (h : n ≠ 0#64) : (n - 1#64).toNat = n.toNat - 1 := by
  have hn : 0 < n.toNat := by
    apply Nat.pos_of_ne_zero
    intro h0; exact h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; omega)]; rfl

/-! ## 1. Two runs of bytes are equal -/

def copyProg (id : Nat) : SemM (W .u64) := do
  let pa ← arg0W
  let pb ← arg1W
  let sa ← carryInW 0
  let sc ← carryInW 1
  let n ← carryInW 2
  let more ← neZeroW n
  let x ← byteAtW sa pa
  let y ← byteAtW sc pb
  let e ← eqW x y
  let nm ← notW more
  let ok ← orW nm e
  requireW ok
  let pa1 ← addKW pa 1#64
  let pb1 ← addKW pb 1#64
  let n1 ← subKW n 1#64
  let sid ← constW (BitVec.ofNat 64 id)
  let _r ← withGuard more (callW sid pa1 pb1 [sa, sc, n1])
  pure n

def copySrc (id : Nat) : SemSrc := SemM.regionC id "copy_run" 1 3 (copyProg id)

/-- `copy_run` on `(pa, pb)`, carried `[sa, sc, n]`. -/
def copyC : RegionContract
  | mem, pa, pb, [sa, sc, n], _ =>
    pa.toNat + n.toNat < 2 ^ 62 → pb.toNat + n.toNat < 2 ^ 62 →
      streamBytes mem sa pa.toNat n.toNat = streamBytes mem sc pb.toNat n.toNat
  | _, _, _, _, _ => True

theorem copy_satisfies (book : SemBook) (id : Nat) (hid : id < 2 ^ 64) (C : BookContracts book)
    (hC : C id = copyC) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (copySrc id) := by
  refine region3 book sponge C id "copy_run" (copyProg id) ?_
  intro mem a0 a1 sa sc n V es h0 h1 h2 h3 h4
  simp only [copyProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_neZeroW (by dsimp only; omega))).step ?_
  intro more n1 _ _ ⟨hn1, hmore, _, hmorev⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro x n2 _ _ ⟨hn2, hx, hxv⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro y n3 _ _ ⟨hn3, hy, hyv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro e n4 _ _ ⟨hn4, he, _, hev⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nm n5 _ _ ⟨hn5, hnm, _, hnmv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n6 _ _ ⟨hn6, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n7 _ _ ⟨hn7, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro pa1 n8 _ _ ⟨hn8, hpa1, _, hpa1v⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro pb1 n9 _ _ ⟨hn9, hpb1, _, hpb1v⟩
  refine (SemBWP.of_semWP (wp_subKW (by dsimp only; omega))).step ?_
  intro nn1 n10 _ _ ⟨hn10, hnn1, _, hnn1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n11 _ _ ⟨hn11, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n12 _ hn12 hr hrT _
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  intro hA hB
  simp only [h0, h1, h2, h3, h4] at hxv hyv hmorev hpa1v hpb1v hnn1v
  by_cases hz : n = 0#64
  · subst hz; rfl
  · have hmb : (V more.id).getLsbD 0 = true := by rw [hmorev, maskOf_getLsbD_zero]; simpa using hz
    have hbyte : streamByte mem sa a0.toNat = streamByte mem sc a1.toNat := by
      have h := hreq rfl
      rw [hokv, BitVec.getLsbD_or, hnmv, not_bit, hmb, hev, maskOf_getLsbD_zero] at h
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
      rw [hxv, hyv] at h
      have h' := congrArg BitVec.toNat h
      rwa [toNat_ofNat_lt _ (by have := streamByte_lt mem sa a0.toNat; omega),
        toNat_ofNat_lt _ (by have := streamByte_lt mem sc a1.toNat; omega)] at h'
    have hc := hrT hmb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, copyC, List.map_cons, List.map_nil, h2, h3, hpa1v,
      hpb1v, hnn1v] at hc
    have e1 : (a0 + 1#64).toNat = a0.toNat + 1 := toNat_addK a0 1 (by omega)
    have e2 : (a1 + 1#64).toNat = a1.toNat + 1 := toNat_addK a1 1 (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n.toNat = m + 1 := ⟨n.toNat - 1, by
      have := toNat_sub_one n hz
      have hn : n.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      omega⟩
    rw [e1, e2, toNat_sub_one n hz, hm, Nat.add_sub_cancel] at hc
    rw [hm] at hA hB ⊢
    rw [streamBytes_succ, streamBytes_succ, hbyte, hc (by omega) (by omega)]

/-! ## 2. The member of an object with a key -/

def findProg (id : Nat) (ek : List Nat) : SemM (W .u64) := do
  let c ← arg0W
  let bb ← carryInW 0
  let cell ← consReadW c.toConsPtr
  let c1 ← addKW c 1#64
  let key ← consReadW c1.toConsPtr
  let isNil ← isZeroW cell.1
  let l ← constW limit
  let small ← ltW key.1 l
  let a1 ← orW isNil small
  requireW a1
  let cl ← constW (BitVec.ofNat 64 ek.length)
  let lenEq ← eqW key.2 cl
  let hit ← matchW false bb key.1 ek lenEq
  let cons ← notW isNil
  let nh ← notW hit
  let go ← andW cons nh
  let sid ← constW (BitVec.ofNat 64 id)
  let z ← constW 0#64
  let r ← withGuard go (callW sid cell.2 z [bb])
  let t ← muxW hit cell.1 r
  muxW isNil z t

def findSrc (id : Nat) (k : Bytes) : SemSrc := SemM.regionC id "find_key" 1 1 (findProg id (esc k))

/-- `find_key` for `k` on a member cell, carried `[bb]`: the first member with key `k`. -/
def findC (k : Bytes) : RegionContract
  | mem, c, _, [bb], ret => ∀ ms, OTree mem bb ms c →
    (ret ≠ 0#64 → ∃ v, ms.get? k = some v ∧ Tree mem bb v ret) ∧ (ret = 0#64 → ms.get? k = none)
  | _, _, _, _, _ => True

theorem find_satisfies (book : SemBook) (id : Nat) (hid : id < 2 ^ 64) (k : Bytes)
    (hk : ConstOk false (esc k)) (hkl : (esc k).length < 2 ^ 32) (C : BookContracts book)
    (hC : C id = findC k) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (findSrc id k) := by
  refine region1 book sponge C id "find_key" (findProg id (esc k)) ?_
  intro mem a0 a1 bb V es h0 h1 h2
  simp only [findProg, arg0W, carryInW, sem_pure_bind, Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro cell n1 _ _ ⟨hn1, hc0, hc1, hcT, _⟩
  obtain ⟨hc0v, hc1v⟩ := hcT rfl
  change V cell.1.id = (mem (V 0)).1 at hc0v
  change V cell.2.id = (mem (V 0)).2 at hc1v
  rw [h0] at hc0v hc1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro c1 n2 _ _ ⟨hn2, hc1id, _, hc1wv⟩
  simp only [h0] at hc1wv
  refine (bwp_consReadW (p := c1.toConsPtr) (by exact hc1id)).step ?_
  intro key n3 _ _ ⟨hn3, hk0, hk1, hkT, _⟩
  obtain ⟨hk0v, hk1v⟩ := hkT rfl
  change V key.1.id = (mem (V c1.id)).1 at hk0v
  change V key.2.id = (mem (V c1.id)).2 at hk1v
  rw [hc1wv] at hk0v hk1v
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n4 _ _ ⟨hn4, hisNil, _, hisNilv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n5 _ _ ⟨hn5, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro small n6 _ _ ⟨hn6, hsmall, _, hsmallv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro q1 n7 _ _ ⟨hn7, hq1, _, hq1v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n8 _ _ ⟨hn8, _, hreq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cl n9 _ _ ⟨hn9, hcl, _, hclv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro lenEq n10 _ _ ⟨hn10, hlenEq, _, hlenEqv⟩
  refine (bwp_matchW false (esc k) key.1 lenEq _ _ (by dsimp only; omega) (by omega) (by omega) hk).step ?_
  intro hit n11 _ _ ⟨hn11, hhit, hhitv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n12 _ _ ⟨hn12, hcons, _, hconsv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nh n13 _ _ ⟨hn13, hnh, _, hnhv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro go n14 _ _ ⟨hn14, hgo, _, hgov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n15 _ _ ⟨hn15, hsid, _, hsidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n16 _ _ ⟨hn16, hz, _, hzv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; dsimp only; omega) ?_
  intro r n17 _ hn17 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t n18 _ _ ⟨hn18, ht, _, htv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n19 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro ms hms
  simp only [h2] at hhitv
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc0v]
  rw [hretv]
  cases ms with
  | nil =>
    unfold OTree at hms
    rw [iteT (by rw [hnilb]; simpa using hms)]
    exact ⟨fun h => absurd hzv h, fun _ => rfl⟩
  | cons k' v rest =>
    unfold OTree at hms
    obtain ⟨hnz, hkb, hvt, hrest⟩ := hms
    have hnb : (V isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hnz
    rw [iteF (by rw [hnb]; decide), htv]
    have hsm : (mem (a0 + 1#64)).1.toNat < 2 ^ 60 := by
      have h := hreq rfl
      rw [hq1v, BitVec.getLsbD_or, hnb, Bool.false_or, hsmallv, maskOf_getLsbD_zero, hk0v, hlv,
        limit_toNat] at h
      exact of_decide_eq_true h
    have hklen : (mem (a0 + 1#64)).2.toNat = (esc k').length := by
      have := congrArg List.length hkb
      rw [streamBytes_length] at this; exact this
    have hhit' : (V hit.id).getLsbD 0 = decide (k = k') := by
      rw [hhitv (by rw [hk0v]; omega), hlenEqv, maskOf_getLsbD_zero, hk0v, hk1v, hclv]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, normBytes, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨hl, hb⟩
        have hl' := congrArg BitVec.toNat hl
        rw [toNat_ofNat_lt _ (by omega)] at hl'
        rw [← hl', hkb] at hb
        exact (esc_injective hb).symm
      · rintro rfl
        refine ⟨BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt _ (by omega), hklen]), ?_⟩
        rw [← hklen, hkb]
    by_cases hkk : k = k'
    · rw [iteT (by rw [hhit']; simpa using hkk), hc0v]
      exact ⟨fun _ => ⟨v, by simp [JObj.get?, hkk], hvt⟩, fun h => absurd h hnz⟩
    · have hhb : (V hit.id).getLsbD 0 = false := by rw [hhit']; simpa using hkk
      rw [iteF (by rw [hhb]; decide)]
      have hgb : (V go.id).getLsbD 0 = true := by
        rw [hgov, BitVec.getLsbD_and, hconsv, not_bit, hnb, hnhv, not_bit, hhb]; rfl
      have hc := hrT hgb
      simp only [hsidv, toNat_ofNat_lt _ hid, hC, findC, List.map_cons, List.map_nil, h2, hc1v] at hc
      have := hc rest hrest
      simpa [JObj.get?, hkk] using this

/-! ## 3. Following a path of keys -/

theorem kindOf_le (v : JVal) : kindOf v ≤ 6 := by
  cases v with
  | bool b => cases b <;> simp [kindOf]
  | null => simp [kindOf]
  | num l => simp [kindOf]
  | str s => simp [kindOf]
  | arr xs => simp [kindOf]
  | obj ms => simp [kindOf]

theorem kindOf_obj (v : JVal) : kindOf v = 6 ↔ ∃ ms, v = .obj ms := by
  cases v with
  | bool b => cases b <;> simp [kindOf]
  | null => simp [kindOf]
  | num l => simp [kindOf]
  | str s => simp [kindOf]
  | arr xs => simp [kindOf]
  | obj ms => simp [kindOf]

theorem kindOf_str (v : JVal) : kindOf v = 4 ↔ ∃ s, v = .str s := by
  cases v with
  | bool b => cases b <;> simp [kindOf]
  | null => simp [kindOf]
  | num l => simp [kindOf]
  | str s => simp [kindOf]
  | arr xs => simp [kindOf]
  | obj ms => simp [kindOf]

theorem at_key_obj (ms : JObj) (k : Bytes) : (JVal.obj ms).at? [.key k] = ms.get? k := by
  simp only [JVal.at?]
  cases ms.get? k <;> simp [JVal.at?]

theorem at_key_of_not_obj (v : JVal) (k : Bytes) (p : List PathSeg) (h : ∀ ms, v ≠ .obj ms) :
    v.at? (.key k :: p) = none := by
  cases v with
  | obj ms => exact absurd rfl (h ms)
  | null => simp [JVal.at?]
  | bool b => simp [JVal.at?]
  | num l => simp [JVal.at?]
  | str s => simp [JVal.at?]
  | arr xs => simp [JVal.at?]

theorem at_key_cons (v : JVal) (k : Bytes) (p : List PathSeg) :
    v.at? (.key k :: p) = (v.at? [.key k]).bind (·.at? p) := by
  cases v with
  | obj ms =>
    rw [at_key_obj]
    simp only [JVal.at?]
  | null => simp [JVal.at?]
  | bool b => simp [JVal.at?]
  | num l => simp [JVal.at?]
  | str s => simp [JVal.at?]
  | arr xs => simp [JVal.at?]

/-- The node of member `k` of the object at node `t`; `0` when `t` is `0`, is no object, or has
no such member. -/
def atKeyW (fid : Nat) (bb t : W .u64) : SemM (W .u64) := do
  let t1 ← addKW t 1#64
  let kc ← consReadW t1.toConsPtr
  let c6 ← constW 6#64
  let isObj ← eqW kc.1 c6
  let nz ← neZeroW t
  let go ← andW isObj nz
  let fidw ← constW (BitVec.ofNat 64 fid)
  let z ← constW 0#64
  let r ← withGuard go (callW fidw kc.2 z [bb])
  muxW go r z

theorem bwp_atKeyW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} (fid : Nat) (hfid : fid < 2 ^ 64) (k : Bytes)
    (hC : C fid = findC k) {bb t : W .u64} (hb : bb.id < n) (ht : t.id < n) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (atKeyW fid bb t) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧ (V t.id = 0#64 → V out.id = 0#64) ∧
      (V t.id ≠ 0#64 → ∀ v, Tree mem (V bb.id) v (V t.id) →
        (V out.id ≠ 0#64 → ∃ v', v.at? [.key k] = some v' ∧ Tree mem (V bb.id) v' (V out.id)) ∧
        (V out.id = 0#64 → v.at? [.key k] = none))) := by
  unfold atKeyW
  refine (SemBWP.of_semWP (wp_addKW ht)).step ?_
  intro t1 n1 _ _ ⟨hn1, ht1, _, ht1v⟩
  refine (bwp_consReadW (p := t1.toConsPtr) (by exact ht1)).step ?_
  intro kc n2 _ _ ⟨hn2, hk0, hk1, hkT, _⟩
  obtain ⟨hk0v, hk1v⟩ := hkT rfl
  change V kc.1.id = (mem (V t1.id)).1 at hk0v
  change V kc.2.id = (mem (V t1.id)).2 at hk1v
  rw [ht1v] at hk0v hk1v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c6 n3 _ _ ⟨hn3, hc6, _, hc6v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isObj n4 _ _ ⟨hn4, hisObj, _, hisObjv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro nz n5 _ _ ⟨hn5, hnz, _, hnzv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro go n6 _ _ ⟨hn6, hgo, _, hgov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro fidw n7 _ _ ⟨hn7, hfidw, _, hfidwv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n8 _ _ ⟨hn8, hz, _, hzv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; omega) ?_
  intro r n9 _ hn9 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro out n' _ _ ⟨hn', hout, _, hov⟩
  have hgob : (V go.id).getLsbD 0 = (decide (V kc.1.id = 6#64) && decide (V t.id ≠ 0#64)) := by
    rw [hgov, BitVec.getLsbD_and, hisObjv, hnzv, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hc6v]
  refine ⟨by omega, hout, fun ht0 => ?_, fun htn v hv => ?_⟩
  · rw [hov, iteF (by rw [hgob]; simp [ht0]), hzv]
  · obtain ⟨c, s, e, hm, hm1, _, _, _⟩ := tree_ser mem _ v _ hv
    have hkind : V kc.1.id = BitVec.ofNat 64 (kindOf v) := by rw [hk0v, hm1]
    have hchild : V kc.2.id = c := by rw [hk1v, hm1]
    by_cases hobj : kindOf v = 6
    · obtain ⟨ms, rfl⟩ := (kindOf_obj v).mp hobj
      have hgt : (V go.id).getLsbD 0 = true := by
        rw [hgob, hkind, hobj]; simp [htn]
      rw [hov, iteT hgt]
      have hc := hrT hgt
      simp only [hfidwv, toNat_ofNat_lt _ hfid, hC, findC, List.map_cons, List.map_nil, hchild] at hc
      unfold Tree at hv
      obtain ⟨c', hext, hot⟩ := hv
      obtain ⟨_, _, _, hm1', _⟩ := hext
      have hcc : c' = c := by rw [hm1] at hm1'; exact (Prod.mk.inj hm1').2.symm
      rw [hcc] at hot
      rw [at_key_obj]
      exact hc ms hot
    · have hne : BitVec.ofNat 64 (kindOf v) ≠ 6#64 := by
        intro h
        have h' := congrArg BitVec.toNat h
        rw [toNat_ofNat_lt _ (by have := kindOf_le v; omega)] at h'
        exact hobj h'
      have hgf : (V go.id).getLsbD 0 = false := by
        rw [hgob, hkind]; simp [hne]
      rw [hov, iteF (by rw [hgf]; decide), hzv]
      exact ⟨fun h => absurd rfl h,
        fun _ => at_key_of_not_obj v k [] (fun ms h => hobj ((kindOf_obj v).mpr ⟨ms, h⟩))⟩

/-- Follow keys from node `t`, one `find_key` region (by id) a key. -/
def pathW (bb : W .u64) : List Nat → W .u64 → SemM (W .u64)
  | [], t => pure t
  | fid :: fids, t => do
    let r ← atKeyW fid bb t
    pathW bb fids r

/-- The path a list of `(find_key region id, key)` names. -/
def keyPath (fk : List (Nat × Bytes)) : List PathSeg := fk.map fun p => PathSeg.key p.2

theorem bwp_pathW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {bb : W .u64} :
    ∀ (fk : List (Nat × Bytes)) (t : W .u64) (n : Nat) (es : ESt),
      (∀ p ∈ fk, p.1 < 2 ^ 64 ∧ C p.1 = findC p.2) → bb.id < n → t.id < n →
      SemBWP mem sponge (ContractCallOk C mem) V g true n es (pathW bb (fk.map (·.1)) t)
        (fun out n' _ =>
          n ≤ n' ∧ out.id < n' ∧ (V t.id = 0#64 → V out.id = 0#64) ∧
          (V t.id ≠ 0#64 → ∀ v, Tree mem (V bb.id) v (V t.id) →
            (V out.id ≠ 0#64 → ∃ v', v.at? (keyPath fk) = some v' ∧ Tree mem (V bb.id) v' (V out.id)) ∧
            (V out.id = 0#64 → v.at? (keyPath fk) = none)))
  | [], t, n, es, _, _, ht => by
    refine SemBWP.pure (fun _ _ _ => ⟨Nat.le_refl _, ht, fun h => h, fun htn v hv =>
      ⟨fun _ => ⟨v, by simp [keyPath, JVal.at?], hv⟩, fun h => absurd h htn⟩⟩)
  | (fid, k) :: fk, t, n, es, hfk, hb, ht => by
    simp only [List.map_cons, pathW]
    obtain ⟨hfid, hC⟩ := hfk (fid, k) (by simp)
    refine (bwp_atKeyW fid hfid k hC hb ht).step ?_
    intro r n1 es1 _ ⟨hn1, hr, hr0, hrn⟩
    refine (bwp_pathW fk r n1 es1 (fun p hp => hfk p (by simp [hp])) (by omega) hr).weaken ?_
    intro out n' _ _ ⟨hn', hout, ho0, hon⟩
    refine ⟨by omega, hout, fun h => ho0 (hr0 h), fun htn v hv => ?_⟩
    obtain ⟨hr1, hr2⟩ := hrn htn v hv
    have hpath : keyPath ((fid, k) :: fk) = .key k :: keyPath fk := rfl
    rw [hpath, at_key_cons]
    by_cases hrz : V r.id = 0#64
    · rw [hr2 hrz]
      exact ⟨fun h => absurd (ho0 hrz) h, fun _ => rfl⟩
    · obtain ⟨v1, hv1, ht1⟩ := hr1 hrz
      rw [hv1]
      exact hon hrz v1 ht1

/-! ## 4. The first element where a path leads to a value -/

def firstProg (id copyId : Nat) (fids : List Nat) : SemM (W .u64) := do
  let c ← arg0W
  let bb ← carryInW 0
  let pv ← carryInW 1
  let plen ← carryInW 2
  let cell ← consReadW c.toConsPtr
  let nz ← neZeroW cell.1
  requireW nz
  let r ← pathW bb fids cell.1
  let found ← neZeroW r
  let span ← consReadW r.toConsPtr
  let len ← subW span.2 span.1
  let lenOk ← eqW len plen
  let l ← constW limit
  let small ← ltW plen l
  let nf ← notW found
  let ok0 ← andW lenOk small
  let ok ← orW nf ok0
  requireW ok
  let z ← constW 0#64
  let cid ← constW (BitVec.ofNat 64 copyId)
  let _x ← withGuard found (callW cid span.1 z [bb, pv, plen])
  let sid ← constW (BitVec.ofNat 64 id)
  let _y ← withGuard nf (callW sid cell.2 z [bb, pv, plen])
  pure z

def firstSrc (id copyId : Nat) (fk : List (Nat × Bytes)) : SemSrc :=
  SemM.regionC id "first_at" 1 3 (firstProg id copyId (fk.map (·.1)))

/-- `first_at` for `path` on a list cell, carried `[bb, pv, plen]`. -/
def firstC (path : List PathSeg) : RegionContract
  | mem, c, _, [bb, pv, plen], _ => ∀ xs, LTree mem bb xs c →
    ∃ v, xs.firstAt path = some v ∧ ser v = streamBytes mem pv 0 plen.toNat
  | _, _, _, _, _ => True

theorem first_satisfies (book : SemBook) (id copyId : Nat) (hid : id < 2 ^ 64) (hcid : copyId < 2 ^ 64)
    (fk : List (Nat × Bytes)) (C : BookContracts book)
    (hfk : ∀ p ∈ fk, p.1 < 2 ^ 64 ∧ C p.1 = findC p.2)
    (hC : C id = firstC (keyPath fk)) (hCc : C copyId = copyC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (firstSrc id copyId fk) := by
  refine region3 book sponge C id "first_at" _ ?_
  intro mem a0 a1 bb pv plen V es h0 h1 h2 h3 h4
  simp only [firstProg, arg0W, carryInW, sem_pure_bind, Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro cell n1 _ _ ⟨hn1, hc0, hc1, hcT, _⟩
  obtain ⟨hc0v, hc1v⟩ := hcT rfl
  change V cell.1.id = (mem (V 0)).1 at hc0v
  change V cell.2.id = (mem (V 0)).2 at hc1v
  rw [h0] at hc0v hc1v
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro nz n2 _ _ ⟨hn2, hnz, _, hnzv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hreqnz⟩
  refine (bwp_pathW fk cell.1 _ _ hfk (by dsimp only; omega) (by omega)).step ?_
  intro r n4 _ _ ⟨hn4, hr, hr0, hrn⟩
  simp only [h2] at hrn
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro found n5 _ _ ⟨hn5, hfound, _, hfoundv⟩
  refine (bwp_consReadW (p := r.toConsPtr) (by show r.id < _; omega)).step ?_
  intro span n6 _ _ ⟨hn6, hs0, hs1, hsT, _⟩
  obtain ⟨hs0v, hs1v⟩ := hsT rfl
  change V span.1.id = (mem (V r.id)).1 at hs0v
  change V span.2.id = (mem (V r.id)).2 at hs1v
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro len n7 _ _ ⟨hn7, hlen, _, hlenv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by dsimp only; omega))).step ?_
  intro lenOk n8 _ _ ⟨hn8, hlenOk, _, hlenOkv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n9 _ _ ⟨hn9, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_ltW (by dsimp only; omega) (by omega))).step ?_
  intro small n10 _ _ ⟨hn10, hsmall, _, hsmallv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nf n11 _ _ ⟨hn11, hnf, _, hnfv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro ok0 n12 _ _ ⟨hn12, hok0, _, hok0v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok n13 _ _ ⟨hn13, hok, _, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n14 _ _ ⟨hn14, _, hreq⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n15 _ _ ⟨hn15, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n16 _ _ ⟨hn16, hcid', _, hcidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro x n17 _ hn17 hx hxT _
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n18 _ _ ⟨hn18, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro y n19 _ hn19 hy hyT _
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  intro xs hxs
  have hnode : (mem a0).1 ≠ 0#64 := by
    have h := hreqnz rfl
    rw [hnzv, maskOf_getLsbD_zero, hc0v] at h
    exact of_decide_eq_true h
  cases xs with
  | nil => unfold LTree at hxs; exact absurd hxs hnode
  | cons v rest =>
    unfold LTree at hxs
    obtain ⟨_, hvt, hrest⟩ := hxs
    obtain ⟨hr1, hr2⟩ := hrn (by rw [hc0v]; exact hnode) v (by rw [hc0v]; exact hvt)
    have hfb : (V found.id).getLsbD 0 = decide (V r.id ≠ 0#64) := by rw [hfoundv, maskOf_getLsbD_zero]
    by_cases hrz : V r.id = 0#64
    · have hnfb : (V nf.id).getLsbD 0 = true := by rw [hnfv, not_bit, hfb]; simp [hrz]
      have hc := hyT hnfb
      simp only [hsidv, toNat_ofNat_lt _ hid, hC, firstC, List.map_cons, List.map_nil, h2, h3, h4, hc1v] at hc
      obtain ⟨v', hv', hser⟩ := hc rest hrest
      exact ⟨v', by simp [JList.firstAt, hr2 hrz, hv'], hser⟩
    · obtain ⟨v', hv', ht'⟩ := hr1 hrz
      have hfbt : (V found.id).getLsbD 0 = true := by rw [hfb]; simpa using hrz
      obtain ⟨c', s, e, hm, _, hse, he, hsb⟩ := tree_ser mem bb v' _ ht'
      rw [hm] at hs0v hs1v
      simp only at hs0v hs1v
      have he' : e.toNat < 2 ^ 60 := he
      have hchk := hreq rfl
      rw [hokv, BitVec.getLsbD_or, hnfv, not_bit, hfbt, hok0v, BitVec.getLsbD_and, hlenOkv, hsmallv,
        maskOf_getLsbD_zero, maskOf_getLsbD_zero] at hchk
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, h4] at hchk
      obtain ⟨hleq, hsm⟩ := hchk
      rw [hlv, limit_toNat] at hsm
      have hsm' : plen.toNat < 2 ^ 60 := hsm
      have hlenN : plen.toNat = e.toNat - s.toNat := by
        rw [← hleq, hlenv, hs0v, hs1v, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hse)]
      have hcopy := hxT hfbt
      simp only [hcidv, toNat_ofNat_lt _ hcid, hCc, copyC, List.map_cons, List.map_nil, h2, h3, h4, hs0v,
        hzv] at hcopy
      have hbytes := hcopy (by omega) (by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
      refine ⟨v', by simp [JList.firstAt, hv'], ?_⟩
      rw [← hsb, ← hlenN, hbytes]
      rfl

/-! ## 5. The strings a path leads to, concatenated -/

theorem utf8_append (a b : Bytes) (ha : Utf8 a) (hb : Utf8 b) : Utf8 (a ++ b) := by
  unfold Utf8 utf8Run at *
  rw [List.foldl_append, ha]; exact hb

theorem textAt_cons_str (v : JVal) (rest : JList) (p : List PathSeg) (s : Bytes)
    (h : v.at? p = some (.str s)) : (JList.cons v rest).textAt p = s ++ rest.textAt p := by
  simp [JList.textAt, h]

theorem textAt_cons_other (v : JVal) (rest : JList) (p : List PathSeg)
    (h : ∀ s, v.at? p ≠ some (.str s)) : (JList.cons v rest).textAt p = rest.textAt p := by
  cases hv : v.at? p with
  | none => simp [JList.textAt, hv]
  | some x =>
    cases x with
    | str s => exact absurd hv (h s)
    | null => simp [JList.textAt, hv]
    | bool b => simp [JList.textAt, hv]
    | num l => simp [JList.textAt, hv]
    | arr xs => simp [JList.textAt, hv]
    | obj ms => simp [JList.textAt, hv]

def textProg (id copyId : Nat) (fids : List Nat) : SemM (W .u64) := do
  let c ← arg0W
  let tpos ← arg1W
  let bb ← carryInW 0
  let ts ← carryInW 1
  let l ← constW limit
  requireLtW tpos l
  let cell ← consReadW c.toConsPtr
  let isNil ← isZeroW cell.1
  let r ← pathW bb fids cell.1
  let found ← neZeroW r
  let r1 ← addKW r 1#64
  let kc ← consReadW r1.toConsPtr
  let c4 ← constW 4#64
  let isStr0 ← eqW kc.1 c4
  let isStr ← andW found isStr0
  let span ← consReadW r.toConsPtr
  let s1 ← addKW span.1 1#64
  let len0 ← subW span.2 span.1
  let len ← subKW len0 2#64
  let z ← constW 0#64
  let n ← muxW isStr len z
  let cid ← constW (BitVec.ofNat 64 copyId)
  let _x ← withGuard isStr (callW cid s1 tpos [bb, ts, len])
  let t1 ← addW tpos n
  let cons ← notW isNil
  let sid ← constW (BitVec.ofNat 64 id)
  let r2 ← withGuard cons (callW sid cell.2 t1 [bb, ts])
  muxW isNil tpos r2

def textSrc (id copyId : Nat) (fk : List (Nat × Bytes)) : SemSrc :=
  SemM.regionC id "text_at" 1 2 (textProg id copyId (fk.map (·.1)))

/-- `text_at` for `path` on `(cell, tpos)`, carried `[bb, ts]`. -/
def textC (path : List PathSeg) : RegionContract
  | mem, c, tpos, [bb, ts], ret => ∀ xs, LTree mem bb xs c →
    tpos.toNat ≤ ret.toNat ∧
      streamBytes mem ts tpos.toNat (ret.toNat - tpos.toNat) = esc (xs.textAt path) ∧
      Utf8 (xs.textAt path)
  | _, _, _, _, _ => True

theorem text_satisfies (book : SemBook) (id copyId : Nat) (hid : id < 2 ^ 64) (hcid : copyId < 2 ^ 64)
    (fk : List (Nat × Bytes)) (C : BookContracts book)
    (hfk : ∀ p ∈ fk, p.1 < 2 ^ 64 ∧ C p.1 = findC p.2)
    (hC : C id = textC (keyPath fk)) (hCc : C copyId = copyC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (textSrc id copyId fk) := by
  refine region2 book sponge C id "text_at" _ ?_
  intro mem a0 a1 bb ts V es h0 h1 h2 h3
  simp only [textProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hposlt⟩
  have hpos : a1.toNat < 2 ^ 60 := by
    have := hposlt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro cell n3 _ _ ⟨hn3, hc0, hc1, hcT, _⟩
  obtain ⟨hc0v, hc1v⟩ := hcT rfl
  change V cell.1.id = (mem (V 0)).1 at hc0v
  change V cell.2.id = (mem (V 0)).2 at hc1v
  rw [h0] at hc0v hc1v
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n4 _ _ ⟨hn4, hisNil, _, hisNilv⟩
  refine (bwp_pathW fk cell.1 _ _ hfk (by dsimp only; omega) (by omega)).step ?_
  intro r n5 _ _ ⟨hn5, hr, hr0, hrn⟩
  simp only [h2] at hrn
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro found n6 _ _ ⟨hn6, hfound, _, hfoundv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro r1 n7 _ _ ⟨hn7, hr1id, _, hr1v⟩
  refine (bwp_consReadW (p := r1.toConsPtr) (by exact hr1id)).step ?_
  intro kc n8 _ _ ⟨hn8, hk0, hk1, hkT, _⟩
  obtain ⟨hk0v, _⟩ := hkT rfl
  change V kc.1.id = (mem (V r1.id)).1 at hk0v
  rw [hr1v] at hk0v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c4 n9 _ _ ⟨hn9, hc4, _, hc4v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isStr0 n10 _ _ ⟨hn10, hisStr0, _, hisStr0v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro isStr n11 _ _ ⟨hn11, hisStr, _, hisStrv⟩
  refine (bwp_consReadW (p := r.toConsPtr) (by show r.id < _; omega)).step ?_
  intro span n12 _ _ ⟨hn12, hs0, hs1, hsT, _⟩
  obtain ⟨hs0v, hs1v⟩ := hsT rfl
  change V span.1.id = (mem (V r.id)).1 at hs0v
  change V span.2.id = (mem (V r.id)).2 at hs1v
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro s1 n13 _ _ ⟨hn13, hs1id, _, hs1wv⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro len0 n14 _ _ ⟨hn14, hlen0, _, hlen0v⟩
  refine (SemBWP.of_semWP (wp_subKW (by omega))).step ?_
  intro len n15 _ _ ⟨hn15, hlen, _, hlenv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n16 _ _ ⟨hn16, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro nn n17 _ _ ⟨hn17, hnn, _, hnnv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n18 _ _ ⟨hn18, hcid', _, hcidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by dsimp only; omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro x n19 _ hn19 hx hxT _
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro t1 n20 _ _ ⟨hn20, ht1, _, ht1v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n21 _ _ ⟨hn21, hcons, _, hconsv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n22 _ _ ⟨hn22, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> (dsimp only; omega)) ?_
  intro r2 n23 _ hn23 hr2 hr2T _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by dsimp only; omega) (by omega))).weaken ?_
  intro ret n24 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro xs hxs
  simp only [h1] at hretv ht1v
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc0v]
  rw [hretv]
  cases xs with
  | nil =>
    unfold LTree at hxs
    rw [iteT (by rw [hnilb]; simpa using hxs)]
    exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, rfl⟩
  | cons v rest =>
    unfold LTree at hxs
    obtain ⟨hnode, hvt, hrest⟩ := hxs
    have hnb : (V isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hnode
    have hcb : (V cons.id).getLsbD 0 = true := by rw [hconsv, not_bit, hnb]; rfl
    rw [iteF (by rw [hnb]; decide)]
    obtain ⟨hr1, hr2⟩ := hrn (by rw [hc0v]; exact hnode) v (by rw [hc0v]; exact hvt)
    have hfb : (V found.id).getLsbD 0 = decide (V r.id ≠ 0#64) := by rw [hfoundv, maskOf_getLsbD_zero]
    have hsb' : (V isStr.id).getLsbD 0 = (decide (V r.id ≠ 0#64) && decide (V kc.1.id = 4#64)) := by
      rw [hisStrv, BitVec.getLsbD_and, hfb, hisStr0v, maskOf_getLsbD_zero, hc4v]
    have hcall := hr2T hcb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, textC, List.map_cons, List.map_nil, h2, h3, hc1v, ht1v]
      at hcall
    obtain ⟨hle, hbytes, hutf⟩ := hcall rest hrest
    -- the element adds a string, or nothing
    have hother : (V isStr.id).getLsbD 0 = false → (∀ s, v.at? (keyPath fk) ≠ some (.str s)) →
        a1.toNat ≤ (V r2.id).toNat ∧
          streamBytes mem ts a1.toNat ((V r2.id).toNat - a1.toNat) =
            esc ((JList.cons v rest).textAt (keyPath fk)) ∧
          Utf8 ((JList.cons v rest).textAt (keyPath fk)) := by
      intro hsf hno
      have hn0 : V nn.id = 0#64 := by rw [hnnv, iteF (by rw [hsf]; decide), hzv]
      rw [hn0, BitVec.add_zero] at hle hbytes
      rw [textAt_cons_other v rest _ hno]
      exact ⟨hle, hbytes, hutf⟩
    by_cases hrz : V r.id = 0#64
    · exact hother (by rw [hsb']; simp [hrz]) (fun s h => by rw [hr2 hrz] at h; cases h)
    · obtain ⟨v', hv', ht'⟩ := hr1 hrz
      obtain ⟨c', s, e, hm, hm1, hse, he, hsb⟩ := tree_ser mem bb v' _ ht'
      have hkind : V kc.1.id = BitVec.ofNat 64 (kindOf v') := by rw [hk0v, hm1]
      by_cases hk4 : kindOf v' = 4
      · obtain ⟨st, rfl⟩ := (kindOf_str v').mp hk4
        have hst : (V isStr.id).getLsbD 0 = true := by rw [hsb', hkind, hk4]; simp [hrz]
        unfold Tree at ht'
        obtain ⟨hust, _⟩ := ht'
        rw [hm] at hs0v hs1v
        simp only at hs0v hs1v
        have he' : e.toNat < 2 ^ 60 := he
        simp only [ser] at hsb
        obtain ⟨L, hL⟩ : ∃ L, L = (esc st).length := ⟨_, rfl⟩
        have hspan : e.toNat - s.toNat = 1 + (L + 1) := by
          have := congrArg List.length hsb
          rw [streamBytes_length] at this
          simp only [List.length_cons, List.length_append, List.length_nil] at this
          omega
        have hmid : streamBytes mem bb (s.toNat + 1) L = esc st := by
          rw [hspan, streamBytes_add, streamBytes_add] at hsb
          have h0 : streamBytes mem bb s.toNat 1 ++ (streamBytes mem bb (s.toNat + 1) L ++
              streamBytes mem bb (s.toNat + 1 + L) 1) = [34] ++ (esc st ++ [34]) := hsb
          have h1 := (List.append_inj h0 (by simp [streamBytes_length])).2
          exact (List.append_inj h1 (by rw [streamBytes_length, hL])).1
        have hlenN : (V len.id).toNat = L := by
          rw [hlenv, hlen0v, hs0v, hs1v]
          have h1 : (e - s).toNat = e.toNat - s.toNat :=
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hse)
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; show 2 ≤ _; omega), h1]
          show e.toNat - s.toNat - 2 = L
          omega
        have hs1N : (V s1.id).toNat = s.toNat + 1 := by
          rw [hs1wv, hs0v]; exact toNat_addK _ 1 (by omega)
        have hcopy := hxT hst
        simp only [hcidv, toNat_ofNat_lt _ hcid, hCc, copyC, List.map_cons, List.map_nil, h1, h2, h3]
          at hcopy
        rw [hs1N, hlenN] at hcopy
        have hcp := hcopy (by omega) (by omega)
        rw [hmid] at hcp
        have hnn' : V nn.id = V len.id := by rw [hnnv, iteT hst]
        have ht1N : (a1 + V nn.id).toNat = a1.toNat + L := by
          rw [hnn', toNat_add_lt _ _ (by omega), hlenN]
        rw [ht1N] at hle hbytes
        rw [textAt_cons_str v rest _ st hv', esc_append]
        refine ⟨by omega, ?_, utf8_append _ _ hust hutf⟩
        rw [show (V r2.id).toNat - a1.toNat = L + ((V r2.id).toNat - (a1.toNat + L)) by omega,
          streamBytes_add, ← hcp, hbytes]
      · have hne : BitVec.ofNat 64 (kindOf v') ≠ 4#64 := by
          intro h
          have h' := congrArg BitVec.toNat h
          rw [toNat_ofNat_lt _ (by have := kindOf_le v'; omega)] at h'
          exact hk4 h'
        exact hother (by rw [hsb', hkind]; simp [hne]) (fun s h => by
          rw [hv'] at h
          exact hk4 ((kindOf_str v').mpr ⟨s, Option.some.inj h⟩))

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.copy_satisfies PanZk.WitnessedCall.Resp.find_satisfies
  PanZk.WitnessedCall.Resp.first_satisfies PanZk.WitnessedCall.Resp.text_satisfies

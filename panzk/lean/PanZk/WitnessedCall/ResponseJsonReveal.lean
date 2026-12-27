import PanZk.WitnessedCall.ResponsePath
import PanZk.WitnessedCall.RecordContracts
import PanZk.WitnessedCall.RequestRegions

/-! # `PanZk.WitnessedCall.ResponseJsonReveal` — reveals of a JSON document at declared paths

A JSON-document call reveals values at the paths its template declares: each shown (a verifier is
told the value) or committed (told a 32-byte commitment). The paths and the values are data, so
the book digests them into the response's part of the call's root, which a verifier recomputes
from the public paths and values.

* `pathDigest H z path`: four zero words for the empty path; `H (H (segWords z s) ‖ rest)` for a
  step `s` and the rest's digest, where `segWords z (.key k) = [1, 0, 0, 0] ‖ VC(z, esc k)` (the
  key's escaped bytes committed under the 32 bytes `z`, as four little-endian words) and
  `segWords z (.idx i) = [2, i, 0, 0, 0, 0, 0, 0]`.
* `revChain H z items`: four zero words for none; `H (H (pathDigest H z p ‖ VC(salt, ser w)) ‖ rest)`
  for a reveal of the value `w` at the path `p` under the 32-byte `salt`.
* `path_digest` on `(path cell, 0)`, carried `[ps, zs]`: returns the hash record of
  `pathDigest H (32 bytes at zs) path` for every path the cells hold (`digestC`).
* `json_reveals` on `(reveal cell, node)`, carried `[bb, zs]`: a reveal cell is `(path cell, next)`
  then `(salt cell, path stream)`, the list ending at cell `0`. For each reveal it follows the
  path (`json_path`), commits the canonical serialization of the value it leads to under the
  reveal's 32 salt bytes (`val_commit`), digests the path (`path_digest`), and returns the hash
  record of `revChain` of the reveals (`revealsC`). -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text
open PanZk.WitnessedCall.RecordBook (Hash8 spongeOf)

set_option autoImplicit false

/-! ## 1. The digests -/

/-- The eight words a path step is hashed from. -/
def segWords (z : Bytes) : PathSeg → List (BitVec 64)
  | .key k => [1#64, 0#64, 0#64, 0#64] ++ leWords4 (valueCommitBytes z (esc k))
  | .idx i => [2#64, BitVec.ofNat 64 i, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- The digest of a path. -/
def pathDigest (H : Hash8) (z : Bytes) : List PathSeg → List (BitVec 64)
  | [] => List.replicate 4 0#64
  | s :: rest => H (H (segWords z s) ++ pathDigest H z rest)

/-- The chain of a list of reveals: each a path, the value at it and the salt of its commitment. -/
def revChain (H : Hash8) (z : Bytes) : List (List PathSeg × JVal × Bytes) → List (BitVec 64)
  | [] => List.replicate 4 0#64
  | (p, w, salt) :: rest => H (H (pathDigest H z p ++ leWords4 (valueCommitBytes salt (ser w))) ++ revChain H z rest)

theorem shrU4_eq (x : BitVec 64) : x >>> (4 : UInt8).toNat = BitVec.ofNat 64 (x.toNat / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt _ (by have := x.isLt; omega)]
  rfl

theorem and15_toNat (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 :=
  and_low_toNat x 4 (by decide)

theorem digest_words (mem : Heap) (out : BitVec 64) (a b c d : BitVec 64)
    (h0 : mem out = (a, b)) (h1 : mem (out ^^^ 1#64) = (c, d)) : digestAt mem out = [a, b, c, d] := by
  show [(mem out).1, (mem out).2, (mem (out ^^^ 1#64)).1, (mem (out ^^^ 1#64)).2] = _
  rw [h0, h1]

/-! ## 2. `path_digest` -/

def digestProg (commitId id : Nat) : SemM (W .u64) := do
  let p ← arg0W
  let ps ← carryInW 0
  let zs ← carryInW 1
  let pc ← consReadW p.toConsPtr
  let p1 ← addKW p 1#64
  let sg ← consReadW p1.toConsPtr
  let done ← isZeroW pc.1
  let more ← notW done
  let k1 ← constW 1#64
  let isKey ← eqW pc.1 k1
  let k2 ← constW 2#64
  let isIdx ← eqW pc.1 k2
  let o1 ← orW done isKey
  let o2 ← orW o1 isIdx
  requireW o2
  let lim ← constW limit
  let aOk ← ltW sg.1 lim
  let l40 ← constW (BitVec.ofNat 64 (2 ^ 40))
  let bOk ← ltW sg.2 l40
  let kb ← andW aOk bOk
  let nk ← notW isKey
  let okK ← orW nk kb
  requireW okK
  let q ← shrW sg.1 4
  let pq ← addW ps q
  let k15 ← constW 15#64
  let lo ← andW sg.1 k15
  let z ← constW 0#64
  let cid ← constW (BitVec.ofNat 64 commitId)
  let vc ← withGuard isKey (callW cid pq sg.2 [lo, zs] >>= fun ret => hashReadW ret.toHashPtr)
  let x1 ← muxW isIdx sg.1 z
  let y0 ← muxW isKey vc.1 z
  let y1 ← muxW isKey vc.2.1 z
  let y2 ← muxW isKey vc.2.2.1 z
  let y3 ← muxW isKey vc.2.2.2 z
  let sh ← hash8W pc.1 x1 z z y0 y1 y2 y3
  let sid ← constW (BitVec.ofNat 64 id)
  let rw ← withGuard more (callW sid pc.2 z [ps, zs] >>= fun ret => hashReadW ret.toHashPtr)
  let h ← hash8W sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 rw.1 rw.2.1 rw.2.2.1 rw.2.2.2
  let r0 ← muxW done z h.1
  let r1 ← muxW done z h.2.1
  let r2 ← muxW done z h.2.2.1
  let r3 ← muxW done z h.2.2.2
  let out ← hashAllocW r0 r1 r2 r3
  pure out.fromHashPtr

def digestSrc (commitId id : Nat) : SemSrc := SemM.regionC id "path_digest" 1 2 (digestProg commitId id)

/-- `path_digest` on `(p, _)`, carried `[ps, zs]`: for every path the cells at `p` hold, the
returned record holds its digest under the 32 bytes at `zs`. -/
def digestC (H : Hash8) : RegionContract
  | mem, p, _, [ps, zs], ret => ∀ path, PathAt mem ps p path →
      digestAt mem ret = pathDigest H (streamBytes mem zs 0 32) path
  | _, _, _, _, _ => True

theorem digest_satisfies (book : SemBook) (H : Hash8) (commitId id : Nat) (hcid : commitId < 2 ^ 64)
    (hid : id < 2 ^ 64) (C : BookContracts book) (hCc : C commitId = commitC) (hC : C id = digestC H) :
    RegionSatisfiesContract book (spongeOf H) C (digestSrc commitId id) := by
  refine region2 book (spongeOf H) C id "path_digest" (digestProg commitId id) ?_
  intro mem a0 a1 ps zs V es h0 h1 h2 h3
  simp only [digestProg, arg0W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro pc n1 _ _ ⟨hn1, hpc0, hpc1, hpcT, _⟩
  obtain ⟨hpc0v, hpc1v⟩ := hpcT rfl
  change V pc.1.id = (mem (V 0)).1 at hpc0v
  change V pc.2.id = (mem (V 0)).2 at hpc1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro p1 n2 _ _ ⟨hn2, hp1, _, hp1v⟩
  refine (bwp_consReadW (p := p1.toConsPtr) (by exact hp1)).step ?_
  intro sg n3 _ _ ⟨hn3, hsg0, hsg1, hsgT, _⟩
  obtain ⟨hsg0v, hsg1v⟩ := hsgT rfl
  change V sg.1.id = (mem (V p1.id)).1 at hsg0v
  change V sg.2.id = (mem (V p1.id)).2 at hsg1v
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro done n4 _ _ ⟨hn4, hdone, _, hdonev⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro more n5 _ _ ⟨hn5, hmore, _, hmorev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k1 n6 _ _ ⟨hn6, hk1, _, hk1v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isKey n7 _ _ ⟨hn7, hisKey, _, hisKeyv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k2 n8 _ _ ⟨hn8, hk2, _, hk2v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro isIdx n9 _ _ ⟨hn9, hisIdx, _, hisIdxv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o1 n10 _ _ ⟨hn10, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o2 n11 _ _ ⟨hn11, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n12 _ _ ⟨hn12, _, hreqTag⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro lim n13 _ _ ⟨hn13, hlim, _, hlimv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro aOk n14 _ _ ⟨hn14, haOk, _, haOkv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l40 n15 _ _ ⟨hn15, hl40, _, hl40v⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro bOk n16 _ _ ⟨hn16, hbOk, _, hbOkv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro kb n17 _ _ ⟨hn17, hkb, _, hkbv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nk n18 _ _ ⟨hn18, hnk, _, hnkv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro okK n19 _ _ ⟨hn19, hokK, _, hokKv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n20 _ _ ⟨hn20, _, hreqKey⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro q n21 _ _ ⟨hn21, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_addW (by first | omega | (dsimp only; omega)) (by omega))).step ?_
  intro pq n22 _ _ ⟨hn22, hpq, _, hpqv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k15 n23 _ _ ⟨hn23, hk15, _, hk15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n24 _ _ ⟨hn24, hlo, _, hlov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n25 _ _ ⟨hn25, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n26 _ _ ⟨hn26, hcidw, _, hcidv⟩
  refine bwp_guardCallHash (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro vc n27 _ hn27 hvc0 hvc1 hvc2 hvc3 hvcT
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro x1 n28 _ _ ⟨hn28, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y0 n29 _ _ ⟨hn29, hy0, _, hy0v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y1 n30 _ _ ⟨hn30, hy1, _, hy1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y2 n31 _ _ ⟨hn31, hy2, _, hy2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y3 n32 _ _ ⟨hn32, hy3, _, hy3v⟩
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro sh n33 _ _ ⟨hn33, hsh0, hsh1, hsh2, hsh3, hshT⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n34 _ _ ⟨hn34, hsid, _, hsidv⟩
  refine bwp_guardCallHash (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro rw n35 _ hn35 hrw0 hrw1 hrw2 hrw3 hrwT
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro h n36 _ _ ⟨hn36, hh0, hh1, hh2, hh3, hhT⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r0 n37 _ _ ⟨hn37, hr0, _, hr0v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r1 n38 _ _ ⟨hn38, hr1, _, hr1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r2 n39 _ _ ⟨hn39, hr2, _, hr2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r3 n40 _ _ ⟨hn40, hr3, _, hr3v⟩
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro out n41 _ _ ⟨hn41, hout, houtT, _⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  intro path hpa
  simp only [h0] at hpc0v hpc1v hp1v
  rw [hp1v] at hsg0v hsg1v
  have hdoneb : (V done.id).getLsbD 0 = decide ((mem a0).1 = 0#64) := by
    rw [hdonev, maskOf_getLsbD_zero, hpc0v]
  have hkeyb : (V isKey.id).getLsbD 0 = decide ((mem a0).1 = 1#64) := by
    rw [hisKeyv, maskOf_getLsbD_zero, hpc0v, hk1v]
  have hidxb : (V isIdx.id).getLsbD 0 = decide ((mem a0).1 = 2#64) := by
    rw [hisIdxv, maskOf_getLsbD_zero, hpc0v, hk2v]
  obtain ⟨hm0, hm1⟩ := houtT rfl
  show digestAt mem (V out.id) = _
  rw [digest_words mem _ _ _ _ _ hm0 hm1, hr0v, hr1v, hr2v, hr3v]
  match path, hpa with
  | [], hp =>
    have hdt : (V done.id).getLsbD 0 = true := by rw [hdoneb]; simpa [PathAt] using hp
    simp only [hdt, ↓reduceIte, hzv]
    rfl
  | s :: rest, hp =>
    -- one step and the rest
    have htag : (mem a0).1 ≠ 0#64 := by
      cases s with
      | key k => obtain ⟨ht, _⟩ := hp; rw [ht]; decide
      | idx i => obtain ⟨ht, _⟩ := hp; rw [ht]; decide
    have hdf : (V done.id).getLsbD 0 = false := by rw [hdoneb]; simpa using htag
    have hmt : (V more.id).getLsbD 0 = true := by rw [hmorev, not_bit, hdf]; rfl
    have hrest : PathAt mem ps (mem a0).2 rest := by
      cases s with
      | key k => exact hp.2.2
      | idx i => exact hp.2.2
    obtain ⟨ret', hret', hrw⟩ := hrwT hmt
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, digestC, List.map_cons, List.map_nil, h2, h3, hpc1v] at hret'
    have hrestD := hret' rest hrest
    have hsp := hhT rfl
    have hsp' : [V h.1.id, V h.2.1.id, V h.2.2.1.id, V h.2.2.2.id] =
        H [V sh.1.id, V sh.2.1.id, V sh.2.2.1.id, V sh.2.2.2.id, V rw.1.id, V rw.2.1.id, V rw.2.2.1.id,
          V rw.2.2.2.id] := by
      simpa [spongeOf] using hsp
    have hs1 := hshT rfl
    have hs1' : [V sh.1.id, V sh.2.1.id, V sh.2.2.1.id, V sh.2.2.2.id] =
        H [V pc.1.id, V x1.id, V z.id, V z.id, V y0.id, V y1.id, V y2.id, V y3.id] := by
      simpa [spongeOf] using hs1
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]
    rw [hsp']
    show H ([V sh.1.id, V sh.2.1.id, V sh.2.2.1.id, V sh.2.2.2.id] ++
      [V rw.1.id, V rw.2.1.id, V rw.2.2.1.id, V rw.2.2.2.id]) = _
    rw [hs1', hrw]
    show H (H _ ++ digestAt mem ret') = _
    rw [hrestD]
    simp only [pathDigest]
    congr 2
    congr 1
    -- the step's eight words
    cases s with
    | key k =>
      obtain ⟨ht, hkey, _⟩ := hp
      have hkt : (V isKey.id).getLsbD 0 = true := by rw [hkeyb, ht]; decide
      have hif : (V isIdx.id).getLsbD 0 = false := by rw [hidxb, ht]; decide
      have hreqb := hreqKey rfl
      rw [hokKv, BitVec.getLsbD_or, hnkv, not_bit, hkt, hkbv, BitVec.getLsbD_and, haOkv, hbOkv,
        maskOf_getLsbD_zero, maskOf_getLsbD_zero, hsg0v, hsg1v, hlimv, hl40v, limit_toNat,
        toNat_ofNat_lt _ (by decide)] at hreqb
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hreqb
      obtain ⟨ha, hb⟩ := hreqb
      obtain ⟨ret, hcom, hvw⟩ := hvcT hkt
      simp only [hcidv, toNat_ofNat_lt _ hcid, hCc, commitC, List.map_cons, List.map_nil, hpqv, hlov,
        hsg1v, h3, hqv, hk15v, h2] at hcom
      rw [shrU4_eq, hsg0v, and15_toNat] at hcom
      have hc := hcom (by omega) hb
      rw [← streamBytes_cell, hkey] at hc
      rw [hpc0v, ht, hx1v, iteF (by rw [hif]; decide), hzv, hy0v, hy1v, hy2v, hy3v, iteT hkt, iteT hkt,
        iteT hkt, iteT hkt]
      show [1#64, 0#64, 0#64, 0#64, V vc.1.id, V vc.2.1.id, V vc.2.2.1.id, V vc.2.2.2.id] = segWords _ (.key k)
      rw [hvw, hc]
      simp only [segWords, List.cons_append, List.nil_append]
    | idx i =>
      obtain ⟨ht, hidx, _⟩ := hp
      have hkf : (V isKey.id).getLsbD 0 = false := by rw [hkeyb, ht]; decide
      have hit : (V isIdx.id).getLsbD 0 = true := by rw [hidxb, ht]; decide
      rw [hpc0v, ht, hx1v, iteT hit, hsg0v, hzv, hy0v, hy1v, hy2v, hy3v, iteF (by rw [hkf]; decide),
        iteF (by rw [hkf]; decide), iteF (by rw [hkf]; decide), iteF (by rw [hkf]; decide), hzv]
      simp only [segWords, ← hidx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## 3. `json_reveals` -/

def revealsProg (pathId digestId commitId id : Nat) : SemM (W .u64) := do
  let r ← arg0W
  let node ← arg1W
  let bb ← carryInW 0
  let zs ← carryInW 1
  let done ← isZeroW r
  let more ← notW done
  let rc ← consReadW r.toConsPtr
  let r1 ← addKW r 1#64
  let sc ← consReadW r1.toConsPtr
  let z ← constW 0#64
  let pid ← constW (BitVec.ofNat 64 pathId)
  let w ← withGuard more (callW pid node rc.1 [bb, sc.2])
  let ext ← consReadW w.toConsPtr
  let len ← subW ext.2 ext.1
  let l40 ← constW (BitVec.ofNat 64 (2 ^ 40))
  let lok ← ltW len l40
  let okl ← orW done lok
  requireW okl
  let q ← shrW ext.1 4
  let pq ← addW bb q
  let k15 ← constW 15#64
  let lo ← andW ext.1 k15
  let did ← constW (BitVec.ofNat 64 digestId)
  let pd ← withGuard more (callW did rc.1 z [sc.2, zs] >>= fun ret => hashReadW ret.toHashPtr)
  let cid ← constW (BitVec.ofNat 64 commitId)
  let vc ← withGuard more (callW cid pq len [lo, sc.1] >>= fun ret => hashReadW ret.toHashPtr)
  let h1 ← hash8W pd.1 pd.2.1 pd.2.2.1 pd.2.2.2 vc.1 vc.2.1 vc.2.2.1 vc.2.2.2
  let sid ← constW (BitVec.ofNat 64 id)
  let rest ← withGuard more (callW sid rc.2 node [bb, zs] >>= fun ret => hashReadW ret.toHashPtr)
  let h2 ← hash8W h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 rest.1 rest.2.1 rest.2.2.1 rest.2.2.2
  let o0 ← muxW done z h2.1
  let o1 ← muxW done z h2.2.1
  let o2 ← muxW done z h2.2.2.1
  let o3 ← muxW done z h2.2.2.2
  let out ← hashAllocW o0 o1 o2 o3
  pure out.fromHashPtr

def revealsSrc (pathId digestId commitId id : Nat) : SemSrc :=
  SemM.regionC id "json_reveals" 1 2 (revealsProg pathId digestId commitId id)

/-- A reveal as `json_reveals` establishes it of the value `v`: the path leads to the value, the
salt is 32 bytes, and the salt, the value's serialization and the path are bytes. -/
def ItemOk (v : JVal) (it : List PathSeg × JVal × Bytes) : Prop :=
  v.at? it.1 = some it.2.1 ∧ it.2.2.length = 32 ∧ ByteRange it.2.2 ∧ ByteRange (ser it.2.1) ∧ PathOk it.1

/-- Executable check for `ItemOk`. -/
def checkItemOk (v : JVal) (it : List PathSeg × JVal × Bytes) : Bool :=
  (match v.at? it.1 with
   | some w => jvalEqb w it.2.1
   | none => false) &&
  decide (it.2.2.length = 32) &&
  it.2.2.all (fun b => decide (b < 256)) &&
  (ser it.2.1).all (fun b => decide (b < 256)) &&
  checkPathOk it.1

theorem checkItemOk_ok {v : JVal} {it : List PathSeg × JVal × Bytes}
    (h : checkItemOk v it = true) : ItemOk v it := by
  simp only [checkItemOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hat, hlen⟩, hbr1⟩, hbr2⟩, hpath⟩ := h
  refine ⟨?_, hlen, fun b hb => hbr1 b hb, fun b hb => hbr2 b hb, checkPathOk_ok hpath⟩
  cases hq : v.at? it.1 with
  | none => simp [hq] at hat
  | some w =>
    rw [hq] at hat
    dsimp only at hat
    exact congrArg some (jvalEqb_eq hat)

/-- `json_reveals` on `(r, node)`, carried `[bb, zs]`: for the value `v` the node holds, the reveal
list at `r` names values of `v` at paths, each under 32 salt bytes, and the returned record holds
their chain under the 32 bytes at `zs`. -/
def revealsC (H : Hash8) : RegionContract
  | mem, _r, node, [bb, zs], ret => ∀ v, Tree mem bb v node →
      ∃ items : List (List PathSeg × JVal × Bytes), (∀ it ∈ items, ItemOk v it) ∧
        digestAt mem ret = revChain H (streamBytes mem zs 0 32) items
  | _, _, _, _, _ => True

theorem reveals_satisfies (book : SemBook) (H : Hash8) (pathId digestId commitId id : Nat)
    (hpid : pathId < 2 ^ 64) (hdid : digestId < 2 ^ 64) (hcid : commitId < 2 ^ 64) (hid : id < 2 ^ 64)
    (C : BookContracts book) (hCp : C pathId = pathC) (hCd : C digestId = digestC H) (hCc : C commitId = commitC)
    (hC : C id = revealsC H) :
    RegionSatisfiesContract book (spongeOf H) C (revealsSrc pathId digestId commitId id) := by
  refine region2 book (spongeOf H) C id "json_reveals" (revealsProg pathId digestId commitId id) ?_
  intro mem a0 a1 bb zs V es h0 h1 h2 h3
  simp only [revealsProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_isZeroW (by dsimp only; omega))).step ?_
  intro done n1 _ _ ⟨hn1, hdone, _, hdonev⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro more n2 _ _ ⟨hn2, hmore, _, hmorev⟩
  refine (bwp_consReadW (by show 0 < _; omega)).step ?_
  intro rc n3 _ _ ⟨hn3, hrc0, hrc1, hrcT, _⟩
  obtain ⟨hrc0v, hrc1v⟩ := hrcT rfl
  change V rc.1.id = (mem (V 0)).1 at hrc0v
  change V rc.2.id = (mem (V 0)).2 at hrc1v
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro r1 n4 _ _ ⟨hn4, hr1, _, hr1v⟩
  refine (bwp_consReadW (p := r1.toConsPtr) (by exact hr1)).step ?_
  intro sc n5 _ _ ⟨hn5, hsc0, hsc1, hscT, _⟩
  obtain ⟨hsc0v, hsc1v⟩ := hscT rfl
  change V sc.1.id = (mem (V r1.id)).1 at hsc0v
  change V sc.2.id = (mem (V r1.id)).2 at hsc1v
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n6 _ _ ⟨hn6, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pid n7 _ _ ⟨hn7, hpidw, _, hpidv⟩
  refine bwp_guardCall (by omega) (by omega) (by first | omega | (dsimp only; omega)) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro w n8 _ hn8 hw hwT _
  refine (bwp_consReadW (p := w.toConsPtr) (by exact hw)).step ?_
  intro ext n9 _ _ ⟨hn9, hext0, hext1, hextT, _⟩
  obtain ⟨hext0v, hext1v⟩ := hextT rfl
  change V ext.1.id = (mem (V w.id)).1 at hext0v
  change V ext.2.id = (mem (V w.id)).2 at hext1v
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro len n10 _ _ ⟨hn10, hlen, _, hlenv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l40 n11 _ _ ⟨hn11, hl40, _, hl40v⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro lok n12 _ _ ⟨hn12, hlok, _, hlokv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro okl n13 _ _ ⟨hn13, hokl, _, hoklv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n14 _ _ ⟨hn14, _, hreqL⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro q n15 _ _ ⟨hn15, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_addW (by first | omega | (dsimp only; omega)) (by omega))).step ?_
  intro pq n16 _ _ ⟨hn16, hpq, _, hpqv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k15 n17 _ _ ⟨hn17, hk15, _, hk15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n18 _ _ ⟨hn18, hlo, _, hlov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro did n19 _ _ ⟨hn19, hdidw, _, hdidv⟩
  refine bwp_guardCallHash (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro pd n20 _ hn20 hpd0 hpd1 hpd2 hpd3 hpdT
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n21 _ _ ⟨hn21, hcidw, _, hcidv⟩
  refine bwp_guardCallHash (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro vc n22 _ hn22 hvc0 hvc1 hvc2 hvc3 hvcT
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro h1w n23 _ _ ⟨hn23, hh10, hh11, hh12, hh13, hh1T⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n24 _ _ ⟨hn24, hsid, _, hsidv⟩
  refine bwp_guardCallHash (by omega) (by omega) (by omega) (by first | omega | (dsimp only; omega)) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro rest n25 _ hn25 hre0 hre1 hre2 hre3 hreT
  refine (bwp_hash8W (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).step ?_
  intro h2w n26 _ _ ⟨hn26, hh20, hh21, hh22, hh23, hh2T⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro o0 n27 _ _ ⟨hn27, ho0, _, ho0v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro o1 n28 _ _ ⟨hn28, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro o2 n29 _ _ ⟨hn29, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro o3 n30 _ _ ⟨hn30, ho3, _, ho3v⟩
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro out n31 _ _ ⟨hn31, hout, houtT, _⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  -- the contract
  intro v hv
  obtain ⟨hm0, hm1⟩ := houtT rfl
  show ∃ items, _ ∧ digestAt mem (V out.id) = _
  rw [digest_words mem _ _ _ _ _ hm0 hm1, ho0v, ho1v, ho2v, ho3v]
  have hdoneb : (V done.id).getLsbD 0 = decide (a0 = 0#64) := by rw [hdonev, maskOf_getLsbD_zero, h0]
  by_cases hr0 : a0 = 0#64
  · -- no reveal remains
    have hdt : (V done.id).getLsbD 0 = true := by rw [hdoneb]; simpa using hr0
    simp only [hdt, ↓reduceIte, hzv]
    exact ⟨[], fun _ h => by simp at h, rfl⟩
  have hdf : (V done.id).getLsbD 0 = false := by rw [hdoneb]; simpa using hr0
  have hmt : (V more.id).getLsbD 0 = true := by rw [hmorev, not_bit, hdf]; rfl
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  simp only [h0] at hrc0v hrc1v hr1v
  rw [hr1v] at hsc0v hsc1v
  -- the path and the value it leads to
  have hpc := hwT hmt
  simp only [hpidv, toNat_ofNat_lt _ hpid, hCp, pathC, List.map_cons, List.map_nil, h1, hrc0v, h2,
    hsc1v] at hpc
  obtain ⟨path, wv, hpa, hat, hwt⟩ := hpc v hv
  obtain ⟨c, s, e, hse, _, hle, helt, hbytes⟩ := tree_ser mem _ wv _ hwt
  rw [hse] at hext0v hext1v
  have hlenN : (V len.id).toNat = e.toNat - s.toNat := by
    rw [hlenv, hext1v, hext0v, BitVec.toNat_sub]
    simp only [posLimit] at helt
    rw [show 2 ^ 64 - s.toNat + e.toNat = 2 ^ 64 + (e.toNat - s.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hl40 : e.toNat - s.toNat < 2 ^ 40 := by
    have h := hreqL rfl
    rw [hoklv, BitVec.getLsbD_or, hdf, Bool.false_or, hlokv, maskOf_getLsbD_zero, hl40v, hlenN,
      toNat_ofNat_lt _ (by decide)] at h
    exact of_decide_eq_true h
  -- the value's commitment
  obtain ⟨cret, hcom, hvw⟩ := hvcT hmt
  simp only [hcidv, toNat_ofNat_lt _ hcid, hCc, commitC, List.map_cons, List.map_nil, hpqv, hlov, hsc0v,
    hqv, hk15v, h2] at hcom
  rw [hext0v, shrU4_eq, and15_toNat, hlenN] at hcom
  have hc := hcom (Nat.mod_lt _ (by decide)) hl40
  rw [← streamBytes_cell, hbytes] at hc
  -- the path's digest
  obtain ⟨dret, hdig, hpw⟩ := hpdT hmt
  simp only [hdidv, toNat_ofNat_lt _ hdid, hCd, digestC, List.map_cons, List.map_nil, hrc0v, hsc1v,
    h3] at hdig
  have hpdw := hdig path hpa
  -- the rest
  obtain ⟨rret, hrest, hrw⟩ := hreT hmt
  simp only [hsidv, toNat_ofNat_lt _ hid, hC, revealsC, List.map_cons, List.map_nil, hrc1v, h1, h2,
    h3] at hrest
  obtain ⟨items, hitems, hchain⟩ := hrest v hv
  -- the two hashes
  have hs1 := hh1T rfl
  have hs1' : [V h1w.1.id, V h1w.2.1.id, V h1w.2.2.1.id, V h1w.2.2.2.id] =
      H ([V pd.1.id, V pd.2.1.id, V pd.2.2.1.id, V pd.2.2.2.id] ++
        [V vc.1.id, V vc.2.1.id, V vc.2.2.1.id, V vc.2.2.2.id]) := by
    simpa [spongeOf] using hs1
  have hs2 := hh2T rfl
  have hs2' : [V h2w.1.id, V h2w.2.1.id, V h2w.2.2.1.id, V h2w.2.2.2.id] =
      H ([V h1w.1.id, V h1w.2.1.id, V h1w.2.2.1.id, V h1w.2.2.2.id] ++
        [V rest.1.id, V rest.2.1.id, V rest.2.2.1.id, V rest.2.2.2.id]) := by
    simpa [spongeOf] using hs2
  refine ⟨(path, wv, streamBytes mem (mem (a0 + 1#64)).1 0 32) :: items, ?_, ?_⟩
  · intro it hit
    simp only [List.mem_cons] at hit
    rcases hit with rfl | hit
    · exact ⟨hat, streamBytes_length _ _ _ _, streamBytes_byteRange _ _ _ _,
        hbytes ▸ streamBytes_byteRange _ _ _ _, pathOk_of_pathAt mem _ path _ hpa⟩
    · exact hitems it hit
  · rw [hs2', hs1', hpw, hvw, hrw]
    show H (H (digestAt mem dret ++ digestAt mem cret) ++ digestAt mem rret) = _
    rw [hpdw, hchain]
    have hcw : digestAt mem cret = leWords4 (valueCommitBytes (streamBytes mem (mem (a0 + 1#64)).1 0 32) (ser wv)) :=
      hc
    rw [hcw]
    rfl

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.digest_satisfies PanZk.WitnessedCall.Resp.reveals_satisfies
  PanZk.WitnessedCall.Resp.checkItemOk_ok

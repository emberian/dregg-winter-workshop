import PanZk.Zkvm.TransparentOpeningScan

/-! # A later stage's leaf chain

A later stage's leaf chain (`leafSrc`, its lanes `leafProg`) starts at lane `0` with no previous
query consumed and no sent symbol read. Lane `j` starts at a block boundary of the previous stage's
strictly increasing query list (the cells `pPrev + i`, `i < K'`): every query before its `pp` has a
smaller shift than the query at `pp`. Its scan (`TransparentOpeningScan.scan_fill`) consumes exactly
the block of queries with the shift `q` of the one at `pp`, which leaves the next boundary, and its
symbols are `fill`'s over the fiber of `q`.

`leaf_chain` (by `SpTri.region_ind`): every status-`0` record of the chain from such a lane `j`
returns the count of the distinct shifts `D` of the previous list, the stage's sent-symbol count is
`|D| 2^k - K'`, and lane `j + i` holds the `(j + i)`-th distinct shift in its query cell, its leaf
(`2^h + q` and the digest of its fiber's words) in the queue and its fiber's fold in the fold table, the
fibers being the pieces of `fill` over the fibers of `D` from `j`. -/

namespace PanZk.Zkvm.TransparentOpeningLaterChain

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentOpeningSound (advVal extW tabVal)
open PanZk.Zkvm.TransparentOpeningLeaf (scanW scanW_length LeafLane leafSrc_eq tri_leafProg)
open PanZk.Zkvm.TransparentOpeningScan (Pn knownFrom block symsOf ScanAt scan_fill dedup_block chunks_append
  ofNat_toNat64)
open PanZk.Zkvm.TransparentOpeningClimb (digW Ids shl2_ofNat)
open PanZk.Zkvm.TransparentOpeningSponge (stAfter)
open PanZk.Zkvm.TransparentOpeningFold (chalArr)
open PanZk.Zkvm.TransparentOpeningQuery (CalledR)
open Dsig.Spine.BinPcsVerify (E Subspaces fill dedupSorted chunks foldFiber)
open Dsig.Piop.CommRingOps (zero)

set_option autoImplicit false

/-! ## The previous list and its shifts -/

/-- The previous stage's queries from `pp` to `K`. -/
def prevFrom (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev : BitVec 64) (K pp : Nat) : List Nat :=
  (List.range' pp (K - pp)).map (Pn H pPrev)

/-- The positions of the fibers of the queries `qs`, `2^k` each. -/
def fibPos (k : Nat) (qs : List Nat) : List Nat := qs.flatMap fun q => block (q * 2 ^ k) (2 ^ k)

theorem dedupSorted_cons (a : Nat) : ∀ l : List Nat, ∃ t, dedupSorted (a :: l) = a :: t
  | [] => ⟨[], by simp [dedupSorted]⟩
  | b :: l => by
    by_cases h : a = b
    · subst h
      obtain ⟨t, ht⟩ := dedupSorted_cons a l
      exact ⟨t, by rw [dedupSorted, ite_eq_left (by simp), ht]⟩
    · exact ⟨_, by rw [dedupSorted, ite_eq_right (by simpa using h)]⟩

theorem prevFrom_split (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev : BitVec 64) (K pp pp' : Nat) (h1 : pp ≤ pp')
    (h2 : pp' ≤ K) : prevFrom H pPrev K pp = (List.range' pp (pp' - pp)).map (Pn H pPrev) ++ prevFrom H pPrev K pp' := by
  obtain ⟨d, rfl⟩ : ∃ d, pp' = pp + d := ⟨pp' - pp, by omega⟩
  unfold prevFrom
  rw [← List.map_append, show pp + d - pp = d by omega, List.range'_append_1,
    show d + (K - (pp + d)) = K - pp by omega]

theorem prevFrom_cons (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev : BitVec 64) (K pp : Nat) (h : pp < K) :
    prevFrom H pPrev K pp = Pn H pPrev pp :: prevFrom H pPrev K (pp + 1) := by
  unfold prevFrom
  rw [show K - pp = (K - (pp + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem shr_mono (k a b : Nat) (h : a ≤ b) : a >>> k ≤ b >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right h

theorem shr_of_block (k q x : Nat) (h1 : q * 2 ^ k ≤ x) (h2 : x < q * 2 ^ k + 2 ^ k) : x >>> k = q := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)

theorem shr_lt (k h x : Nat) (hx : x < 2 ^ (h + k)) : x >>> k < 2 ^ h := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact hx

theorem shr_mul_le (k x : Nat) : (x >>> k) * 2 ^ k ≤ x := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_mul_le_self _ _

theorem lt_shr_succ (k x : Nat) : x < (x >>> k) * 2 ^ k + 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow]
  have := Nat.lt_div_mul_add (a := x) (Nat.two_pow_pos k)
  exact this

theorem prevFrom_pairwise (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev : BitVec 64) (K pp : Nat)
    (hinc : ∀ i i', i < i' → i' < K → Pn H pPrev i < Pn H pPrev i') :
    (prevFrom H pPrev K pp).Pairwise (· < ·) := by
  unfold prevFrom
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range' (s := pp) (n := K - pp)).imp_of_mem fun {a b} _ hb hab => hinc a b hab ?_
  have := List.mem_range'_1.mp hb
  omega

theorem shifts_sorted (k : Nat) (l : List Nat) (h : l.Pairwise (· < ·)) : (l.map (· >>> k)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact h.imp fun hab => shr_mono k _ _ (Nat.le_of_lt hab)

theorem mem_prevFrom (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev : BitVec 64) (K pp x : Nat) :
    x ∈ prevFrom H pPrev K pp ↔ ∃ i, pp ≤ i ∧ i < K ∧ Pn H pPrev i = x := by
  unfold prevFrom
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_range'_1.mp hi
    exact ⟨i, by omega, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩

#assert_std_axioms dedupSorted_cons prevFrom_split prevFrom_cons shr_mono shr_of_block shr_lt shr_mul_le lt_shr_succ
  prevFrom_pairwise shifts_sorted mem_prevFrom

/-! ## The chain -/

/-- The leaf-address word `((tree mod 256) << 56) xor q` a later stage's lane hashes after its
symbols' words. -/
def addrWord (tree q : Nat) : BitVec 64 := BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ BitVec.ofNat 64 q

/-- Lane `i`'s query, queue item and fold for the query `q` and fiber `Y`: the stage's query list
holds `q` at `pL + i`; queue item `i` (four cells from `pQ + 4 i`) is `2^h + q` and the first `st.dw`
lanes of the sponge, under `0x1A`, over the words `ws` of `Y`'s symbols (five each) and the leaf
address word; and the fold-table cell (`pFo + 3 q` on the last stage, else `pFo + 3 i`) holds
`Y`'s fold. -/
def LaneOk (H : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (st : QpStage) (tree : Nat) (last : Bool)
    (pL pQ pFo : BitVec 64) (i q : Nat) (Y : List E) : Prop :=
  (H (pL + BitVec.ofNat 64 i)).1.toNat = q ∧
  (cellWord H (pQ + BitVec.ofNat 64 (4 * i)) 0).toNat = 2 ^ st.h + q ∧
  (∃ ws : List (BitVec 64), ws.length = 5 * 2 ^ st.k ∧ Y = symsOf ws (2 ^ st.k) ∧
    (digW st.dw fun m => cellWord H (pQ + BitVec.ofNat 64 (4 * i)) (1 + m)) =
      digW st.dw (stAfter (ws ++ [addrWord tree q]) 0x1A ((ws ++ [addrWord tree q]).length / 17 + 1)
        ((ws ++ [addrWord tree q]).length / 17 + 1))) ∧
  tabVal H pFo (if last then q else i) = foldFiber tws (chalArr (heapStream H 0#64) st) q st.k st.step Y

/-- **What a status-`0` record of a later stage's leaf chain establishes**, with the previous
count `kp` and the carried pointers fixed: when it starts lane `j` at a block boundary `pp` (below
`K'`, the distinct shifts from `j` on those of the previous queries from `pp` on, `ep + pp = j 2^k`),
it returns the count of the distinct shifts `D`, the sent-symbol count `nExt` is `|D| 2^k - K'`, at
least `ep`, and every lane from `j` meets `LaneOk` with its fiber the piece of `fill` over the
fibers of `D` from `j`. -/
def LeafG (H : BitVec 64 → BitVec 64 × BitVec 64) (tws : Subspaces) (st : QpStage) (tree : Nat) (last : Bool)
    (kp pPrev pF pL pExt pQ nExt pFo : BitVec 64) (ext : List E) (r : SRec) : Prop :=
  r.arg1 = kp → r.carry.drop 2 = [pPrev, pF, pL, pExt, pQ, nExt, pFo] →
  let K := kp.toNat
  let j := r.arg0.toNat
  let pp := (r.carry.getD 0 0#64).toNat
  let ep := (r.carry.getD 1 0#64).toNat
  let D := dedupSorted ((prevFrom H pPrev K 0).map (· >>> st.k))
  pp < K → (∀ i < pp, Pn H pPrev i < (Pn H pPrev pp >>> st.k) * 2 ^ st.k) →
  D.drop j = dedupSorted ((prevFrom H pPrev K pp).map (· >>> st.k)) → ep + pp = j * 2 ^ st.k →
  r.ret.toNat = D.length ∧ nExt.toNat + K = D.length * 2 ^ st.k ∧ ep ≤ nExt.toNat ∧
    ∀ i < D.length - j, LaneOk H tws st tree last pL pQ pFo (j + i) (D.getD (j + i) 0)
      ((chunks (2 ^ st.k) (fill (fibPos st.k (D.drop j)) (knownFrom H pPrev pF K pp) (ext.drop ep))).getD i [])

theorem srl_toNat (k : Nat) (hk : k < 64) (x : BitVec 64) :
    ((PanZk.Zkvm.WordCompile.ShiftOp.srl k.toUInt8).eval x).toNat = x.toNat >>> k := by
  have hu : k.toUInt8.toNat = k := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, hu, show ¬ (k ≥ 64) by omega, ↓reduceIte,
    BitVec.toNat_ushiftRight]

theorem sll_toNat (k : Nat) (hk : k < 64) (x : BitVec 64) (hx : x.toNat * 2 ^ k < 2 ^ 64) :
    ((PanZk.Zkvm.WordCompile.ShiftOp.sll k.toUInt8).eval x).toNat = x.toNat * 2 ^ k := by
  have hu : k.toUInt8.toNat = k := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, hu, show ¬ (k ≥ 64) by omega, ↓reduceIte,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hx

theorem block_drop_all (Q N : Nat) : (block Q N).drop N = [] := by
  simp [block]

#assert_std_axioms srl_toNat sll_toNat block_drop_all

attribute [local irreducible] SP.regionC in
/-- **A later stage's leaf chain.** In a book whose sources with the id `rid` are the leaf region of
stage `tree`, with the previous stage's `K'` queries strictly increasing and below `2^(h + k)`
(`h + k ≤ 56`) and `ext` the stage's sent symbols (`nExt` of them, five words each from the word
`2 pExt + 5 e`), every status-`0` record of the chain meets `LeafG`: each lane's run gives
`LeafLane` (`tri_leafProg`), its scan `scan_fill`, and the lane it calls the rest
(`SpTri.region_ind`). -/
theorem leaf_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (rid tree : Nat) (tws : Subspaces)
    (st : QpStage) (last : Bool) (hab : st.ab.length = st.k) (hhk : st.h + st.k ≤ 56) (hdw : st.dw ≤ 6)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = leafSrc rid tree tws st last {})
    (kp pPrev pF pL pExt pQ nExt pFo : BitVec 64) (ext : List E)
    (hext : ∀ e < ext.length, ext.getD e zero = extW (heapStream heap 0#64)
      ((((PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval pExt).toNat + 5 * e) % 2 ^ 64))
    (hextl : ext.length = nExt.toNat)
    (hinc : ∀ i i', i < i' → i' < kp.toNat → Pn heap pPrev i < Pn heap pPrev i')
    (hPlt : ∀ i < kp.toNat, Pn heap pPrev i < 2 ^ (st.h + st.k)) :
    ∀ r : SRec, BookSem b heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r → r.region = BitVec.ofNat 64 rid →
      r.status = 0#64 → LeafG heap tws st tree last kp pPrev pF pL pExt pQ nExt pFo ext r := by
  -- the distinct shifts
  obtain ⟨D, hDdef⟩ : ∃ D, D = dedupSorted ((prevFrom heap pPrev kp.toNat 0).map (· >>> st.k)) := ⟨_, rfl⟩
  have hDinc : D.Pairwise (· < ·) :=
    hDdef ▸ SemVmTranscript.dedupSorted_lt _ (shifts_sorted _ _ (prevFrom_pairwise heap pPrev kp.toNat 0 hinc))
  have hDlt : ∀ x ∈ D, x < 2 ^ st.h := fun x hx => by
    rw [hDdef] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((SemVmTranscript.dedupSorted_mem _ _).mp hx)
    obtain ⟨i, -, hi, rfl⟩ := (mem_prevFrom heap pPrev kp.toNat 0 _).mp hy
    exact shr_lt _ _ _ (hPlt i hi)
  have hDlen : D.length ≤ 2 ^ st.h := by
    have := PanZk.Zkvm.TransparentOpeningClimb.increasing_length (2 ^ st.h) D 0 (Nat.zero_le _)
      ((Dsig.Spine.BinPcsPaths.increasing_iff D).mpr hDinc) fun x hx => ⟨Nat.zero_le _, hDlt x hx⟩
    omega
  have h56 : 2 ^ (st.h + st.k) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hhk
  have hDk : D.length * 2 ^ st.k ≤ 2 ^ 56 := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ hDlen) (by rw [← Nat.pow_add]; exact h56)
  refine region_ind b heap _ rid s!"binpcs_leaf{tree}" 1 9 (PanZk.Zkvm.SemVmQueryPhase.leafProg rid tree tws st last {})
    (fun src hs hid => (hsrc src hs hid).trans (leafSrc_eq _ _ _ _ _ _)) _ ?_
  intro r _ _ hcl E hE1 hE2 _ _ hIH htri
  let Hin : Prop := ∀ i < 2 + 9, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨a, _, _, ⟨hlane, hin⟩, hret⟩ := htri (fun n _ => Ids (List.range 11) n ∧ Hin)
    (fun a _ _ => LeafLane E tws st tree rid last (E.w a) ∧ Hin)
    (tri_frame E (tri_leafProg E hE2 rid tree tws st last hab (by omega) hdw) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  intro harg1 hcarry
  dsimp only
  rw [← hDdef]
  intro hpp hbd hD hep
  -- the lane's inputs
  have hw : ∀ i < 9, E.w (2 + i) = r.carry.getD i 0#64 := fun i hi => by
    rw [hin (2 + i) (by omega), getD_append_ge _ _ _ _ (by simp), show 2 + i - [r.arg0, r.arg1].length = i by simp]
  have hc : ∀ i < 7, r.carry.getD (2 + i) 0#64 = [pPrev, pF, pL, pExt, pQ, nExt, pFo].getD i 0#64 := fun i hi => by
    rw [← hcarry, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h1 : E.w 1 = kp := by rw [hin 1 (by omega), ← harg1]; rfl
  have h2 : E.w 2 = r.carry.getD 0 0#64 := hw 0 (by omega)
  have h3 : E.w 3 = r.carry.getD 1 0#64 := hw 1 (by omega)
  have h4 : E.w 4 = pPrev := by rw [hw 2 (by omega), hc 0 (by omega)]; rfl
  have h5 : E.w 5 = pF := by rw [hw 3 (by omega), hc 1 (by omega)]; rfl
  have h6 : E.w 6 = pL := by rw [hw 4 (by omega), hc 2 (by omega)]; rfl
  have h7 : E.w 7 = pExt := by rw [hw 5 (by omega), hc 3 (by omega)]; rfl
  have h8 : E.w 8 = pQ := by rw [hw 6 (by omega), hc 4 (by omega)]; rfl
  have h9 : E.w 9 = nExt := by rw [hw 7 (by omega), hc 5 (by omega)]; rfl
  have h10 : E.w 10 = pFo := by rw [hw 8 (by omega), hc 6 (by omega)]; rfl
  unfold LeafLane at hlane
  dsimp only at hlane
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hret, hE1] at hlane
  generalize hppb : r.carry.getD 0 0#64 = ppb at hlane hpp hbd hD hep ⊢
  generalize hepb : r.carry.getD 1 0#64 = epb at hlane hep ⊢
  generalize hjb : r.arg0 = jb at hlane hD hep ⊢
  obtain ⟨hlq, hitem0, hitemd, hfold, hmore, hfin⟩ := hlane
  -- the query and its fiber
  have hppK : ppb.toNat < kp.toNat := hpp
  have ha : (heap (pPrev + ppb)).1.toNat = Pn heap pPrev ppb.toNat := by unfold Pn; rw [ofNat_toNat64]
  generalize hqv : (PanZk.Zkvm.WordCompile.ShiftOp.srl st.k.toUInt8).eval (heap (pPrev + ppb)).1 = q at hlq hitem0 hitemd hfold hmore hfin
  have hqN : q.toNat = Pn heap pPrev ppb.toNat >>> st.k := by
    rw [← hqv, srl_toNat _ (by omega), ha]
  have hPpp := hPlt _ hppK
  have hqh : q.toNat < 2 ^ st.h := by rw [hqN]; exact shr_lt _ _ _ hPpp
  have hqk : q.toNat * 2 ^ st.k < 2 ^ 64 := by
    have : q.toNat * 2 ^ st.k < 2 ^ st.h * 2 ^ st.k := Nat.mul_lt_mul_of_pos_right hqh (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at this; omega
  generalize hqkv : (PanZk.Zkvm.WordCompile.ShiftOp.sll st.k.toUInt8).eval q = qk at hmore hfin hitemd hfold
  have hqkN : qk.toNat = q.toNat * 2 ^ st.k := by rw [← hqkv, sll_toNat _ (by omega) _ hqk]
  -- D from lane j
  obtain ⟨tl, htl⟩ := dedupSorted_cons (Pn heap pPrev ppb.toNat >>> st.k)
    ((prevFrom heap pPrev kp.toNat (ppb.toNat + 1)).map (· >>> st.k))
  have hDj : D.drop jb.toNat = q.toNat :: tl := by
    rw [hD, prevFrom_cons _ _ _ _ hppK, List.map_cons, htl, hqN]
  have hjD : jb.toNat < D.length := by
    have : D.drop jb.toNat ≠ [] := by rw [hDj]; simp
    simpa using this
  have hDget : D.getD jb.toNat 0 = q.toNat := by
    rw [List.getD_eq_getElem?_getD, ← Nat.add_zero jb.toNat, ← List.getElem?_drop, hDj]; rfl
  have hDtl : D.drop (jb.toNat + 1) = tl := by rw [← List.tail_drop, hDj]; rfl
  have htlgt : ∀ x ∈ tl, q.toNat < x := by
    have hp : (D.drop jb.toNat).Pairwise (· < ·) := hDinc.drop
    rw [hDj] at hp
    exact (List.pairwise_cons.mp hp).1
  -- the scan
  have hlo : ∀ i, ppb.toNat ≤ i → i < kp.toNat → qk.toNat ≤ Pn heap pPrev i := fun i hi1 hi2 => by
    rw [hqkN, hqN]
    refine Nat.le_trans (shr_mul_le _ _) ?_
    rcases Nat.eq_or_lt_of_le hi1 with h | h
    · exact Nat.le_of_eq (by rw [h])
    · exact Nat.le_of_lt (hinc _ _ h hi2)
  have hrest : ∀ y ∈ fibPos st.k tl, qk.toNat + 2 ^ st.k ≤ y := fun y hy => by
    obtain ⟨q', hq', hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hy'
    have := htlgt q' hq'
    rw [hqkN]
    have : (q.toNat + 1) * 2 ^ st.k ≤ q' * 2 ^ st.k := Nat.mul_le_mul_right _ this
    rw [Nat.succ_mul] at this
    omega
  have hjlt : jb.toNat + 1 ≤ D.length := hjD
  have hepb : epb.toNat + 2 ^ st.k < 2 ^ 64 := by
    have : (jb.toNat + 1) * 2 ^ st.k ≤ D.length * 2 ^ st.k := Nat.mul_le_mul_right _ hjlt
    rw [Nat.succ_mul] at this
    omega
  have hS := scan_fill heap pPrev pF ((PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval pExt) kp qk ppb epb ext
    (fibPos st.k tl) (2 ^ st.k) (by
      have : (q.toNat + 1) * 2 ^ st.k ≤ 2 ^ st.h * 2 ^ st.k := Nat.mul_le_mul_right _ hqh
      rw [← Nat.pow_add, Nat.succ_mul] at this
      rw [hqkN]; omega) hepb (Nat.le_of_lt hppK)
    (fun i i' _ h h' => hinc i i' h h') hlo hrest hext (2 ^ st.k) (Nat.le_refl _)
  generalize hSv : scanW heap pPrev pF ((PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval pExt) kp qk ppb epb (2 ^ st.k) = S
    at hS hmore hfin hitemd hfold
  obtain ⟨hs1, hs2, hs3, hs3', hs4, hs5, hs6⟩ := hS
  -- the block and the next boundary
  have hblk : ∀ i, ppb.toNat ≤ i → i < S.1.toNat → Pn heap pPrev i >>> st.k = q.toNat := fun i hi1 hi2 =>
    shr_of_block _ _ _ (by rw [← hqkN]; exact hlo i hi1 (by omega)) (by rw [← hqkN]; exact hs4 i hi1 hi2)
  have hpp' : ppb.toNat < S.1.toNat := by
    refine Nat.lt_of_not_le fun hn => ?_
    have := hs5 ppb.toNat (by omega) hppK
    have := lt_shr_succ st.k (Pn heap pPrev ppb.toNat)
    rw [← hqN, ← hqkN] at this
    omega
  have hnext : dedupSorted ((prevFrom heap pPrev kp.toNat ppb.toNat).map (· >>> st.k)) =
      q.toNat :: dedupSorted ((prevFrom heap pPrev kp.toNat S.1.toNat).map (· >>> st.k)) := by
    rw [prevFrom_split _ _ _ _ _ (Nat.le_of_lt hpp') hs2, List.map_append]
    refine dedup_block _ _ _ (by simp; omega) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      have := List.mem_range'_1.mp hi
      exact hblk i (by omega) (by omega)
    · cases hK : prevFrom heap pPrev kp.toNat S.1.toNat with
      | nil => rw [hK] at hx; simp at hx
      | cons y l =>
        rw [hK] at hx
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hy : y ∈ prevFrom heap pPrev kp.toNat S.1.toNat := by rw [hK]; exact List.mem_cons_self
        obtain ⟨i, hi1, hi2, rfl⟩ := (mem_prevFrom _ _ _ _ _).mp hy
        have := hs5 i hi1 hi2
        rw [hqkN] at this
        have h' : (q.toNat + 1) * 2 ^ st.k ≤ Pn heap pPrev i := by rw [Nat.succ_mul]; omega
        rw [Nat.shiftRight_eq_div_pow]
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr h'
  have hDtl' : tl = dedupSorted ((prevFrom heap pPrev kp.toNat S.1.toNat).map (· >>> st.k)) := by
    have := hDj
    rw [hD, hnext] at this
    exact (List.cons.inj this).2.symm
  -- the lane's fiber
  have hSl : S.2.2.length = 5 * 2 ^ st.k := by rw [← hSv, scanW_length]
  have hfibs : fibPos st.k (D.drop jb.toNat) = block qk.toNat (2 ^ st.k) ++ fibPos st.k tl := by
    rw [hDj, fibPos, List.flatMap_cons, ← hqkN]; rfl
  have hlane0 : LaneOk heap tws st tree last pL pQ pFo jb.toNat q.toNat (symsOf S.2.2 (2 ^ st.k)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ofNat_toNat64, hlq]
    · have hqa : pQ + jb <<< 2 = pQ + BitVec.ofNat 64 (4 * jb.toNat) := by rw [shl2_ofNat]
      rw [hqa] at hitem0
      rw [hitem0, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 2 ^ st.h < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega))]
      have : 2 ^ st.h ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hqa : pQ + jb <<< 2 = pQ + BitVec.ofNat 64 (4 * jb.toNat) := by rw [shl2_ofNat]
      rw [hqa] at hitemd
      refine ⟨S.2.2, hSl, rfl, ?_⟩
      rw [hitemd]
      unfold addrWord
      rw [ofNat_toNat64]
    · have hF := hfold hqh
      unfold tabVal
      rw [TransparentOpeningStage0.shl1_add] at hF
      unfold symsOf
      cases last
      · simpa using hF
      · simpa using hF
  -- the next lane, or the end of the chain
  by_cases hm : S.1.toNat < kp.toNat
  · obtain ⟨f, rep, hmem, hst0, hret0⟩ := hmore hm
    have hG := hIH _ _ _ _ _ _ hmem rfl hst0
    rw [hret0] at hG
    have hj1 : (jb + 1#64).toNat = jb.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      have : 2 ^ st.h ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hbd' : ∀ i < S.1.toNat, Pn heap pPrev i < (Pn heap pPrev S.1.toNat >>> st.k) * 2 ^ st.k := by
      intro i hi
      by_cases hi' : i < ppb.toNat
      · have h1' := hbd i hi'
        have h2' : Pn heap pPrev ppb.toNat >>> st.k < Pn heap pPrev S.1.toNat >>> st.k := by
          rw [← hqN]
          have := hs5 _ (Nat.le_refl _) hm
          rw [hqkN] at this
          rw [Nat.shiftRight_eq_div_pow]
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [Nat.succ_mul]; omega)
        have : (Pn heap pPrev ppb.toNat >>> st.k + 1) * 2 ^ st.k ≤ (Pn heap pPrev S.1.toNat >>> st.k) * 2 ^ st.k :=
          Nat.mul_le_mul_right _ h2'
        rw [Nat.succ_mul] at this
        omega
      · have h1' := hs4 i (by omega) hi
        have := hs5 _ (Nat.le_refl _) hm
        have h3' := shr_mul_le st.k (Pn heap pPrev S.1.toNat)
        have : qk.toNat + 2 ^ st.k ≤ (Pn heap pPrev S.1.toNat >>> st.k) * 2 ^ st.k := by
          rw [hqkN]
          have hq1 : q.toNat + 1 ≤ Pn heap pPrev S.1.toNat >>> st.k := by
            rw [Nat.shiftRight_eq_div_pow]
            exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [Nat.succ_mul]; rw [hqkN] at this; omega)
          have := Nat.mul_le_mul_right (2 ^ st.k) hq1
          rw [Nat.succ_mul] at this
          omega
        omega
    obtain ⟨g1, g2, g3, g4⟩ := hG rfl rfl hm hbd' (by
        rw [← hDdef]
        show D.drop (jb + 1#64).toNat = _
        rw [hj1, hDtl, hDtl']; rfl) (by
        show S.2.1.toNat + S.1.toNat = (jb + 1#64).toNat * 2 ^ st.k
        rw [hj1, Nat.succ_mul]; omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at g1 g2 g3 g4
    rw [← hDdef] at g1 g2 g4
    have hfill : fill (fibPos st.k (D.drop jb.toNat)) (knownFrom heap pPrev pF kp.toNat ppb.toNat) (ext.drop epb.toNat) =
        symsOf S.2.2 (2 ^ st.k) ++ fill (fibPos st.k (D.drop (jb.toNat + 1))) (knownFrom heap pPrev pF kp.toNat S.1.toNat)
          (ext.drop S.2.1.toNat) := by
      rw [hfibs, hs6 (by rw [hextl]; omega), block_drop_all, List.nil_append, hDtl]
    refine ⟨g1, g2, by omega, fun i hi => ?_⟩
    rw [hfill, chunks_append _ (Nat.two_pow_pos _) _ _ (by simp [symsOf])]
    rcases i with _ | i
    · rw [Nat.add_zero, hDget]
      exact hlane0
    · have := g4 i (by rw [hj1]; omega)
      rw [hj1] at this
      rw [show jb.toNat + (i + 1) = jb.toNat + 1 + i by omega]
      exact this
  · obtain ⟨hnE, hr⟩ := hfin hm
    have hSK : S.1.toNat = kp.toNat := by omega
    have htl0 : tl = [] := by
      rw [hDtl', hSK]
      simp [prevFrom, dedupSorted]
    have hDl : D.length = jb.toNat + 1 := by
      have := hDtl
      rw [htl0, List.drop_eq_nil_iff] at this
      omega
    have hj1 : (jb + 1#64).toNat = jb.toNat + 1 := by
      have : 2 ^ st.h ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine ⟨by rw [hr, hj1, hDl], ?_, ?_, fun i hi => ?_⟩
    · rw [← hnE, hDl, Nat.succ_mul]; omega
    · rw [← hnE]; omega
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [hfibs, hs6 (by rw [hextl, ← hnE]; exact Nat.le_refl _), block_drop_all, List.nil_append, htl0, hSK]
      simp only [fibPos, List.flatMap_nil]
      rw [show fill [] (knownFrom heap pPrev pF kp.toNat kp.toNat) (ext.drop S.2.1.toNat) = [] from rfl, List.append_nil,
        show symsOf S.2.2 (2 ^ st.k) = symsOf S.2.2 (2 ^ st.k) ++ [] by simp,
        chunks_append _ (Nat.two_pow_pos _) _ _ (by simp [symsOf])]
      rw [Nat.add_zero, hDget]
      exact hlane0

#assert_std_axioms leaf_chain

/-- **A later stage's leaf chain from lane `0`.** For the record of the chain's first lane (lane
`0`, the previous count `K'`, no query consumed, no symbol read), with the previous stage's queries
the list `Lp` in the cells `pPrev + i` (strictly increasing, nonempty, below `2^(h + k)`) and its
folds the table at `pF`: with `L` the deduplicated shifts of `Lp`, the chain returns `|L|`, the
stage sends `|L| 2^k - K'` symbols, and lane `i` meets `LaneOk` for `L[i]` and the `i`-th piece of
`fill` over the fibers of `L` from the previous queries and folds and the sent symbols. -/
theorem leaf_chain0 (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (rid tree : Nat) (tws : Subspaces)
    (st : QpStage) (last : Bool) (hab : st.ab.length = st.k) (hhk : st.h + st.k ≤ 56) (hdw : st.dw ≤ 6)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = leafSrc rid tree tws st last {})
    (kp pPrev pF pL pExt pQ nExt pFo : BitVec 64) (ext : List E)
    (hext : ∀ e < ext.length, ext.getD e zero = extW (heapStream heap 0#64)
      ((((PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval pExt).toNat + 5 * e) % 2 ^ 64))
    (hextl : ext.length = nExt.toNat) (Lp : List Nat) (hLp : Lp.length = kp.toNat)
    (hcell : ∀ i < kp.toNat, Pn heap pPrev i = Lp.getD i 0) (hinc : Lp.Pairwise (· < ·))
    (hlt : ∀ x ∈ Lp, x < 2 ^ (st.h + st.k)) (hK : 0 < kp.toNat) (f ret fuel : BitVec 64)
    (hrec : BookSem b heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F)
      ⟨BitVec.ofNat 64 rid, 0#64, kp, f, ret, fuel, 0#64, [0#64, 0#64, pPrev, pF, pL, pExt, pQ, nExt, pFo]⟩) :
    ret.toNat = (dedupSorted (Lp.map (· >>> st.k))).length ∧
      nExt.toNat + kp.toNat = (dedupSorted (Lp.map (· >>> st.k))).length * 2 ^ st.k ∧
      ∀ i < (dedupSorted (Lp.map (· >>> st.k))).length, LaneOk heap tws st tree last pL pQ pFo i
        ((dedupSorted (Lp.map (· >>> st.k))).getD i 0)
        ((chunks (2 ^ st.k) (fill (fibPos st.k (dedupSorted (Lp.map (· >>> st.k))))
          (Lp.zip ((List.range kp.toNat).map (tabVal heap pF))) ext)).getD i []) := by
  have hLpe : Lp = (List.range kp.toNat).map (Pn heap pPrev) := by
    apply List.ext_getElem (by simp [hLp])
    intro i h1 h2
    have := hcell i (by simpa using h2)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simp [this]
  have hprev : prevFrom heap pPrev kp.toNat 0 = Lp := by
    rw [hLpe]; simp [prevFrom, List.range_eq_range']
  have hknown : knownFrom heap pPrev pF kp.toNat 0 = Lp.zip ((List.range kp.toNat).map (tabVal heap pF)) := by
    rw [hLpe, List.zip_map']; simp [knownFrom, List.range_eq_range']
  have hincP : ∀ i i', i < i' → i' < kp.toNat → Pn heap pPrev i < Pn heap pPrev i' := fun i i' h h' => by
    rw [hcell i (by omega), hcell i' h']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < Lp.length by omega),
      List.getElem?_eq_getElem (show i' < Lp.length by omega), Option.getD_some]
    exact List.pairwise_iff_getElem.mp hinc i i' (by omega) (by omega) h
  have hPlt : ∀ i < kp.toNat, Pn heap pPrev i < 2 ^ (st.h + st.k) := fun i hi => by
    rw [hcell i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hlt _ (List.getElem_mem _)
  have hG := leaf_chain b heap rid tree tws st last hab hhk hdw hsrc kp pPrev pF pL pExt pQ nExt pFo ext hext hextl
    hincP hPlt _ hrec rfl rfl rfl rfl
  have h := hG hK (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat, Nat.zero_mod, List.drop_zero,
    Nat.zero_add, hprev, hknown] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

#assert_std_axioms leaf_chain0

end PanZk.Zkvm.TransparentOpeningLaterChain

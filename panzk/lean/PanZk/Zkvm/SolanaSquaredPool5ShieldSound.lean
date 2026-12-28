-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Shield
import PanZk.Zkvm.SolanaSquaredPool5LegSound
import PanZk.Zkvm.SolanaSquaredBook.Pays
import PanZk.Zkvm.SolanaSquaredBook.Queries

/-!
# What the two-note receiver establishes

The two standard note bodies determine both the signed transaction opening and
the entire new frontier. The two view openings share all fields other than
the note frontier and the rolling window of anchors. The public frame uses
the very amounts and receiver position read from the private heap.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Shield

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg hiding book entryProg emit Published expected book_ids book_entry_sound machine_entry_sound entry_bwp
open PanZk.Zkvm.SortedGapNft
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false
set_option exponentiation.threshold 512

def block (mem : Heap) (i : Nat) := recAt mem (BitVec.ofNat 64 i)

def cm (P : Permutation) (mem : Heap) (base : Nat) : Dg :=
  d50Lo (rawSpec P [(7, [0x01354e50475244#64]), (32, (block mem base).words),
    (32, (block mem (base+2)).words), (32, (block mem (base+4)).words),
    (32, (block mem (base+6)).words)])

def Standard (mem : Heap) (base : Nat) (asset : Word) : Prop :=
  let c := block mem (base+4)
  let d := block mem (base+6)
  block mem base = ⟨asset, 0, 0, 0⟩ ∧ (⟨c.b, c.c, c.d, d.a⟩ : Dg) = Dg.zero

def salt (P : Permutation) (mem : Heap) :=
  hash32FramedSpec P "solana-squared.shield/v1"
    [(64, (cm P mem 806).words ++ (cm P mem 814).words), (8, [(mem 7).1])]

def v5Key (P : Permutation) (mem : Heap) : Dg :=
  hash32FramedSpec P "solana-squared.vk.shielded/v5"
    [(50, Pool5Leg.d50Limbs (readD50 mem 822)), (50, Pool5Leg.d50Limbs (readD50 mem 826)),
     (50, Pool5Leg.d50Limbs (readD50 mem 830)),
     (72, [(mem 7).2, (mem 834).1, (mem 834).2, (mem 835).1, (mem 835).2, 16, 40, 4096, 300]),
     (65, (recAt mem 836).words ++ (recAt mem 838).words ++ [(mem 840).1])]

structure KeyChecked (P : Permutation) (mem : Heap) (args : Dg) : Prop where
  vk : recAt mem 8 = args
  key : v5Key P mem = args
  assetPos : 0 < (mem 7).2.toNat
  floorPos : 0 < (mem 835).1.toNat
  floorLt : (mem 835).1.toNat < 2^62
  way : (mem 840).2 = 1
  tier : (mem 840).1.toNat < 256
  spendCanon : Canonical (readD50 mem 822)
  clearCanon : Canonical (readD50 mem 826)
  poolCanon : Canonical (readD50 mem 830)

structure Opening (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) : Prop where
  tx : Book.chain H [H (salt P mem) Dg.zero, recAt mem 10, recAt mem 2] = recAt mem 0
  chainIn : ChainIn H Q Dg.zero [H (salt P mem) Dg.zero, recAt mem 10, recAt mem 2]
  asked : Q (salt P mem) Dg.zero

/-- Both views use the same committed global tree, pending root and reserves. -/
def view (P : Permutation) (mem : Heap) (front next anchors count : Word) :=
  viewSpec P mem (frontierSpec P mem front next).2 (mem 19).1 (readD50 mem 20)
    (mem 19).2 anchors count (mem 24).1 (mem 24).2 (mem 25).1 (readD50 mem 26)

def pushed (P : Permutation) (mem : Heap) :=
  let next := (mem 18).1
  let first := frontierPushSpec P next (frontierSpec P mem 40 next).1 (cm P mem 806)
  frontierPushSpec P first.1 first.2 (cm P mem 814)

structure Received (P : Permutation) (mem : Heap) (pre : Dg) : Prop where
  before : recAt mem 34 = pre
  presentBound : (mem 25).1.toNat ≤ 1
  anchorsBound : (mem 18).2.toNat ≤ 256
  room : (mem 18).1.toNat + 2 < 4^initialDepth
  rootCanon : Canonical (readD50 mem 20)
  pendingCanon : Canonical (readD50 mem 26)
  preView : view P mem 40 (mem 18).1 292 (mem 18).2 = pre
  nonzero0 : cm P mem 806 ≠ Dg.zero
  nonzero1 : cm P mem 814 ≠ Dg.zero
  next : (pushed P mem).1 = (mem 18).1 + 1 + 1
  grid : (pushed P mem).2 = (frontierSpec P mem 166 (pushed P mem).1).1
  anchor : frontierRootSpec P (pushed P mem).1 (pushed P mem).2 =
    recAt mem (292#64 + ((mem 18).2 <<< 1))
  postView :
    let n := (mem 18).2
    view P mem 166 (pushed P mem).1 (if n = 256 then 294 else 292)
      (if n = 256 then n else n + 1) = recAt mem 16

structure Checked (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) (args pre : Dg) : Prop
    extends KeyChecked P mem args, Opening H Q P mem, Received P mem pre where
  nativeNote : Standard mem 806 0
  assetNote : Standard mem 814 (mem 7).2
  cashPos : 0 < (mem 808).1.toNat
  cashLt : (mem 808).1.toNat < 2^62
  tokenPos : 0 < (mem 816).1.toNat
  tokenLt : (mem 816).1.toNat < 2^62

def expected (mem : Heap) : List Word :=
  [3, (mem 808).1, (mem 816).1] ++ (recAt mem 0).words ++
    [(mem 6).1, (mem 6).2] ++ (recAt mem 2).words ++ (recAt mem 4).words

def Published (mem : Heap) (ret : Word) : Prop :=
  recAt mem (mem ret).1 = recAt mem 16 ∧ outputs mem (mem ret).2 17 = expected mem

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

attribute [local irreducible] hash32FramedSpec rawSpec absorbSpec chunksSpec frontierSpec viewSpec
  frontierPushSpec frontierRootSpec

theorem dgM_bwp (i : Nat) :
    SemBWP mem sponge C V g true n es (dgM i)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = block mem i) := by
  unfold dgM k
  bstep p hp
  refine (readD_bwp (by omega)).weaken ?_
  intro o m _ _ ⟨_, ho, e⟩
  exact ⟨by omega, ho, by rw [e rfl, hp]; rfl⟩

private theorem mapped (V : Nat → Word) (x : DW) :
    x.wires.map (fun w => V w.id) = (x.v V).words := rfl

private theorem mappedNode (V : Nat → Word) (x : Node) :
    (limbs x).map (fun w => V w.id) = Pool5Leg.d50Limbs (x.val V) := rfl

private theorem amount_nat : (BitVec.ofNat 64 amountLimit).toNat = 2^62 := by decide

set_option maxHeartbeats 1800000 in
theorem noteM_bwp (hp : IsPerm P sponge) (base : Nat) {asset zero : Wire}
    (ha : asset.id < n) (hz : zero.id < n) (ez : V zero.id = 0) :
    SemBWP mem sponge C V g true n es (noteM base asset zero) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = cm P mem base ∧ Standard mem base (V asset.id) ∧
      0 < (block mem (base + 2)).a.toNat ∧ (block mem (base + 2)).a.toNat < 2^62) := by
  unfold noteM k
  refine (dgM_bwp _).step ?_
  intro a _ _ _ ⟨_, la, ea⟩
  refine (dgM_bwp _).step ?_
  intro b _ _ _ ⟨_, lb, eb⟩
  refine (dgM_bwp _).step ?_
  intro c _ _ _ ⟨_, lc, ec⟩
  refine (dgM_bwp _).step ?_
  intro d _ _ _ ⟨_, ld, ed⟩
  have ⟨a0,a1,a2,a3⟩ := la
  have ⟨b0,b1,b2,b3⟩ := lb
  have ⟨c0,c1,c2,c3⟩ := lc
  have ⟨d0,d1,d2,d3⟩ := ld
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, assetEq⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, tagEq⟩
  bstep pos hpos
  bstep limW hlim
  bstep bound hbound
  bstep tag htag
  refine (rawM_bwp hp (parts := [(7, [tag]), (32, a.wires), (32, b.wires),
    (32, c.wires), (32, d.wires)]) ?_).step ?_
  · intro p h x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · simp at hx
      subst x
      omega
    all_goals
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
  intro out _ _ _ ⟨_, hout, ev⟩
  refine .pure fun _ _ _ => ⟨by omega, hout.lo, ?_, ?_, ?_, ?_⟩
  · change d50Lo (out.val V) = _
    rw [ev]
    simp only [List.map_cons, List.map_nil, mapped, htag, ea, eb, ec, ed]
    rfl
  · unfold Standard
    rw [← ea, ← ec, ← ed]
    refine ⟨(assetEq rfl).trans ?_, ?_⟩
    · simp only [DW.v, ez]
    · have e := tagEq rfl
      simp only [DW.v, ez] at e
      exact e
  · rw [← eb]
    simp [ez] at hpos
    exact hpos
  · rw [← eb]
    rw [hlim, amount_nat] at hbound
    exact hbound

set_option maxHeartbeats 3500000 in
theorem termsM_bwp (hp : IsPerm P sponge) {asset zero : Wire}
    (h10 : 10 ≤ n) (ha : asset.id < n) (hz : zero.id < n)
    (ea : V asset.id = (mem 7).2) (ez : V zero.id = 0) :
    SemBWP mem sponge C V g true n es (termsM asset zero) (fun _ m _ =>
      n ≤ m ∧ KeyChecked P mem ((dwAt 6).v V)) := by
  unfold termsM k
  bstep a822 ha822
  refine (readNode_bwp (by omega)).step ?_
  intro spend _ _ _ ⟨_, ls, cs, espend⟩
  bstep a826 ha826
  refine (readNode_bwp (by omega)).step ?_
  intro clear _ _ _ ⟨_, lc, cc, eclear⟩
  bstep a830 ha830
  refine (readNode_bwp (by omega)).step ?_
  intro pool _ _ _ ⟨_, lp, cp, epool⟩
  bstep a834 ha834
  bstep slack hslack
  bstep a835 ha835
  bstep fe hfe
  refine (dgM_bwp _).step ?_
  intro verifier _ _ _ ⟨_, lv, ev⟩
  refine (dgM_bwp _).step ?_
  intro exitKey _ _ _ ⟨_, lk, ek⟩
  bstep a840 ha840
  bstep tw htw
  bstep positive hapos
  bstep floorPos hfpos
  bstep limit hlim
  bstep floorLt hflt
  bstep one hone
  bstep way hway
  bstep top htop
  bstep tier hTier
  bstep lo hlo
  bstep hi hhi
  bstep near hnear
  bstep spread hspread
  refine (hash32FramedM_bwp hp "solana-squared.vk.shielded/v5"
    (parts := [(50, limbs spend), (50, limbs clear), (50, limbs pool),
      (72, [asset, slack.1, slack.2, fe.1, fe.2, lo, hi, near, spread]),
      (65, verifier.wires ++ exitKey.wires ++ [tw.1])]) ?_).step ?_
  · intro p h x hx
    have ⟨⟨s0,s1,s2,s3⟩,s4,s5,s6⟩ := ls
    have ⟨⟨c0,c1,c2,c3⟩,c4,c5,c6⟩ := lc
    have ⟨⟨p0,p1,p2,p3⟩,p4,p5,p6⟩ := lp
    have ⟨v0,v1,v2,v3⟩ := lv
    have ⟨k0,k1,k2,k3⟩ := lk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals
      simp only [Pool5Leg.limbs, DW.wires, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      first
      | rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      | rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro vk _ _ _ ⟨_, lvk, evk⟩
  refine (sameD_bwp lvk (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hvk⟩
  bfrag dgM_bwp 8 with hdr ehdr
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hhdr⟩
  dsimp only [W.toConsPtr] at hslack hfe htw
  rw [ha834] at hslack
  rw [ha835] at hfe
  rw [ha840] at htw
  rw [ha822] at espend
  rw [ha826] at eclear
  rw [ha830] at epool
  refine ⟨by omega, ehdr.symm.trans (hhdr rfl), ?_, ?_, ?_, ?_, ?_, ?_,
    espend ▸ cs, eclear ▸ cc, epool ▸ cp⟩
  · have h := evk.symm.trans (hvk rfl)
    simp only [List.map_cons, List.map_nil, List.map_append, mapped, mappedNode,
      espend, eclear, epool, ea, hslack.1, hslack.2, hfe.1, hfe.2, hlo, hhi,
      hnear, hspread, ev, ek, htw.1] at h
    exact h
  · simpa [ea, ez] using hapos
  · simpa [hfe.1, ez] using hfpos
  · rw [hfe.1, hlim, amount_nat] at hflt
    exact hflt
  · rw [htw.2, hone] at hway
    exact hway
  · simpa [htw.1, htop] using hTier

set_option maxHeartbeats 1500000 in
theorem openingM_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    {a b z : DW} {payerNonce : Wire} (la : a.Lt n) (lb : b.Lt n) (lz : z.Lt n)
    (ln : payerNonce.id < n) (ea : a.v V = cm P mem 806) (eb : b.v V = cm P mem 814)
    (ez : z.v V = Dg.zero) (en : V payerNonce.id = (mem 7).1) :
    SemBWP mem sponge C V g true n es (openingM a b z payerNonce) (fun _ m _ =>
      n ≤ m ∧ Opening H Q P mem) := by
  unfold openingM
  bfrag dgM_bwp 10 with payer ep
  bfrag dgM_bwp 2 with account eacc
  refine (hash32FramedM_bwp hp "solana-squared.shield/v1"
    (parts := [(64, a.wires ++ b.wires), (8, [payerNonce])]) ?_).step ?_
  · intro p h x hx
    have ⟨a0,a1,a2,a3⟩ := la
    have ⟨b0,b1,b2,b3⟩ := lb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp at hx
      subst x
      omega
  intro s _ _ _ ⟨_, ls, esalt⟩
  bfrag hashD_bwp hs ls (lz.mono (by omega)) with head ehead
  bfrag chainM_bwp hs _ (lz.mono (by omega)) (by dall) with tx etx
  bfrag dgM_bwp 0 with hdr ehdr
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, heq⟩
  have se : s.v V = salt P mem := by
    simp only [List.map_cons, List.map_nil, List.map_append, mapped, ea, eb, en] at esalt
    exact esalt
  have eq := etx.1.symm.trans ((heq rfl).trans ehdr)
  have queries := etx.2
  have asked := ehead.2
  simp only [List.map_cons, List.map_nil, ehead.1, ez, se, ep, eacc] at eq queries asked
  exact ⟨by omega, eq, queries, asked⟩

/-! The grid checks use zip. Establish both dimensions before extracting
equality, including the carry row. -/

private def Rect (a : Array (Array Dg)) (rows : Nat) : Prop :=
  a.size = rows ∧ ∀ i (h : i < a.size), a[i].size = 3

private theorem Rect.setRow {a : Array (Array Dg)} {rows : Nat} (h : Rect a rows)
    (i : Nat) (x y z : Dg) : Rect (a.set! i #[x,y,z]) rows := by
  simp only [Array.set!_eq_setIfInBounds]
  refine ⟨by simpa using h.1, ?_⟩
  intro j hj
  rw [Array.getElem_setIfInBounds]
  split
  · rfl
  · exact h.2 j (by simpa using hj)

private theorem Rect.pushRow {a : Array (Array Dg)} {rows : Nat} (h : Rect a rows)
    {row : Array Dg} (hr : row.size = 3) : Rect (a.push row) (rows+1) := by
  refine ⟨by rw [Array.size_push, h.1], ?_⟩
  intro j hj
  rw [Array.getElem_push]
  split
  · exact h.2 j _
  · exact hr

private theorem rows_rect (mem : Heap) (base : Word) (rem : Nat)
    (cur count : Word) (a : Array (Array Dg)) (rows : Nat) (h : Rect a rows) :
    Rect (frontierRowsSpec mem base rem cur count a).2 (rows + rem) := by
  induction rem generalizing cur count a rows with
  | zero => exact h
  | succ r ih =>
    rw [frontierRowsSpec, show rows + r.succ = rows + 1 + r by omega]
    apply ih
    exact h.pushRow rfl

private theorem read_rect (P : Permutation) (mem : Heap) (base next : Word) :
    Rect (frontierSpec P mem base next).1 frontierRows := by
  unfold frontierSpec
  exact rows_rect mem base frontierRows next 0 #[] 0 ⟨rfl, fun i h => by simp at h⟩

private theorem loop_rect (P : Permutation) (ls : List Nat) (c : Dg) (active : Bool)
    (cur : Word) (a : Array (Array Dg)) (h : Rect a frontierRows) :
    Rect (frontierPushLoopSpec P ls c active cur a).2.2 frontierRows := by
  induction ls generalizing c active cur a with
  | nil => exact h
  | cons i is ih =>
    rw [frontierPushLoopSpec]
    apply ih
    exact h.setRow _ _ _ _

private theorem push_rect (P : Permutation) (next : Word) (a : Array (Array Dg)) (c : Dg)
    (h : Rect a frontierRows) : Rect (frontierPushSpec P next a c).2 frontierRows := by
  unfold frontierPushSpec
  have shape := loop_rect P (List.range pool5Depth) c true next a h
  generalize frontierPushLoopSpec P (List.range pool5Depth) c true next a = result at shape ⊢
  exact Rect.setRow shape _ _ _ _

private theorem pair_mem {α : Type} (a b : Array α) (i : Nat)
    (ha : i < a.size) (hb : i < b.size) : (a[i], b[i]) ∈ a.toList.zip b.toList := by
  have hi : i < (a.toList.zip b.toList).length := by simp; omega
  simpa only [List.getElem_zip, Array.getElem_toList] using List.getElem_mem hi

private theorem grid_eq {a b : Array (Array Dg)} (ha : Rect a frontierRows) (hb : Rect b frontierRows)
    (h : ∀ p ∈ a.toList.zip b.toList, ∀ q ∈ p.1.toList.zip p.2.toList, q.1 = q.2) : a = b := by
  apply Array.ext (ha.1.trans hb.1.symm)
  intro i hi hj
  apply Array.ext ((ha.2 i hi).trans (hb.2 i hj).symm)
  intro j h₁ h₂
  exact h _ (pair_mem a b i hi hj) _ (pair_mem a[i] b[i] j h₁ h₂)

private theorem checked_grid {a b : Array (Array DW)}
    (ha : Rect (Grid.val V a) frontierRows) (hb : Rect (Grid.val V b) frontierRows)
    (h : ∀ p ∈ a.toList.zip b.toList, ∀ q ∈ p.1.toList.zip p.2.toList, q.1.v V = q.2.v V) :
    Grid.val V a = Grid.val V b := by
  apply grid_eq ha hb
  intro p hp q hq
  have hzip : (Grid.val V a).toList.zip (Grid.val V b).toList =
      (a.toList.zip b.toList).map (fun r => (r.1.map (DW.v V), r.2.map (DW.v V))) := by
    simp only [Grid.val, Array.toList_map, List.zip_map]; rfl
  rw [hzip, List.mem_map] at hp
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := hp
  have hqzip : (s.map (DW.v V)).toList.zip (t.map (DW.v V)).toList =
      (s.toList.zip t.toList).map (fun x => (x.1.v V, x.2.v V)) := by
    simp only [Array.toList_map, List.zip_map]; rfl
  rw [hqzip, List.mem_map] at hq
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hq
  exact h (s,t) hst (x,y) hxy

private theorem pushed_next (P : Permutation) (mem : Heap) :
    (pushed P mem).1 = (mem 18).1 + 1 + 1 := by
  unfold pushed frontierPushSpec
  rfl

private theorem pushed_rect (P : Permutation) (mem : Heap) :
    Rect (pushed P mem).2 frontierRows := by
  unfold pushed
  exact push_rect _ _ _ _ (push_rect _ _ _ _ (read_rect ..))

set_option maxHeartbeats 4500000 in
theorem receiveM_bwp (hp : IsPerm P sponge) {a b z : DW} (h10 : 10 ≤ n)
    (la : a.Lt n) (lb : b.Lt n) (lz : z.Lt n)
    (ea : a.v V = cm P mem 806) (eb : b.v V = cm P mem 814) (ez : z.v V = Dg.zero) :
    SemBWP mem sponge C V g true n es (receiveM a b z) (fun _ m _ =>
      n ≤ m ∧ Received P mem ((dwAt 2).v V)) := by
  unfold receiveM k
  bstep a18 ha18
  bstep nn hnn
  bstep a19 ha19
  bstep dn hdn
  bstep a20 ha20
  refine (readNode_bwp (by omega)).step ?_
  intro root _ _ _ ⟨_, hroot, canRoot, eroot⟩
  bstep a24 ha24
  bstep res hres
  bstep a25 ha25
  bstep flag hflag
  bstep a26 ha26
  refine (readNode_bwp (by omega)).step ?_
  intro pending _ _ _ ⟨_, hpend, canPending, epend⟩
  bstep one hone
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hpresent⟩
  bstep top htop
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcount⟩
  bstep cap hcap
  bstep room hroom
  bstep front hfront
  refine (frontierM_bwp hp (by omega) (by omega) (lz.mono (by omega)) ez).step ?_
  intro fr0 _ _ _ ⟨_, hleft0, hpreTree, hfr0v⟩
  rcases fr0 with ⟨left0, preTree⟩
  dsimp only at hleft0 hpreTree hfr0v ⊢
  bstep base hbase
  refine (viewM_bwp hp (hpreTree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩)
    (base := base) (nW := nn.2) (reserve0 := res.1) (reserve1 := res.2) (present := flag.1)
    ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (hpend.mono (by omega))).step ?_
  intro pre _ _ _ ⟨_, lpre, epre⟩
  refine (sameD_bwp lpre (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpre⟩
  bfrag dgM_bwp 34 with hdr ehdr
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hhdr⟩
  refine (frontierPushM_bwp hp (by omega) (hleft0.mono (by omega))
    (la.mono (by omega)) (lz.mono (by omega)) ez).step ?_
  intro fp1 _ _ _ ⟨_, hn1, hl1, nz0, hfp1v⟩
  rcases fp1 with ⟨n1, left1⟩
  dsimp only at hn1 hl1 hfp1v ⊢
  refine (frontierPushM_bwp hp hn1 hl1 (lb.mono (by omega)) (lz.mono (by omega)) ez).step ?_
  intro fp2 _ _ _ ⟨_, hn2, hl2, nz1, hfp2v⟩
  rcases fp2 with ⟨n2, left2⟩
  dsimp only at hn2 hl2 hfp2v ⊢
  bstep kpost hkpost
  refine (frontierM_bwp hp (by omega) (by omega) (lz.mono (by omega)) ez).step ?_
  intro frPost _ _ _ ⟨_, hclaimed, hpostTree, hfrPostv⟩
  rcases frPost with ⟨claimed, postTree⟩
  dsimp only at hclaimed hpostTree hfrPostv ⊢
  refine (sameGridM_bwp (left2.toList.zip claimed.toList) ?_).step ?_
  · rintro ⟨ra, rb⟩ h
    have ⟨h1, h2⟩ := List.of_mem_zip h
    obtain ⟨i, hi, e1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1)
    obtain ⟨j, hj, e2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h2)
    subst e1 e2
    exact ⟨fun k hk => DW.Lt.mono (hl2 i hi k hk) (by omega),
      fun k hk => DW.Lt.mono (hclaimed j hj k hk) (by omega)⟩
  intro _ _ _ _ ⟨_, hgrid⟩
  refine (frontierRootM_bwp hp (by omega) (hl2.mono (by omega)) (lz.mono (by omega)) ez).step ?_
  intro newRoot _ _ _ ⟨_, lnew, enew⟩
  bstep sh hsh
  bstep ancPtr hptr
  bfrag readD_bwp (by omega) with anc hanc
  refine (sameD_bwp (lnew.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, heq⟩
  bstep bound hbound
  bstep full hfull
  bstep base2 hbase2
  bstep newBase hnewBase
  bstep nplus hnplus
  bstep count hnewCount
  refine (viewM_bwp hp (hpostTree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩)
    ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (hpend.mono (by omega))).step ?_
  intro post _ _ _ ⟨_, lpost, epost⟩
  bfrag dgM_bwp 16 with claimedPost eclaimed
  refine (sameD_bwp (lpost.mono (by omega)) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, postEq⟩
  dsimp only [W.toConsPtr] at hnn hdn hres hflag
  rw [ha18] at hnn
  rw [ha19] at hdn
  rw [ha20] at eroot
  rw [ha24] at hres
  rw [ha25] at hflag
  rw [ha26] at epend
  have nextEq : V nn.1.id = (mem 18).1 := hnn.1
  have countEq : V nn.2.id = (mem 18).2 := hnn.2
  have fr : (Grid.val V left0, preTree.val V) = frontierSpec P mem 40 (mem 18).1 := by
    rw [hfront, nextEq] at hfr0v
    exact hfr0v
  have notes : (V n2.id, Grid.val V left2) = pushed P mem := by
    have first : Grid.val V left0 = _ := congrArg Prod.fst fr
    rw [ea, nextEq, first] at hfp1v
    have f1 : V n1.id = _ := congrArg Prod.fst hfp1v
    have f2 : Grid.val V left1 = _ := congrArg Prod.snd hfp1v
    rw [eb, f1, f2] at hfp2v
    exact hfp2v
  have postFr : (Grid.val V claimed, postTree.val V) =
      frontierSpec P mem 166 (pushed P mem).1 := by
    rw [← congrArg Prod.fst notes]
    rw [hkpost] at hfrPostv
    exact hfrPostv
  refine ⟨by omega, ehdr.symm.trans (hhdr rfl), ?_, ?_, ?_, eroot ▸ canRoot,
    epend ▸ canPending, ?_, ea ▸ nz0, eb ▸ nz1, pushed_next P mem, ?_, ?_, ?_⟩
  · simpa [hflag.1, hone] using hpresent rfl
  · simpa [countEq, htop] using hcount rfl
  · rw [nextEq, hcap] at hroom
    have hc : (BitVec.ofNat 64 (4^initialDepth - 2)).toNat = 4^initialDepth - 2 := by decide
    rw [hc] at hroom
    omega
  · have t : preTree.val V = _ := congrArg Prod.snd fr
    have h := epre.symm.trans (hpre rfl)
    dsimp only at h
    rw [t, hdn.1, eroot, hdn.2, hbase, countEq, hres.1, hres.2, hflag.1, epend] at h
    exact h
  · have l : Grid.val V left2 = _ := congrArg Prod.snd notes
    have r : Grid.val V claimed = _ := congrArg Prod.fst postFr
    rw [← l, ← r]
    exact checked_grid (l.symm ▸ pushed_rect P mem) (r.symm ▸ read_rect P mem 166 (pushed P mem).1) hgrid
  · rw [← notes]
    have h := enew.symm.trans (heq rfl)
    rw [hanc, hptr, hsh, hbase, countEq] at h
    exact h
  · have fu : (V full.id).getLsbD 0 = decide ((mem 18).2 = 256#64) := by
      rw [hfull, maskOf_getLsbD_zero, countEq, hbound]
    have t : postTree.val V = _ := congrArg Prod.snd postFr
    have h := epost.symm.trans ((postEq rfl).trans eclaimed)
    dsimp only at h
    rw [t, hdn.1, eroot, hdn.2, hnewBase, hnewCount, fu, hbase2, hbase, hnplus,
      countEq, hres.1, hres.2, hflag.1, epend] at h
    simp only [decide_eq_true_eq] at h
    exact h

set_option maxHeartbeats 1500000 in
theorem publishFrameM_bwp :
    SemBWP mem sponge C V g true n es publishFrameM (fun o _ _ => Published mem (V o.id)) := by
  unfold publishFrameM k
  bstep zero hz
  bstep kind hk
  refine (dgM_bwp _).step ?_
  intro tx _ _ _ ⟨_, ltTx, etx⟩
  refine (dgM_bwp _).step ?_
  intro account _ _ _ ⟨_, ltAcct, eacc⟩
  refine (dgM_bwp _).step ?_
  intro inst _ _ _ ⟨_, ltInst, einst⟩
  bstep a6 ha6
  bstep pos hpos
  bstep a808 ha808
  bstep cash hcash
  bstep a816 ha816
  bstep tokens htoks
  refine (dgM_bwp _).step ?_
  intro post _ _ _ ⟨_, ltPost, epost⟩
  refine (allocD_bwp ltPost).step ?_
  intro ptr _ _ _ ⟨_, _, hptr⟩
  refine (publish_bwp _ (by omega) ?_).step ?_
  · have ⟨t1,t2,t3,t4⟩ := ltTx
    have ⟨a1,a2,a3,a4⟩ := ltAcct
    have ⟨i1,i2,i3,i4⟩ := ltInst
    intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro tail _ _ _ ⟨_, _, hpub⟩
  bstep ret hret
  refine .pure fun _ _ _ => ?_
  dsimp only [W.toConsPtr] at hpos hcash htoks
  rw [ha6] at hpos
  rw [ha808] at hcash
  rw [ha816] at htoks
  unfold Published
  simp only [W.fromConsPtr, hret, W.fromHashPtr, hptr rfl, epost]
  refine ⟨rfl, hpub.trans ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil, mapped, hk, hcash.1, htoks.1,
    etx, hpos.1, hpos.2, eacc, einst]
  rfl

set_option maxHeartbeats 1500000 in
theorem entry_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (h10 : 10 ≤ n) :
    SemBWP mem sponge C V g true n es entryProg (fun o _ _ =>
      Published mem (V o.id) ∧ Checked H Q P mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold entryProg k
  bstep zero hz
  let z : DW := ⟨zero, zero, zero, zero⟩
  have ez : z.v V = Dg.zero := by simp [z, DW.v, hz, Dg.zero]
  have lz : z.Lt _ := ⟨by omega, by omega, by omega, by omega⟩
  bstep a7 ha7
  bstep pair hpair
  dsimp only [W.toConsPtr] at hpair
  rw [ha7] at hpair
  refine (termsM_bwp hp (by omega) (by omega) (by omega) hpair.2 hz).step ?_
  intro _ _ _ _ ⟨_, key⟩
  refine (noteM_bwp hp 806 (by omega) (by omega) hz).step ?_
  intro a _ _ _ ⟨_, la, ea, na, ca, ac⟩
  refine (noteM_bwp hp 814 (by omega) (by omega) hz).step ?_
  intro b _ _ _ ⟨_, lb, eb, nb, cb, bc⟩
  refine (openingM_bwp hs hp (la.mono (by omega)) lb (lz.mono (by omega)) (by omega) ea eb ez hpair.1).step ?_
  intro _ _ _ _ ⟨_, opened⟩
  refine (receiveM_bwp hp (by omega) (la.mono (by omega)) (lb.mono (by omega))
    (lz.mono (by omega)) ea eb ez).step ?_
  intro _ _ _ _ ⟨_, received⟩
  refine publishFrameM_bwp.weaken ?_
  intro _ _ _ _ frame
  rw [hz] at na
  rw [hpair.2] at nb
  exact ⟨frame, key, opened, received, na, nb, ca, ac, cb, bc⟩

theorem book_ids : book.srcs.map (·.regionId) = List.range 1 := by
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots 0 "pool5_shield" 1 8 entryProg
  simp only [book, List.map_cons, List.map_nil, e]
  rfl

/-- The sole region of the actual state book, with all eight carry words
and all seventeen closing outputs. No spend child or call oracle is required. -/
theorem book_entry_sound {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (run : BookSem book mem sponge r) (id : r.region = 0#64) (ok : r.status = 0#64) :
    Published mem r.ret ∧ Checked H Q P mem (dgAt r.carry 4) (dgAt r.carry 0) := by
  refine accepted_region (Post := fun o => Published mem o ∧
      Checked H Q P mem (dgAt r.carry 4) (dgAt r.carry 0))
    (TransparentMachine.has_of book 1 (by decide) book_ids 0
      (SemM.regionC 0 "pool5_shield" 1 8 entryProg) rfl) run id ok fun V es carry => ?_
  have hargs : (dwAt 6).v V = dgAt r.carry 4 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← carry 4 (by decide), ← carry 5 (by decide), ← carry 6 (by decide), ← carry 7 (by decide)]
  have hpre : (dwAt 2).v V = dgAt r.carry 0 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← carry 0 (by decide), ← carry 1 (by decide), ← carry 2 (by decide), ← carry 3 (by decide)]
  rw [← hargs, ← hpre]
  exact entry_bwp hs hp (by decide)

theorem machine_entry_sound {dom : UInt8} {r : SRec} (hs : IsComp H Q (realSponge 12 dom))
    (run : BookSem book mem (realSponge 12 dom) r) (id : r.region = 0#64) (ok : r.status = 0#64) :
    Published mem r.ret ∧ Checked H Q (keccakPerm 12) mem (dgAt r.carry 4) (dgAt r.carry 0) :=
  book_entry_sound hs (isPerm_real 12 dom) run id ok

/-- Relate the opening recovered from the signed transaction in the step
book to the two note bodies. The no-collision premise only concerns the
compression queries of the two executions. -/
theorem Checked.opens {args pre s : Dg} (h : Checked H Q P mem args pre)
    (nb : ¬ Book.Broken H Q) {xs : List Crossing} {ks : List Dg}
    (eq : recAt mem 0 = Book.chain H (H s (owed H xs) :: ks))
    (qs : Q s (owed H xs)) (qo : OwedIn H Q xs)
    (qk : ChainIn H Q Dg.zero (H s (owed H xs) :: ks)) :
    s = salt P mem ∧ xs = [] ∧ ks = [recAt mem 10, recAt mem 2] := by
  obtain ⟨first, keys⟩ := List.cons.inj (chain_eq nb qk h.chainIn (h.tx.trans eq).symm)
  obtain ⟨saltEq, exits⟩ := block_inj nb qs h.asked first
  exact ⟨saltEq, owed_inj nb qo (m := []) trivial exits, keys⟩

/-- Use the checked receiver amounts on the step book's own balance port.
The terminal inequalities are the strict ledger limits on both assets. -/
theorem Checked.credits {args pre p q : Dg} (h : Checked H Q P mem args pre)
    (cash : p.b.toNat < lim) (tokens : p.d.toNat < lim)
    (step : PortAdd p (mem 808).1 (mem 7).2 (mem 816).1 q) :
    q.a = 2 ∧ q.c = (mem 7).2 ∧
    q.b.toNat = p.b.toNat + (mem 808).1.toNat ∧ q.b.toNat < lim ∧
    q.d.toNat = p.d.toNat + (mem 816).1.toNat ∧ q.d.toNat < lim := by
  have pos := h.assetPos
  have c := h.cashLt
  have t := h.tokenLt
  obtain ⟨_, eb, lb, rest⟩ := step
  obtain ⟨_, _, _, qa, qc, ed, ld⟩ := rest.resolve_left fun bad => by
    rw [bad.1] at pos
    exact (Nat.lt_irrefl 0) pos
  refine ⟨qa, qc, ?_, lb, ?_, ld⟩
  · rw [eb, BitVec.toNat_add, Nat.mod_eq_of_lt]
    unfold lim at cash
    omega
  · rw [ed, BitVec.toNat_add, Nat.mod_eq_of_lt]
    unfold lim at tokens
    omega

/-- Produce the two-asset port from its predecessor. Bound the natural
sums before adding words, including the case of an initially empty port. -/
def creditPort (p : Dg) (cash asset tokens : Word) : Option Dg :=
  if asset ≠ 0 ∧ (p.a ≠ 2 ∨ p.c = asset) ∧
      0 < cash.toNat ∧ 0 < tokens.toNat ∧
      p.b.toNat + cash.toNat < lim ∧ p.d.toNat + tokens.toNat < lim then
    some ⟨2, p.b + cash, asset, p.d + tokens⟩
  else none

theorem creditPort_sound {p q : Dg} {cash asset tokens : Word}
    (ok : creditPort p cash asset tokens = some q) :
    PortAdd p cash asset tokens q := by
  unfold creditPort at ok
  split at ok
  case isFalse => cases ok
  rename_i h
  obtain ⟨a, matchAsset, _, _, c, t⟩ := h
  obtain rfl := Option.some.inj ok
  refine ⟨small_of_lt (by omega), rfl, ?_, .inr ⟨a, matchAsset, small_of_lt (by omega), rfl, rfl, rfl, ?_⟩⟩
  · exact Nat.lt_of_le_of_lt (by rw [BitVec.toNat_add]; exact Nat.mod_le _ _) c
  · exact Nat.lt_of_le_of_lt (by rw [BitVec.toNat_add]; exact Nat.mod_le _ _) t

/-- The receiver always uses zero skip. The proof object stays abstract
here because installing or invoking a backend is a separate operation. -/
def creditLeg {E : Type} (mem : Heap) (proof : E) : Leg E :=
  ⟨wide (recAt mem 2), wide (recAt mem 16), deltasOf (mem 808).1 (mem 7).2 (mem 816).1, proof, 0⟩

/-- The step's actual kernel account update, including the nonce limit,
the unchanged verifier and floor, and the commitment used in its claim. -/
theorem Checked.after {args pre q : Dg} {v : VkAccount} {E : Type} (proof : E)
    (h : Checked H Q P mem args pre) (good : GoodVk v)
    (vk : v.vk = wide args) (old : v.commitment = wide pre)
    (nonce : v.nonce = (mem 6).1.toNat) (room : (mem 6).1 + 1 ≠ 0)
    (ok : creditPort (portW v.port) (mem 808).1 (mem 7).2 (mem 816).1 = some q) :
    let g := creditLeg mem proof
    v.states (wide (recAt mem 0)) (mem 6).2.toNat g =
      legSt (recAt mem 0) (recAt mem 2) (recAt mem 16) (mem 808).1 (mem 7).2
        (mem 816).1 (recAt mem 34) (mem 6).1 (mem 6).2 ∧
    GoodVk (v.after g) ∧ (v.after g).vk = wide (recAt mem 8) ∧
    (v.after g).floor = v.floor ∧ (v.after g).nonce = (mem 6).1.toNat + 1 ∧
    (v.after g).commitment = wide (recAt mem 16) ∧ portW (v.after g).port = q := by
  obtain ⟨gp, eq⟩ := port_adjust good.port (creditPort_sound ok)
  have nlt : v.nonce + 0 + 1 < 2^64 := by
    rw [nonce, Nat.add_zero, ← succ_word room]
    exact BitVec.isLt _
  refine ⟨?_, ⟨good.vk, good.floor, narrow_wide _, nlt, gp⟩, ?_, rfl, ?_, rfl, eq⟩
  · simp only [VkAccount.states, creditLeg, legSt, Nat.add_zero, nonce, old, h.before]
  · rw [h.vk]
    exact vk
  · simp only [VkAccount.after, creditLeg, Nat.add_zero, nonce]

/-- With the port and account checks done, the exact remaining condition
for the kernel to install this update is the existing backend's verdict on
this receiver claim under the original key. -/
theorem Checked.execute_iff {args pre q : Dg} {v : VkAccount} {E : Type}
    (be : Backend E) (proof : E) {l : Ledger} (h : Checked H Q P mem args pre)
    (account : get (wide (recAt mem 2)) l = some (.vk v)) (good : GoodVk v)
    (vk : v.vk = wide args) (old : v.commitment = wide pre)
    (nonce : v.nonce = (mem 6).1.toNat) (room : (mem 6).1 + 1 ≠ 0)
    (ok : creditPort (portW v.port) (mem 808).1 (mem 7).2 (mem 816).1 = some q) :
    let g := creditLeg mem proof
    SolanaSquared.leg be (wide (recAt mem 0)) (mem 6).2.toNat l g =
      some (put g.key (.vk (v.after g)) l) ↔
    be.leg (wide (recAt mem 8)) (legSt (recAt mem 0) (recAt mem 2) (recAt mem 16)
      (mem 808).1 (mem 7).2 (mem 816).1 (recAt mem 34) (mem 6).1 (mem 6).2) proof = true := by
  obtain ⟨st, afterGood, _, _, _, _, _⟩ := h.after proof good vk old nonce room ok
  have found : get (creditLeg mem proof).key l = some (.vk v) := account
  have funded := solvent_of_good afterGood.port
  have skip : inKey v.nonce (creditLeg mem proof).skip = true := inKey_zero _
  have keyEq := vk.trans (congrArg wide h.vk.symm)
  dsimp only
  unfold SolanaSquared.leg
  rw [found]
  simp only [st, funded, skip, Bool.and_true, keyEq, show (creditLeg mem proof).proof = proof from rfl]
  split
  · rename_i accepted
    exact iff_of_true rfl accepted
  · rename_i refused
    exact iff_of_false (by intro e; cases e) refused

/-! The actual machine supplies IsComp with a universal query predicate.
For comparing two openings we can use just their finite compression inputs. -/

def exitInputs (H : Comp) : List Crossing → Queries
  | [] => []
  | x :: xs =>
    let tail := owed H xs
    let amount : Dg := ⟨8, x.n, x.kind, 0⟩
    (amount, tail) :: (x.data, H amount tail) :: (x.to, H x.data (H amount tail)) :: exitInputs H xs

private theorem coversExits {xs : List Crossing} (h : Covers Q (exitInputs H xs)) :
    OwedIn H Q xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [exitInputs] at h
    exact ⟨h _ _ List.mem_cons_self, h _ _ (by simp), h _ _ (by simp),
      ih fun a b m => h a b (by simp [m])⟩

def openingInputs (H : Comp) (s : Dg) (xs : List Crossing) (ks : List Dg) : Queries :=
  (s, owed H xs) :: (exitInputs H xs ++ chainInputs H Dg.zero (H s (owed H xs) :: ks))

private theorem coversOpening {s : Dg} {xs : List Crossing} {ks : List Dg}
    (h : Covers Q (openingInputs H s xs ks)) :
    Q s (owed H xs) ∧ OwedIn H Q xs ∧ ChainIn H Q Dg.zero (H s (owed H xs) :: ks) := by
  have tail : Covers Q (exitInputs H xs ++ chainInputs H Dg.zero (H s (owed H xs) :: ks)) :=
    fun a b m => h a b (List.mem_cons_of_mem _ m)
  exact ⟨h _ _ List.mem_cons_self, coversExits tail.split.1, tail.split.2.chain⟩

theorem Checked.uniqueOpening {args pre s : Dg} (h : Checked H Q P mem args pre)
    {xs : List Crossing} {ks : List Dg}
    (eq : recAt mem 0 = Book.chain H (H s (owed H xs) :: ks)) :
    Book.Broken H (fun a b => (a,b) ∈
      openingInputs H (salt P mem) [] [recAt mem 10, recAt mem 2] ++ openingInputs H s xs ks) ∨
    (s = salt P mem ∧ xs = [] ∧ ks = [recAt mem 10, recAt mem 2]) := by
  let qs := openingInputs H (salt P mem) [] [recAt mem 10, recAt mem 2] ++ openingInputs H s xs ks
  let asked : Asked := fun a b => (a,b) ∈ qs
  by_cases bad : Book.Broken H asked
  · exact .inl bad
  have cov : Covers asked qs := fun _ _ m => m
  unfold qs at cov
  obtain ⟨a, _, c⟩ := coversOpening cov.split.1
  obtain ⟨b, e, k⟩ := coversOpening cov.split.2
  have same : Checked H asked P mem args pre :=
    ⟨h.toKeyChecked, ⟨h.tx, c, a⟩, h.toReceived, h.nativeNote, h.assetNote,
      h.cashPos, h.cashLt, h.tokenPos, h.tokenLt⟩
  exact .inr (same.opens bad eq b e k)

#guard creditPort Dg.zero 5 7 11 == some ⟨2,5,7,11⟩
#guard creditPort ⟨2,3,7,8⟩ 5 7 11 == some ⟨2,8,7,19⟩
#guard (creditPort ⟨2,3,8,8⟩ 5 7 11).isNone
#guard (creditPort Dg.zero 5 0 11).isNone
#guard (creditPort Dg.zero 0 7 11).isNone
#guard (creditPort ⟨2,1,7,0⟩ 0x3fffffffffffffff 7 1).isNone
#guard (creditPort ⟨2,0,7,1⟩ 1 7 0x3fffffffffffffff).isNone
#guard (creditPort ⟨2,1,7,0⟩ 0xffffffffffffffff 7 1).isNone

#assert_std_axioms noteM_bwp termsM_bwp openingM_bwp receiveM_bwp publishFrameM_bwp
  entry_bwp book_entry_sound machine_entry_sound Checked.opens Checked.credits
  creditPort_sound Checked.after Checked.execute_iff Checked.uniqueOpening

end PanZk.Zkvm.SolanaSquared.Pool5Shield

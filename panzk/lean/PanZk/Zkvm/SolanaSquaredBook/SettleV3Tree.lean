-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Rules

/-!
# The tree of exits

* `sv3_leaf_region`: a lane of `ssq_leaf` returns the leaf of its number, hashed from the exit's cells, or zero past the last.
* `sv3_node_region`: a lane of `ssq_node` returns the root of the tree over the leaves from its number on.
* `treeRoot3_take`, `leavesAt_length`: a tree of depth `d` reads `2 ^ d` leaves, and there is a leaf an exit.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook (keccakW)

set_option autoImplicit false

/-! ## Leaves and trees -/

theorem treeRoot3_take (F : Permutation) : ∀ (d : Nat) (l : List Dg), treeRoot3 F d (l.take (2 ^ d)) = treeRoot3 F d l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | d + 1, l => by
    have a : min (2 ^ d) (2 ^ (d + 1)) = 2 ^ d := by rw [Nat.pow_succ]; omega
    have b : 2 ^ (d + 1) - 2 ^ d = 2 ^ d := by rw [Nat.pow_succ]; omega
    simp only [treeRoot3]
    rw [List.take_take, List.drop_take, a, b, treeRoot3_take F d (l.drop (2 ^ d))]

theorem leavesAt_length (mem : Heap) (vault : Dg) (n : Nat) (base : Word) : (leavesAt mem vault n base).length = n := by
  rw [leavesAt, leavesFrom_length, List.length_map, crossingsAt_length]

theorem sv3b_leavesFrom_get (F : Permutation) (vault : Dg) : ∀ (xs : List ExitV3) (k i : Nat),
    (leavesFrom F vault k xs)[i]? = xs[i]?.map fun x => kLeaf F vault (w64 (k + i)) x
  | [], _, _ => by simp [leavesFrom]
  | _ :: _, _, 0 => by simp [leavesFrom]
  | _ :: xs, k, i + 1 => by
    simp only [leavesFrom, List.getElem?_cons_succ]
    rw [sv3b_leavesFrom_get F vault xs (k + 1) i, show k + 1 + i = k + (i + 1) by omega]

theorem sv3b_crossingsAt_get (mem : Heap) : ∀ (n i : Nat) (p : Word), i < n → (crossingsAt mem n p)[i]? = some (crossingAt mem (p + w64 (5 * i)))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, p, _ => by simp [crossingsAt, w64]
  | n + 1, i + 1, p, h => by
    simp only [crossingsAt, List.getElem?_cons_succ]
    rw [sv3b_crossingsAt_get mem n i (p + 5#64) (by omega), show 5 * (i + 1) = 5 + 5 * i by omega, MlDsaBook.w64_add, ← BitVec.add_assoc]
    rfl

/-- The leaf number `i`, where there is one. -/
theorem sv3b_leaf_at (mem : Heap) (vault : Dg) {n i : Nat} (base : Word) (h : i < n) :
    ((leavesAt mem vault n base).drop i).headD Dg.zero = kLeaf keccakF24 vault (w64 i) (exitLeaf (crossingAt mem (base + w64 (5 * i)))) := by
  rw [List.headD_eq_head?_getD, List.head?_drop, leavesAt, sv3b_leavesFrom_get, List.getElem?_map, sv3b_crossingsAt_get mem n i base h, Nat.zero_add]
  rfl

theorem sv3b_leaf_past (mem : Heap) (vault : Dg) {n i : Nat} (base : Word) (h : n ≤ i) : (leavesAt mem vault n base).drop i = [] :=
  List.drop_eq_nil_of_le (by rw [leavesAt_length]; exact h)

/-- Five cells an exit. -/
theorem sv3b_addr (b x : Word) : b + (x <<< 2 + x) = b + w64 (5 * x.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w64, BitVec.toNat_ofNat]
  omega

/-- `exitLeaf`, a field at a time. No token is a call. -/
theorem sv3b_exitLeaf (x : Crossing) : exitLeaf x =
    ⟨if x.token then x.data else Dg.zero, x.n, if x.token then x.kind >>> 8 else 0#64,
      if x.token || decide (x.kind = kCall) then x.to else if decide (x.to = settlerKey) && decide (x.kind = kValue) then settlerSentinel else x.to,
      if decide (x.kind = kCall) then x.data else Dg.zero⟩ := by
  unfold exitLeaf
  by_cases t : x.token = true
  · have c : x.kind ≠ kCall := by
      intro e
      rw [Crossing.token, e] at t
      exact absurd t (by decide)
    simp [t, c]
  · by_cases c : x.kind = kCall <;> simp [t, c]

/-! ## Contracts by number -/

theorem sv3b_leafC (H : Comp) (Q : Asked) (P : Permutation) : custodyContracts H Q P rLeaf = leafC := rfl
theorem sv3b_nodeC (H : Comp) (Q : Asked) (P : Permutation) : custodyContracts H Q P rNode = nodeC := rfl

/-! ## Fragments -/

theorem sv3b_wires (V : Nat → Word) (x : DW) : x.wires.map (fun w => V w.id) = (x.v V).words := rfl

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem sv3b_readPair {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readPair p) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V = pairAt mem (V p.id))) := by
  unfold readPair
  bstep x h1
  bstep q h2
  bstep y h3
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun t => ?_⟩
  have h1 := h1 t
  have h3 := h3 t
  dsimp only [W.toConsPtr] at h1 h3
  rw [h2] at h3
  simp only [DW.v, pairAt, h1.1, h1.2, h3.1, h3.2]

theorem sv3b_keccakW (hk : MlDsaBook.IsPerm sponge) {l : List (W .u64)} (hl : ∀ w ∈ l, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (keccakW l) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = keccakF24 (l.map fun w => V w.id)) := by
  refine (MlDsaBook.bwp_keccakW hk hl).weaken ?_
  intro o _ _ _ ⟨le, bo, lo, ho⟩
  refine ⟨le, ⟨lo, bo⟩, ?_⟩
  apply List.ext_getElem
  · simp [keccakF24, lo]
  intro i h₁ _
  have hi : i < 25 := by simpa [lo] using h₁
  simp only [keccakF24, List.getElem_map, List.getElem_range]
  refine Eq.trans ?_ (ho i hi)
  simp [MlDsaBook.vs, List.getD_eq_getElem?_getD, lo, hi]

theorem sv3b_twoBlocksK (hk : MlDsaBook.IsPerm sponge) {l : List (W .u64)} {zero : W .u64} (hl : ∀ w ∈ l, w.id < n)
    (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (twoBlocksK l zero) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = twoBlocks keccakF24 (l.map fun w => V w.id)) := by
  unfold twoBlocksK
  refine SemBWP.step (sv3b_keccakW hk ?_) ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hl w (List.mem_of_mem_take hw)
    · rw [(List.mem_replicate.1 hw).2]; exact hz
  intro st _ _ _ ⟨_, ⟨_, hst⟩, vst⟩
  refine SemBWP.step (xorsW_bwp (fun w hw => hst w (List.mem_of_mem_take hw)) (fun w hw => Nat.lt_of_lt_of_le (hl w (List.mem_of_mem_drop hw)) (by omega))) ?_
  intro b _ _ _ ⟨_, ⟨_, hb⟩, vb⟩
  refine (sv3b_keccakW hk ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hb w hw
    · exact Nat.lt_of_lt_of_le (hst w (List.mem_of_mem_drop hw)) (by omega)
  intro o _ _ _ ⟨_, ho, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [vo, List.map_append, vb, List.map_take, List.map_drop, List.map_drop, vst]
  simp only [twoBlocks, absorbed, List.map_append, List.map_take, List.map_replicate, z]

theorem sv3b_nodeM (hk : MlDsaBook.IsPerm sponge) {l r : DW} {zero one : W .u64} (h₁ : l.Lt n) (h₂ : r.Lt n) (hz : zero.id < n) (ho : one.id < n)
    (z : V zero.id = 0#64) (o1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g gVal n es (nodeM l r zero one) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = kNode keccakF24 (l.v V) (r.v V)) := by
  unfold nodeM
  bstep tag e0
  bstep top e1
  refine SemBWP.step (sv3b_keccakW hk ?_) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((rfl | hw) | hw) | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (wires_lt h₁ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₂ _ hw) (by omega)
  intro o _ _ _ ⟨_, ⟨lo, bo⟩, vo⟩
  refine .pure fun _ _ _ => ⟨by omega, headD_lt lo bo, ?_⟩
  rw [headD_v lo, vo, kNode]
  refine congrArg (fun s => headDg (keccakF24 s)) ?_
  simp only [nodeBlock, List.map_append, List.map_cons, List.map_nil, List.map_replicate, sv3b_wires, e0, e1, z, o1, padOne]

end

/-- `bstep` for a test for zero. -/
macro "sv3b_isZero" o:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro $o _ _ _ ⟨_, _, _, $h⟩
  (try dsimp only)))

/-- `bstep` for a sum of bits. -/
macro "sv3b_xor" o:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro $o _ _ _ ⟨_, _, _, $h⟩
  (try dsimp only)))

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-! ## A leaf -/

set_option maxHeartbeats 4000000 in
/-- **A lane of a leaf meets its contract.** -/
theorem sv3_leaf_region {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} (hk : MlDsaBook.IsPerm sponge) :
    RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) leafSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ v0 _ hvc
  have hb : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hn : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have hv : DW.v V (dwAt 4) = dgAt cs 2 := Dg.ext (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ leafProg (fun r _ _ => leafC mem a0 a1 cs (V r.id))
  unfold leafProg
  dsimp only
  mstep i i0
  mstep base i1
  mstep n i2
  bstep zero h0
  bstep one h1
  bstep has hhas
  bstep i4 i3
  bstep i5 i4'
  bstep p i5'
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine SemBWP.step (sv3b_readPair (by wlt)) ?_
  intro to_ _ _ _ ⟨_, bto, r1⟩
  have ⟨_, _, _, _⟩ := bto
  bstep p₂ r2
  bfrag sv3b_readPair (by wlt) with data r3
  bstep p₄ r4
  bstep ak r5
  refine .pure fun _ _ _ => ?_
  dsimp only
  bstep low k1
  bstep kb k2
  bstep five k3
  sv3b_xor t k4
  sv3b_isZero tok k5
  sv3b_xor c k6
  sv3b_isZero call k7
  sv3b_isZero val k8
  bstep s0 s0'
  bstep s1 s1'
  bstep s2 s2'
  bstep s3 s3'
  sv3b_xor e0 e0'
  sv3b_xor e1 e1'
  sv3b_xor e2 e2'
  sv3b_xor e3 e3'
  bstep e4 e4'
  bstep e5 e5'
  bstep e6 e6'
  sv3b_isZero named n1
  bstep sw n2
  bstep ones n3
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with who w1
  bstep tc w2
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with recipient w3
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mint w4
  bstep d8 w5
  bstep dec w6
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with ch w7
  bstep tag t1
  bstep top t2
  refine SemBWP.step (sv3b_twoBlocksK hk ?_ (by wlt) h0) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ((((((((rfl | hw) | rfl) | hw) | (rfl | rfl)) | hw) | hw) | rfl) | ⟨_, rfl⟩) | rfl
    all_goals first
      | omega
      | exact wires_lt (by dlt) _ hw
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  bfrag muxD_bwp (by wlt) (headD_lt lo ho) (by dlt) with leaf l1
  bfrag allocD_bwp (by dlt) with r l2
  refine .pure fun _ _ _ => ⟨hcs, fun _ _ => ?_⟩
  refine Eq.trans l2 ?_
  have ei : V i.id = a0 := i0.trans v0
  have eb : V base.id = cs.getD 0 0#64 := i1.trans hb
  have en : V n.id = cs.getD 1 0#64 := i2.trans hn
  rw [hhas, ei, en] at l1 r1 r3 r5
  rw [maskOf_getLsbD_zero] at l1 r1 r3 r5
  by_cases h : a0.toNat < (cs.getD 1 0#64).toNat
  · have on : (true && decide (a0.toNat < (cs.getD 1 0#64).toNat)) = true := by rw [decide_eq_true h]; rfl
    have ep : V p.id = cs.getD 0 0#64 + w64 (5 * a0.toNat) := by
      rw [i5', i4', i3, ei, eb]; exact sv3b_addr _ _
    have r1 := r1 on
    have r3 := r3 on
    have r5 := r5 on
    dsimp only [W.toConsPtr] at r5
    rw [ep] at r1 r2 r4
    rw [r2] at r3
    rw [r4] at r5
    rw [l1, ite_eq_left (decide_eq_true h), headD_v lo, vo, sv3b_leaf_at _ _ _ h]
    have xto : to_.v V = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).to := r1
    have xdata : data.v V = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).data := r3
    have xn : V ak.1.id = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).n := r5.1
    have xkind : V ak.2.id = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).kind := r5.2
    generalize crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat)) = x at xto xdata xn xkind ⊢
    -- The tests.
    have T : (V tok.id).getLsbD 0 = x.token := by
      rw [k5, maskOf_getLsbD_zero, k4, k2, k1, k3, xkind]
      exact decide_eq_decide.2 BitVec.xor_eq_zero_iff
    have C : (V call.id).getLsbD 0 = decide (x.kind = kCall) := by
      rw [k7, maskOf_getLsbD_zero, k6, h1, xkind]
      exact decide_eq_decide.2 BitVec.xor_eq_zero_iff
    have Z : (V val.id).getLsbD 0 = decide (x.kind = kValue) := by
      rw [k8, maskOf_getLsbD_zero, xkind]; rfl
    have S : (V named.id).getLsbD 0 = decide (x.to = settlerKey) := by
      rw [n1, maskOf_getLsbD_zero, e6', e4', e5', e0', e1', e2', e3', s0', s1', s2', s3', ← xto]
      refine decide_eq_decide.2 ?_
      rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
        BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩; exact Dg.ext a b c d
      · intro e; exact ⟨⟨congrArg Dg.a e, congrArg Dg.b e⟩, congrArg Dg.c e, congrArg Dg.d e⟩
    -- The fields.
    have vones : DW.v V ⟨ones, ones, ones, ones⟩ = settlerSentinel := by simp only [DW.v, n3]; rfl
    have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
    rw [n2, BitVec.getLsbD_and, S, Z, vones, xto] at w1
    rw [w2, BitVec.getLsbD_or, T, C, xto, w1] at w3
    rw [T, xdata, vz] at w4
    rw [T, w5, xkind, h0] at w6
    rw [C, xdata, vz] at w7
    have w6 : V dec.id = if x.token then x.kind >>> 8 else 0#64 := w6
    have ew : w64 a0.toNat = a0 := by simp [w64]
    rw [kLeaf, sv3b_exitLeaf x, ew]
    refine congrArg (fun s => headDg (twoBlocks keccakF24 s)) ?_
    simp only [leafBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, sv3b_wires, hv, w3, w4, w6, w7, xn, ei, t1, t2, h0, h1, padOne]
  · rw [l1, ite_eq_right (fun e => h (of_decide_eq_true e)), dw0 h0, sv3b_leaf_past _ _ _ (Nat.le_of_not_lt h)]
    rfl

/-! ## A node -/

theorem sv3b_half : ∀ d : Nat, d ≤ 10 → w64 (2 ^ (d + 1)) >>> 1 = w64 (2 ^ d) := fun d h =>
  (by decide : ∀ d : Fin 11, w64 (2 ^ (d.val + 1)) >>> 1 = w64 (2 ^ d.val)) ⟨d, by omega⟩

theorem sv3b_isLeaf : ∀ d : Nat, d ≤ 10 → decide (w64 (2 ^ d) ^^^ 1#64 = 0#64) = decide (d = 0) := fun d h =>
  (by decide : ∀ d : Fin 11, decide (w64 (2 ^ d.val) ^^^ 1#64 = 0#64) = decide (d.val = 0)) ⟨d, by omega⟩

/-- What a node is told of the tree of depth `d` under it, by the lane of a leaf or by that of a node. -/
theorem sv3b_child {mem : Heap} {d : Nat} (le : d ≤ 10) {k x ret n b f f' : Word} {v : Dg} (ek : k = if d = 0 then w64 rLeaf else w64 rNode)
    (c : ContractCallOk (custodyContracts H Q P) mem ⟨k, x, w64 (2 ^ d), f, ret, f', 0#64, [b, n] ++ v.words⟩) (hn : n.toNat ≤ 2048)
    (fit : x.toNat + 2 ^ d ≤ 2048) : recAt mem ret = treeRoot3 keccakF24 d ((leavesAt mem v n.toNat b).drop x.toNat) := by
  have c := c rfl
  dsimp only at c
  by_cases z : d = 0
  · subst z
    rw [ek, ite_eq_left rfl, show (w64 rLeaf).toNat = rLeaf from rfl, sv3b_leafC] at c
    exact c.2 hn (by omega)
  · rw [ek, ite_eq_right z, show (w64 rNode).toNat = rNode from rfl, sv3b_nodeC] at c
    exact c.2 hn d (by omega) (by omega) rfl fit

set_option maxHeartbeats 4000000 in
/-- **A lane of a node meets its contract.** -/
theorem sv3_node_region {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} (hk : MlDsaBook.IsPerm sponge) :
    RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) nodeSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ v0 v1 hvc
  have hb : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hn : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have hv : DW.v V (dwAt 4) = dgAt cs 2 := Dg.ext (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ nodeProg (fun r _ _ => nodeC mem a0 a1 cs (V r.id))
  unfold nodeProg nodeProgAt
  dsimp only
  mstep i i0
  mstep span i1
  mstep base i2
  mstep n i3
  bstep zero h0
  bstep one h1
  bstep half h2
  sv3b_xor h h3
  sv3b_isZero leaves h4
  bstep rl h5
  bstep rn h6
  bstep child h7
  have carry : ∀ m, 9 ≤ m → base.id < m → n.id < m → ∀ w ∈ [base, n] ++ (dwAt 4).wires, w.id < m := by
    intro m hm b1 b2 w hw
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
    · exact wires_lt (by dlt) _ hw
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carry _ (by omega) (by omega) (by omega))) ?_
  intro lp _ _ _ ⟨_, _, c1, _⟩
  bfrag readD_bwp (by wlt) with l l1
  bstep j j1
  bstep any j2
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carry _ (by omega) (by omega) (by omega))) ?_
  intro rp _ _ _ ⟨_, _, c2, _⟩
  refine (readD_bwp (by wlt)).weaken ?_
  intro r₀ _ _ _ ⟨_, _, r1⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r r2
  bfrag sv3b_nodeM hk (by dlt) (by dlt) (by wlt) (by wlt) h0 h1 with x x1
  bfrag allocD_bwp (by dlt) with ret x2
  refine .pure fun _ _ _ => ⟨hcs, fun few d d1 d2 ed fit => ?_⟩
  refine Eq.trans x2 ?_
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have two : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have ei : V i.id = a0 := i0.trans v0
  have eb : V base.id = cs.getD 0 0#64 := i2.trans hb
  have en : V n.id = cs.getD 1 0#64 := i3.trans hn
  have eh : V half.id = w64 (2 ^ d) := by
    rw [h2, i1, v1, ed]; exact sv3b_half d (by omega)
  have ek : V child.id = if d = 0 then w64 rLeaf else w64 rNode := by
    rw [h7, h4, maskOf_getLsbD_zero, h3, eh, h1, sv3b_isLeaf d (by omega), h5, h6]
    by_cases z : d = 0 <;> simp [z, w64]
  have ej : (V j.id).toNat = a0.toNat + 2 ^ d := by
    rw [j1, eh, ei, BitVec.toNat_add, w64_toNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have c1 := c1 rfl
  rw [eh] at c1 c2
  have left := sv3b_child (d := d) (by omega) (v := DW.v V (dwAt 4)) (b := V base.id) (n := V n.id) ek c1 (by rw [en]; exact few) (by rw [ei]; omega)
  rw [← l1, hv, eb, en, ei] at left
  have dd : ∀ l : List Dg, (l.drop a0.toNat).drop (2 ^ d) = l.drop (a0.toNat + 2 ^ d) := fun l => by simp [List.drop_drop, Nat.add_comm]
  have right : r.v V = treeRoot3 keccakF24 d ((leavesAt mem (dgAt cs 2) (cs.getD 1 0#64).toNat (cs.getD 0 0#64)).drop (a0.toNat + 2 ^ d)) := by
    rw [j2, ei, en, maskOf_getLsbD_zero] at r2 r1 c2
    by_cases some_ : a0.toNat < (cs.getD 1 0#64).toNat
    · have on : (true && decide (a0.toNat < (cs.getD 1 0#64).toNat)) = true := by rw [decide_eq_true some_]; rfl
      have rr := sv3b_child (d := d) (by omega) (v := DW.v V (dwAt 4)) (b := V base.id) (n := V n.id) ek (c2 on) (by rw [en]; exact few) (by rw [ej]; omega)
      rw [← r1 on, hv, eb, en, ej] at rr
      rw [r2, ite_eq_left (decide_eq_true some_)]; exact rr
    · have none_ := Nat.le_of_not_lt some_
      rw [r2, ite_eq_right (fun e => some_ (of_decide_eq_true e)), left, sv3b_leaf_past _ _ _ none_, sv3b_leaf_past _ _ _ (Nat.le_trans none_ (Nat.le_add_right _ _))]
  rw [x1, left, right, treeRoot3, treeRoot3_take, dd]

#assert_std_axioms treeRoot3_take leavesAt_length sv3_leaf_region sv3_node_region

end PanZk.Zkvm.SolanaSquared.Book

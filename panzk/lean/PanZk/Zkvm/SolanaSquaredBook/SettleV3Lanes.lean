-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Rules

/-!
# The lanes of entries and of exits meet their contracts

* `sv3_record_region`: a lane takes the record in its ten cells in as the crossing it `EntersAs` as, puts it on the chain of what the step took
  in and on the vault's own chain, and hands both on; the last lane has the first chain be at its end and returns the second.
* `sv3_out_region`: a lane puts the exit in its five cells on the chain of what the step pays and adds its lamports, if its leaf has no mint.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## Contracts by number -/

theorem sv3a_record_contract (H : Comp) (Q : Asked) (P : Permutation) : custodyContracts H Q P (BitVec.ofNat 64 rRecord).toNat = recordC H Q := by
  rw [show (BitVec.ofNat 64 rRecord).toNat = rRecord from rfl]
  unfold custodyContracts
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem sv3a_out_contract (H : Comp) (Q : Asked) (P : Permutation) : custodyContracts H Q P (BitVec.ofNat 64 rOut).toNat = outC H Q := by
  rw [show (BitVec.ofNat 64 rOut).toNat = rOut from rfl]
  unfold custodyContracts
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

/-! ## Bounds of lists of wires -/

section
variable {n : Nat}

theorem sv3a_nil : ∀ w ∈ ([] : List (W .u64)), w.id < n := fun _ h => absurd h List.not_mem_nil

theorem sv3a_cons {x : W .u64} {l : List (W .u64)} (h : x.id < n) (hl : ∀ w ∈ l, w.id < n) : ∀ w ∈ x :: l, w.id < n :=
  List.forall_mem_cons.2 ⟨h, hl⟩

theorem sv3a_app {l m : List (W .u64)} (hl : ∀ w ∈ l, w.id < n) (hm : ∀ w ∈ m, w.id < n) : ∀ w ∈ l ++ m, w.id < n := fun w h =>
  (List.mem_append.1 h).elim (hl w) (hm w)

theorem sv3a_rep {x : W .u64} {k : Nat} (h : x.id < n) : ∀ w ∈ List.replicate k x, w.id < n := fun w m => by
  rw [(List.mem_replicate.1 m).2]; exact h

end

/-- Every wire of a list is below the bound. -/
macro "sv3a_lt" : tactic => `(tactic| repeat' first
  | exact sv3a_nil
  | refine sv3a_app ?_ ?_
  | exact sv3a_rep (by wlt)
  | exact wires_lt (by dlt)
  | refine sv3a_cons (by wlt) ?_)

/-- `bstep` for a read whose two words are taken apart. -/
macro "sv3a_read" a:ident b:ident h:ident : tactic => `(tactic| (
  refine (bwp_consReadW (by wlt)).step ?_
  intro ⟨$a, $b⟩ _ _ _ ⟨_, ha, hb, $h, _⟩
  (try dsimp only at ha hb)
  (try dsimp only [W.toConsPtr] at $h:ident)
  (try dsimp only)
  try (replace $h := guard_true $h)))

macro "sv3a_isz" o:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro $o _ _ _ ⟨_, _, _, $h⟩
  (try dsimp only)))

macro "sv3a_xor" o:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro $o _ _ _ ⟨_, _, _, $h⟩
  (try dsimp only)))

macro "sv3a_carry" o:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro $o _ _ _ ⟨_, _, _, _, $h⟩
  (try dsimp only)))

/-! ## Fragments -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem sv3a_readPair {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readPair p) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V = pairAt mem (V p.id))) := by
  unfold readPair
  refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
  intro ⟨a, b⟩ _ _ _ ⟨_, ha, hb, h, _⟩
  dsimp only at ha hb h ⊢
  bstep q hq
  refine (bwp_consReadW (p := q.toConsPtr) (by wlt)).step ?_
  intro ⟨c, d⟩ _ _ _ ⟨_, hc, hd, h', _⟩
  dsimp only at hc hd h' ⊢
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun t => ?_⟩
  have h := h t
  have h' := h' t
  dsimp only [W.toConsPtr] at h h'
  rw [hq] at h'
  exact Dg.ext h.1 h.2 h'.1 h'.2

theorem sv3a_keccakW (hk : MlDsaBook.IsPerm sponge) {l : List (W .u64)} (hl : ∀ w ∈ l, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (MlDsaBook.keccakW l) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = keccakF24 (l.map fun w => V w.id)) := by
  refine (MlDsaBook.bwp_keccakW hk hl).weaken ?_
  intro o _ _ _ ⟨le, bo, lo, ho⟩
  refine ⟨le, ⟨lo, bo⟩, List.ext_getElem (by simp [keccakF24, lo]) fun i h₁ h₂ => ?_⟩
  have h := ho i (by simpa [lo] using h₁)
  change (o.map fun w => V w.id).getD i 0#64 = Dsig.Compiler.SlabKeccak.keccakF (fun j => (l.map fun w => V w.id).getD j 0#64) i at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at h
  exact h.trans (by simp only [keccakF24, List.getElem_map, List.getElem_range])

/-- As `twoBlocksM_bwp`, for the permutation of 24 rounds. -/
theorem sv3a_twoBlocksK (hk : MlDsaBook.IsPerm sponge) {l : List (W .u64)} {zero : W .u64} (hl : ∀ w ∈ l, w.id < n)
    (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (twoBlocksK l zero) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = twoBlocks keccakF24 (l.map fun w => V w.id)) := by
  unfold twoBlocksK
  refine SemBWP.step (sv3a_keccakW hk (sv3a_app (fun w hw => hl w (List.mem_of_mem_take hw)) (sv3a_rep hz))) ?_
  intro st _ _ _ ⟨_, ⟨ls, hst⟩, vst⟩
  refine SemBWP.step (xorsW_bwp (fun w hw => hst w (List.mem_of_mem_take hw)) (fun w hw => Nat.lt_of_lt_of_le (hl w (List.mem_of_mem_drop hw)) (by omega))) ?_
  intro b _ _ _ ⟨_, ⟨_, hb⟩, vb⟩
  refine (sv3a_keccakW hk (sv3a_app hb fun w hw => Nat.lt_of_lt_of_le (hst w (List.mem_of_mem_drop hw)) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, ho, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [vo, List.map_append, vb, List.map_take, List.map_drop, List.map_drop, vst]
  simp only [twoBlocks, absorbed, List.map_append, List.map_take, List.map_replicate, z]

theorem sv3a_someD {x : DW} (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (someD x) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (x.v V ≠ Dg.zero))) := by
  obtain ⟨_, _, _, _⟩ := hx
  unfold someD
  bstep a ha
  bstep b hb
  bstep c hc
  refine (SemBWP.of_semWP (wp_neZeroW (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, h⟩
  refine ⟨by omega, ho, ?_⟩
  rw [h, hc, ha, hb]
  refine congrArg maskOf (decide_eq_decide.2 (not_congr ?_))
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; exact Dg.ext h₁ h₂ h₃ h₄
  · intro e; exact ⟨⟨congrArg Dg.a e, congrArg Dg.b e⟩, congrArg Dg.c e, congrArg Dg.d e⟩

theorem sv3a_wires (x : DW) : x.wires.map (fun w => V w.id) = (x.v V).words := rfl

end

/-! ## Values -/

theorem sv3a_spine {mem : Heap} {p₀ p₁ p₂ p₃ p₄ z a b c d e : Word} (h₀ : mem p₀ = (a, p₁)) (h₁ : mem p₁ = (b, p₂)) (h₂ : mem p₂ = (c, p₃))
    (h₃ : mem p₃ = (d, p₄)) (h₄ : mem p₄ = (e, z)) : (List.range 5).map (spineWord mem p₀) = [a, b, c, d, e] := by
  show [spineWord mem p₀ 0, spineWord mem p₀ 1, spineWord mem p₀ 2, spineWord mem p₀ 3, spineWord mem p₀ 4] = _
  simp only [spineWord, spinePtr, h₀, h₁, h₂, h₃, h₄]

theorem sv3a_inBlocks (x : Crossing) (ds : List Crossing) : inBlocks (x :: ds) = x.blocks 1#64 ++ inBlocks ds := List.flatMap_cons
theorem sv3a_outBlocks (x : Crossing) (ds : List Crossing) : outBlocks (x :: ds) = x.blocks 2#64 ++ outBlocks ds := List.flatMap_cons

/-- The lamports of an exit's leaf, if it has no mint: none only for tokens of a mint. -/
theorem sv3a_leaf (x : Crossing) : (if (exitLeaf x).mint = Dg.zero then (exitLeaf x).amount.toNat else 0) =
    if x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero then 0 else x.n.toNat := by
  unfold exitLeaf
  by_cases t : x.token = true
  · rw [ite_eq_left t]
    have t' : x.kind &&& 0xff#64 = 5#64 := Crossing.token_iff.1 t
    by_cases d : x.data = Dg.zero <;> simp [t', d]
  · rw [ite_eq_right t]
    have t' : ¬ x.kind &&& 0xff#64 = 5#64 := fun e => t (Crossing.token_iff.2 e)
    split <;> simp [t']

theorem sv3a_solTotal (x : Crossing) (xs : List Crossing) : solTotal ((x :: xs).map exitLeaf) =
    (if x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero then 0 else x.n.toNat) + solTotal (xs.map exitLeaf) := by
  rw [← sv3a_leaf]; simp only [solTotal, List.map_cons, List.sum_cons]

/-! ## The lanes -/

set_option maxHeartbeats 4000000 in
/-- **A record's lane meets its contract.** -/
theorem sv3_record_region {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} (hs : IsComp H Q sponge) (hk : MlDsaBook.IsPerm sponge) :
    RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) recordSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hv : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hseq : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  have href : V 15 = cs.getD 13 0#64 := hvc 13 (by decide)
  have hcalls : V 16 = cs.getD 14 0#64 := hvc 14 (by decide)
  clear hvc
  show SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V _ true _ es₁ recordProg (fun o _ _ => cs.length = 16 ∧ (a1 ≠ 0#64 →
    ∃ ds : List Crossing, Taken H (cs.getD 13 0#64) (cs.getD 12 0#64) (recordsAt mem a1.toNat a0) ds ∧
      (∀ r ∈ recordsAt mem a1.toNat a0, r.Carried Q) ∧
      ChainIn H Q (dgAt cs 0) (inBlocks ds) ∧ chainFrom H (dgAt cs 0) (inBlocks ds) = dgAt cs 4 ∧
      (List.range 5).map (spineWord mem (V o.id)) = (linked keccakF24 (dgAt cs 8) (recordsAt mem a1.toNat a0)).words ++ [cs.getD 14 0#64]))
  rw [← ha, ← ht, ← hv, ← hseq, ← href, ← hcalls]
  unfold recordProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  sv3a_carry seq h3
  sv3a_carry ref h4
  sv3a_carry calls h5
  bstep zero h0
  bstep one o1
  sv3a_read sq posted r0
  bstep p₁ q1
  bfrag sv3a_readPair (by wlt) with mint i1
  bstep p₃ q3
  sv3a_read amount kd r3
  bstep p₄ q4
  bfrag sv3a_readPair (by wlt) with refund i4
  bstep p₆ q6
  bfrag sv3a_readPair (by wlt) with recipient i6
  bstep p₈ q8
  bfrag sv3a_readPair (by wlt) with payload i8
  bstep u1 s1
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, s2⟩
  have s2 := s2 rfl
  bfrag sv3a_someD (by dlt) with tok t1
  bstep dec d1
  bstep d8 d2
  bstep five d3
  bstep tk d4
  bstep ckind d5
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with what w1
  bfrag hashD_bwp hs (by dlt) (by dlt) with data w2
  bfrag chainM_bwp hs _ (by dlt) (by dall) with acc' w3
  bstep tag g1
  bstep top g2
  refine SemBWP.step (sv3a_twoBlocksK hk (by sv3a_lt) (by wlt) h0) ?_
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  have bk := headD_lt lo ho
  have vk := headD_v (V := V) lo
  (try dsimp only)
  generalize headD o = k' at bk vk ⊢
  have ⟨_, _, _, _⟩ := bk
  bstep seq' n1
  bstep n' n2
  bstep more m1
  bstep r r1
  bstep p' n3
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).weaken ?_
  intro o₁ _ _ _ ⟨_, _, c1, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f1⟩
  bstep s4 a4
  bstep s3' a3
  bstep s2' a2
  bstep s1' a1'
  bstep s0 a0'
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  refine ⟨hcs, fun nz => ?_⟩
  have ep : V p.id = a0 := h1.2.trans e0
  have en : V n.id = a1 := h2.trans e1
  have h3 : V seq.id = V 14 := h3
  have h4 : V ref.id = V 15 := h4
  have h5 : V calls.id = V 16 := h5
  obtain ⟨j, hj, hj'⟩ := step_down nz
  rw [en, o1] at n2
  rw [← n2] at hj'
  rw [ep] at n3
  rw [h3, o1] at n1
  -- The words are those of the record.
  obtain ⟨R, hR⟩ : ∃ R, R = recordAt mem a0 := ⟨_, rfl⟩
  have rsq : V sq.id = R.seq := by rw [hR, r0.1, ep]; rfl
  have rpo : V posted.id = R.posted := by rw [hR, r0.2, ep]; rfl
  have rmi : mint.v V = R.mint := by rw [hR, i1, q1, ep]; rfl
  have ram : V amount.id = R.amount := by rw [hR, r3.1, q3, ep]; rfl
  have rkd : V kd.id = R.kindDec := by rw [hR, r3.2, q3, ep]; rfl
  have rre : refund.v V = R.refund := by rw [hR, i4, q4, ep]; rfl
  have rto : recipient.v V = R.recipient := by rw [hR, i6, q6, ep]; rfl
  have rpa : payload.v V = R.payload := by rw [hR, i8, q8, ep]; rfl
  have list : recordsAt mem (j + 1) a0 = R :: recordsAt mem j (a0 + 10#64) := by rw [hR]; rfl
  -- The records after this one: none, and the last lane's checks; or what the next lane found.
  have tail : ∃ ds : List Crossing, Taken H (V 15) (V 14 + 1#64) (recordsAt mem j (a0 + 10#64)) ds ∧
      (∀ r ∈ recordsAt mem j (a0 + 10#64), r.Carried Q) ∧
      ChainIn H Q (acc'.v V) (inBlocks ds) ∧ chainFrom H (acc'.v V) (inBlocks ds) = DW.v V (dwAt 6) ∧
      (List.range 5).map (spineWord mem (V out.id)) = (linked keccakF24 (k'.v V) (recordsAt mem j (a0 + 10#64))).words ++ [V 16] := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      refine ⟨[], .nil _, fun _ h => absurd h List.not_mem_nil, trivial, f1 tt, ?_⟩
      rw [hout, off, ← h5]
      exact sv3a_spine (a0' tt) (a1' tt) (a2 tt) (a3 tt) (a4 tt)
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      have c := c1 tt rfl
      dsimp only at c
      rw [r1, sv3a_record_contract] at c
      have next : ∃ ds : List Crossing, Taken H (V ref.id) (V seq'.id) (recordsAt mem (V n'.id).toNat (V p'.id)) ds ∧
          (∀ r ∈ recordsAt mem (V n'.id).toNat (V p'.id), r.Carried Q) ∧
          ChainIn H Q (acc'.v V) (inBlocks ds) ∧ chainFrom H (acc'.v V) (inBlocks ds) = DW.v V (dwAt 6) ∧
          (List.range 5).map (spineWord mem (V o₁.id)) = (linked keccakF24 (k'.v V) (recordsAt mem (V n'.id).toNat (V p'.id))).words ++ [V calls.id] :=
        c.2 z'
      rw [hj', n3, n1, h4, h5] at next
      rw [hout, on]
      exact next
  obtain ⟨ds, taken, carriedAll, cin, ce, words⟩ := tail
  -- The crossing it enters as.
  have t1 : (V tok.id).getLsbD 0 = decide (R.mint ≠ Dg.zero) := by rw [t1, maskOf_getLsbD_zero, rmi]
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have enters : EntersAs H R ⟨R.recipient, R.amount, V ckind.id, data.v V⟩ ∧ R.Carried Q := by
    unfold Record.Carried
    rw [w1, t1, vz, rmi, rre] at w2
    by_cases m : R.mint = Dg.zero
    · have off : decide (R.mint ≠ Dg.zero) = false := by simp [m]
      rw [off] at w2 t1
      have ek : V ckind.id = kValue := by rw [d5, t1]; exact h0
      rw [ek, w2.1, ite_eq_left m]
      exact ⟨.lamports R m, w2.2⟩
    · have on : decide (R.mint ≠ Dg.zero) = true := by simp [m]
      rw [on] at w2 t1
      have ek : V ckind.id = tokenKind R.decimals := by rw [d5, t1, d4, d3, d2, d1, rkd]; rfl
      rw [ek, w2.1, ite_eq_right m]
      exact ⟨.tokens R m, w2.2⟩
  have blocks : [recipient, data, (⟨one, amount, ckind, zero⟩ : DW)].map (DW.v V) =
      (⟨R.recipient, R.amount, V ckind.id, data.v V⟩ : Crossing).blocks 1#64 := by
    simp only [List.map_cons, List.map_nil, dwv, rto, ram, o1, h0, Crossing.blocks]
  rw [blocks] at w3
  rw [w3.1] at cin ce
  -- The vault's chain.
  have link : k'.v V = kLink keccakF24 (DW.v V (dwAt 10)) R := by
    rw [vk, vo]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, sv3a_wires, rsq, rpo, rmi, ram, rre, rto, rkd, rpa, g1, g2, o1, h0]
    rfl
  rw [link] at words
  rw [hj, list]
  refine ⟨⟨R.recipient, R.amount, V ckind.id, data.v V⟩ :: ds, .cons ?_ ?_ enters.1 taken, List.forall_mem_cons.2 ⟨enters.2, carriedAll⟩, ?_, ?_, words⟩
  · rw [← rsq, s1, h3]
  · rw [← rpo, ← h4]; exact s2
  · rw [sv3a_inBlocks]; exact ChainIn.append.2 ⟨w3.2, cin⟩
  · rw [sv3a_inBlocks, chainFrom_append]; exact ce

set_option maxHeartbeats 4000000 in
/-- **An exit's lane meets its contract.** -/
theorem sv3_out_region {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) outSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hsum : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  clear hvc
  show SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V _ true _ es₁ outProg (fun o _ _ => cs.length = 10 ∧ (a1 ≠ 0#64 →
    (cs.getD 8 0#64).toNat < lim →
    ChainIn H Q (dgAt cs 0) (outBlocks (crossingsAt mem a1.toNat a0)) ∧ chainFrom H (dgAt cs 0) (outBlocks (crossingsAt mem a1.toNat a0)) = dgAt cs 4 ∧
      (V o.id).toNat = (cs.getD 8 0#64).toNat + solTotal ((crossingsAt mem a1.toNat a0).map exitLeaf) ∧ (V o.id).toNat < lim))
  rw [← ha, ← ht, ← hsum]
  unfold outProg outProgAt
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  sv3a_carry sum h3
  bstep zero h0
  bstep one o1
  bstep two o2
  bfrag sv3a_readPair (by wlt) with to i0
  bstep p₂ q2
  bfrag sv3a_readPair (by wlt) with data i2
  bstep p₄ q4
  sv3a_read amt kind r4
  bfrag chainM_bwp hs _ (by dlt) (by dall) with acc' w3
  bstep low t1
  bstep kb t2
  bstep five t3
  sv3a_xor t t4
  sv3a_isz tok t5
  bfrag sv3a_someD (by dlt) with minted t6
  bstep other t7
  bstep add t8
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l1⟩
  have l1 := l1 rfl
  bstep sum' t9
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l2⟩
  have l2 := l2 rfl
  bstep n' n2
  bstep more m1
  bstep r r1
  bstep p' n3
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).weaken ?_
  intro o₁ _ _ _ ⟨_, _, c1, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f1⟩
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  refine ⟨hcs, fun nz small => ?_⟩
  have ep : V p.id = a0 := h1.2.trans e0
  have en : V n.id = a1 := h2.trans e1
  have h3 : V sum.id = V 10 := h3
  obtain ⟨j, hj, hj'⟩ := step_down nz
  rw [en, o1] at n2
  rw [← n2] at hj'
  rw [ep] at n3
  -- The words are those of the exit.
  obtain ⟨x, hx⟩ : ∃ x, x = crossingAt mem a0 := ⟨_, rfl⟩
  have rto : to.v V = x.to := by rw [hx, i0, ep]; rfl
  have rda : data.v V = x.data := by rw [hx, i2, q2, ep]; rfl
  have ram : V amt.id = x.n := by rw [hx, r4.1, q4, ep]; rfl
  have rki : V kind.id = x.kind := by rw [hx, r4.2, q4, ep]; rfl
  have list : crossingsAt mem (j + 1) a0 = x :: crossingsAt mem j (a0 + 5#64) := by rw [hx]; rfl
  -- The exits after this one: none, and the last lane's check; or what the next lane found.
  have tail : ChainIn H Q (acc'.v V) (outBlocks (crossingsAt mem j (a0 + 5#64))) ∧
      chainFrom H (acc'.v V) (outBlocks (crossingsAt mem j (a0 + 5#64))) = DW.v V (dwAt 6) ∧
      (V out.id).toNat = (V sum'.id).toNat + solTotal ((crossingsAt mem j (a0 + 5#64)).map exitLeaf) ∧ (V out.id).toNat < lim := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      rw [hout, off]
      exact ⟨trivial, f1 tt, rfl, l2⟩
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      have c := c1 tt rfl
      dsimp only at c
      rw [r1, sv3a_out_contract] at c
      have next : ChainIn H Q (acc'.v V) (outBlocks (crossingsAt mem (V n'.id).toNat (V p'.id))) ∧
          chainFrom H (acc'.v V) (outBlocks (crossingsAt mem (V n'.id).toNat (V p'.id))) = DW.v V (dwAt 6) ∧
          (V o₁.id).toNat = (V sum'.id).toNat + solTotal ((crossingsAt mem (V n'.id).toNat (V p'.id)).map exitLeaf) ∧ (V o₁.id).toNat < lim :=
        c.2 z' l2
      rw [hj', n3] at next
      rw [hout, on]
      exact next
  obtain ⟨cin, ce, total, fits⟩ := tail
  have blocks : [to, data, (⟨two, amt, kind, zero⟩ : DW)].map (DW.v V) = x.blocks 2#64 := by
    simp only [List.map_cons, List.map_nil, dwv, rto, rda, ram, rki, o2, h0, Crossing.blocks]
  rw [blocks] at w3
  rw [w3.1] at cin ce
  -- What is added are the lamports of its leaf.
  have eadd : (V add.id).toNat = if x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero then 0 else x.n.toNat := by
    have bit : (V other.id).getLsbD 0 = decide (x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero) := by
      rw [t7, BitVec.getLsbD_and, t5, t6, maskOf_getLsbD_zero, maskOf_getLsbD_zero, t4, t3, t2, t1, rki, rda, Bool.decide_and]
      simp only [BitVec.xor_eq_zero_iff]
    rw [t8, bit, h0, ram]
    by_cases c : x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero
    · rw [ite_eq_left c, ite_eq_left (decide_eq_true c)]; rfl
    · rw [ite_eq_right c, ite_eq_right (by rw [decide_eq_false c]; decide)]
  have esum : (V sum'.id).toNat = (V 10).toNat + (V add.id).toNat := by
    have a := lt_lim small
    have b := lt_lim l1
    rw [t9, h3, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hj, list]
  refine ⟨?_, ?_, ?_, fits⟩
  · rw [sv3a_outBlocks]; exact ChainIn.append.2 ⟨w3.2, cin⟩
  · rw [sv3a_outBlocks, chainFrom_append]; exact ce
  · rw [total, esum, eadd, sv3a_solTotal, Nat.add_assoc]

#assert_std_axioms sv3a_twoBlocksK sv3a_someD sv3a_readPair sv3_record_region sv3_out_region

end PanZk.Zkvm.SolanaSquared.Book

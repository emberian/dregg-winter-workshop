-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryIds
import PanZk.Zkvm.SolanaSquaredBook.Signed
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramSound
import PanZk.Zkvm.SolanaSquaredFoldSound
import Dsig.Tooth

/-!
# The signature read by the Agile book

Region 10 opens the four chains of each byte and region 9 climbs the key tree.
The rules follow `RegionsSig` and `RegionsClimb`, keeping the actual records at
both input pointers. The recursive calls are discharged from `BookSem` by their
region numbers. `signedAgileM_at_bwp` puts the results together for the supplied
message, root, nonce and salt. No identification of a signer is inferred.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (blocksAt)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap}

private def atRegion (id : Nat) (C : RegionContract) : BookContracts agileBook :=
  fun k heap a b cs ret => k = id → C heap a b cs ret

private theorem atRegion_self (id : Nat) (C : RegionContract) : atRegion id C id = C := by
  funext heap a b cs ret
  exact propext ⟨fun h => h rfl, fun h _ => h⟩

/-- Induction over the actual subcalls, using the book's unique 64-bit dispatch. -/
private theorem recursive_run {src : SemSrc} {id : Nat} {C : RegionContract}
    (lookup : agileBook.srcs[id]? = some src) (number : src.regionId = id)
    (region : RegionSatisfiesContract agileBook sponge (atRegion id C) src)
    {r : SRec} (h : BookSem agileBook mem sponge r) (ok : r.status = 0#64)
    (rid : r.region.toNat = id) : C mem r.arg0 r.arg1 r.carry r.ret := by
  induction h with
  | mk r calls run _ ih =>
    obtain ⟨s, hs, hr, len, rs, ret, _, st, filt, log⟩ := run
    have eq : s = src := agile_lookup id src lookup s hs (by
      rw [hr, ← rid, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    subst s
    rw [← ret]
    refine region mem _ _ _ _ rs len (st.trans ok) ?_ number
    intro qr hqr
    refine ⟨log qr hqr, fun c hc => ih c ?_⟩
    rw [← filt]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

private theorem blocks_length (heap : Heap) (p : Word) (n : Nat) :
    (blocksAt heap p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ _ ih => rw [blocksAt, List.length_cons, ih]

/-- The siblings are the records starting at the caller's first argument. -/
def climbAt (H : Comp) (Q : Asked) : RegionContract := fun heap p n cs ret =>
  Path H Q (blocksAt heap p n.toNat) (cs.getD 0 0#64).toNat (dgAt cs 1) (recAt heap (heap ret).1) ∧
  Path H Q (blocksAt heap p n.toNat) (cs.getD 0 0#64).toNat (dgAt cs 5) (recAt heap (heap ret).2)

set_option maxHeartbeats 2000000 in
private theorem climbAgile_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract agileBook sponge (atRegion climbId (climbAt H Q)) climbSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hi : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hv : DW.v V (dwAt 3) = dgAt cs 1 := Dg.ext (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide))
  have hw : DW.v V (dwAt 7) = dgAt cs 5 := Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  clear hvc hcs
  rw [atRegion_self]
  unfold climbAt
  rw [← hi, ← hv, ← hw]
  unfold climbAgileProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  bstep zero h4
  bstep one h5
  bstep self hself
  bstep more h6
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with s h7
  bstep odd h8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l h9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r h10
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro v' _ _ _ ⟨_, hv', h11⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l' h12
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r' h13
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro w' _ _ _ ⟨_, hw', h14⟩
  have ⟨_, _, _, _⟩ := hv'
  have ⟨_, _, _, _⟩ := hw'
  bstep idx' h15
  bstep p' h16
  bstep n' h17
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, h18, _⟩
  bstep last h19
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h20⟩
  bfrag allocD_bwp (by dlt) with x h21
  bfrag allocD_bwp (by dlt) with y h22
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h23, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h24⟩
  have hp : V p.id = a0 := h1.2.trans e0
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V idx.id = V 2 := by assumption
  rw [h2] at h6 h17
  rw [h3] at h8 h15 h20
  rw [h6, maskOf_getLsbD_zero] at h24
  rw [h24]
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h19, h6, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h23 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have e₁ : recAt mem (mem (V e.id)).1 = DW.v V (dwAt 3) := by rw [c]; exact h21 t
    have e₂ : recAt mem (mem (V e.id)).2 = DW.v V (dwAt 7) := by rw [c]; exact h22 t
    refine ⟨⟨?_, e₁.symm⟩, ⟨?_, e₂.symm⟩⟩ <;> (rw [h20 t, h4]; rfl)
  · have on : (V more.id).getLsbD 0 = true := by rw [h6, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := h18 t rfl
    dsimp only at c
    rw [hself] at c
    have c := c rfl
    change Path H Q (blocksAt mem (V p'.id) (V n'.id).toNat) (V idx'.id).toNat (v'.v V) _ ∧
      Path H Q (blocksAt mem (V p'.id) (V n'.id).toNat) (V idx'.id).toNat (w'.v V) _ at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h17, h5, hj', h15, h16, hp] at c
    rw [show (V 2 >>> (1 : UInt8).toNat).toNat = (V 2).toNat / 2 from half _] at c
    obtain ⟨p₁, p₂⟩ := c
    obtain ⟨a₁, q₁⟩ := h11 t
    obtain ⟨a₂, q₂⟩ := h14 t
    rw [h9, h10, h8, maskOf_getLsbD_zero, odd_bit] at a₁ q₁
    rw [h12, h13, h8, maskOf_getLsbD_zero, odd_bit] at a₂ q₂
    have sib : s.v V = recAt mem a0 := by rw [h7 t, hp]
    rw [hj, blocksAt, ← sib]
    constructor
    · unfold Path
      by_cases m : (V 2).toNat % 2 = 1
      · simp only [m, decide_true, ite_true] at a₁ q₁ ⊢
        exact ⟨q₁, by rw [← a₁]; exact p₁⟩
      · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₁ q₁ ⊢
        exact ⟨q₁, by rw [← a₁]; exact p₁⟩
    · unfold Path
      by_cases m : (V 2).toNat % 2 = 1
      · simp only [m, decide_true, ite_true] at a₂ q₂ ⊢
        exact ⟨q₂, by rw [← a₂]; exact p₂⟩
      · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₂ q₂ ⊢
        exact ⟨q₂, by rw [← a₂]; exact p₂⟩

/-- The path contract follows from an actual successful region 9 record. -/
theorem climbAgile_run (hs : IsComp H Q sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) (ok : r.status = 0#64) (id : r.region.toNat = climbId) :
    climbAt H Q mem r.arg0 r.arg1 r.carry r.ret :=
  recursive_run rfl climbSrc_id (climbAgile_region hs) run ok id

/-- Four digests from each lane, including the first lane before the test for a recursive call.
The word counter is decremented before that test. -/
def linksAt (H : Comp) (Q : Asked) (heap : Heap) (p : Word) (n m : Nat)
    (acc : Dg) (sum : Word) (key : Dg) : Prop :=
  let xs := blocksAt heap p (4 * n)
  EndsIn H Q xs m ∧ ChainIn H Q acc (ends H xs m) ∧
    chainFrom H acc (ends H xs m) = key ∧ sum + w64 (digitSum (4 * n) m) = w64 sigSum

def sigAt (H : Comp) (Q : Asked) : RegionContract := fun heap p n cs ret =>
  linksAt H Q heap p ((n - 1#64).toNat + 1) (dgAt cs 0).nat (dgAt cs 4) (cs.getD 8 0#64) (recAt heap ret)

private theorem blocks_byte (heap : Heap) (p : Word) (n : Nat) :
    blocksAt heap p (4 * (n + 1)) =
      recAt heap p :: recAt heap (p + 2#64) :: recAt heap (p + 4#64) :: recAt heap (p + 6#64) ::
        blocksAt heap (p + 8#64) (4 * n) := by
  rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
  simp only [blocksAt, BitVec.add_assoc]
  rfl

private theorem dec_count {x : Word} (h : x ≠ 0#64) : (x - 1#64).toNat + 1 = x.toNat := by
  obtain ⟨j, a, b⟩ := step_down h
  rw [a, b]

set_option maxHeartbeats 2000000 in
private theorem sigAgile_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract agileBook sponge (atRegion sigId (sigAt H Q)) sigSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hm : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ha : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hsum : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  clear hvc hcs
  rw [atRegion_self]
  unfold sigAt
  rw [← hm, ← ha, ← hsum]
  unfold sigAgileProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro sum _ _ _ ⟨_, _, _, _, h3⟩
  (try dsimp only)
  bstep zero h4
  bstep one h5
  bstep self h6
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₀ _ _ _ ⟨_, hl₀, _, s₀, k₀⟩
  have ⟨_, _, _, _⟩ := hl₀
  bstep p₁ h8
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₁ _ _ _ ⟨_, hl₁, _, s₁, k₁⟩
  have ⟨_, _, _, _⟩ := hl₁
  bstep p₂ h9
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₂ _ _ _ ⟨_, hl₂, _, s₂, k₂⟩
  have ⟨_, _, _, _⟩ := hl₂
  bstep p₃ h10
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₃ _ _ _ ⟨_, hl₃, _, s₃, k₃⟩
  have ⟨_, _, _, _⟩ := hl₃
  bstep b0 h17
  bstep b1 h18
  bstep ma h19
  bstep b2 h20
  bstep b3 h21
  bstep mb h22
  bstep b4 h23
  bstep b5 h24
  bstep mc h25
  bstep md h26
  bstep p' h27
  bstep n' h28
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (sig_carry (m := ⟨ma, mb, mc, md⟩) (by dlt) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by wlt))).weaken ?_
  intro next _ _ _ ⟨_, _, h29, _⟩
  bstep last h30
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep t h31
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h32⟩
  refine (allocD_bwp (by dlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h33⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h34⟩
  have hp : V p.id = a0 := h1.2.trans e0
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V sum.id = V 10 := by assumption
  rw [h2, h5] at h28
  rw [h7, maskOf_getLsbD_zero] at h34
  rw [h34]
  rw [← h28]
  -- The recursive call starts eight cells later with the next byte of the message.
  have rest : linksAt H Q mem (V p'.id) (V n'.id).toNat ((DW.v V (dwAt 2)).nat / 256)
      (l₃.1.v V) (V l₃.2.id) (recAt mem (if decide (V n'.id ≠ 0#64) = true then V next.id else V e.id)) := by
    by_cases z' : V n'.id = 0#64
    · have on : (V last.id).getLsbD 0 = true := by rw [h30, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      simp only [z', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨trivial, trivial, (h33 tt).symm, ?_⟩
      rw [h32 tt, h31]
      show BitVec.ofNat 64 sigSum + w64 0 = w64 sigSum
      exact BitVec.add_zero _
    · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      simp only [ne_eq, z', not_false_eq_true, decide_true, ite_true]
      have c := h29 tt rfl
      dsimp only at c
      rw [h6] at c
      have c := c rfl
      change linksAt H Q mem (V p'.id) ((V n'.id - 1#64).toNat + 1)
        (Dg.mk (V ma.id) (V mb.id) (V mc.id) (V md.id)).nat (l₃.1.v V) (V l₃.2.id) _ at c
      rw [dec_count z', h19, h22, h25, h17, h18, h20, h21, h23, h24, h26] at c
      change linksAt H Q mem (V p'.id) (V n'.id).toNat (shr8 (DW.v V (dwAt 2))).nat _ _ _ at c
      rw [shr8_nat] at c
      exact c
  obtain ⟨hin, hch, hk, hs'⟩ := rest
  have t₀ : (V (dwAt 2).a.id >>> (0 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat % 4 := digit0 (DW.v V (dwAt 2))
  have t₁ : (V (dwAt 2).a.id >>> (2 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 4 % 4 := digit1 (DW.v V (dwAt 2))
  have t₂ : (V (dwAt 2).a.id >>> (4 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 16 % 4 := digit2 (DW.v V (dwAt 2))
  have t₃ : (V (dwAt 2).a.id >>> (6 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 64 % 4 := digit3 (DW.v V (dwAt 2))
  rw [word_of_digit t₀] at s₀
  rw [word_of_digit t₁] at s₁
  rw [word_of_digit t₂] at s₂
  rw [word_of_digit t₃] at s₃
  have k₀ := k₀ rfl
  have k₁ := k₁ rfl
  have k₂ := k₂ rfl
  have k₃ := k₃ rfl
  rw [t₀] at k₀
  rw [t₁] at k₁
  rw [t₂] at k₂
  rw [t₃] at k₃
  obtain ⟨w₀, q₀, e₀⟩ := k₀
  obtain ⟨w₁, q₁, e₁⟩ := k₁
  obtain ⟨w₂, q₂, e₂⟩ := k₂
  obtain ⟨w₃, q₃, e₃⟩ := k₃
  rw [e₀] at q₁ e₁
  rw [e₁] at q₂ e₂
  rw [e₂] at q₃ e₃
  rw [e₃] at hch hk
  unfold linksAt
  dsimp only
  rw [blocks_byte, ← hp, ← h8, ← h9, ← h10, ← h27]
  refine ⟨(endsIn_byte ..).2 ⟨w₀, w₁, w₂, w₃, hin⟩, ?_, ?_, ?_⟩
  · rw [ends_byte]; exact ⟨q₀, q₁, q₂, q₃, hch⟩
  · rw [ends_byte]; exact hk
  · rw [digitSum_byte, ← hs', s₃, s₂, s₁, s₀, h3]
    simp only [w64, BitVec.ofNat_add, BitVec.add_assoc]

/-- The chain values and sum from the actual region 10 run. -/
theorem sigAgile_run (hs : IsComp H Q sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) (ok : r.status = 0#64) (id : r.region.toNat = sigId) :
    sigAt H Q mem r.arg0 r.arg1 r.carry r.ret :=
  recursive_run rfl sigSrc_id (sigAgile_region hs) run ok id

variable {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- The context and steward are the supplied digests. The salt and both sequences of
witness records are exactly those passed to the active call. -/
theorem signedAgileM_at_bwp (hs : IsComp H Q sponge) {l vk : DW} {nonce salt sig ksib zero : W .u64}
    (hl : l.Lt n) (hv : vk.Lt n) (hi : nonce.id < n) (hsalt : salt.id < n) (hsig : sig.id < n)
    (hk : ksib.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (signedAgileM l vk nonce salt sig ksib zero)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → SigOk H Q (vk.v V) (V nonce.id).toNat (l.v V)
        ⟨V salt.id, blocksAt mem (V sig.id) sigChains⟩ (blocksAt mem (V ksib.id) keyDepth))) := by
  unfold signedAgileM
  dsimp only
  bstep kSig hsigId
  bstep kClimb hclimbId
  bstep lanes hlanes
  bstep low hlow
  bstep place hplace
  bstep top htop
  bstep unused hless
  bstep gen hgen
  bfrag hashD_bwp hs (by dlt) (by dlt) with msg hmsg
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt)
    (sig_carry (a := ⟨zero, gen, zero, zero⟩) (by dlt) (by dlt) (by wlt))) ?_
  intro o _ _ _ ⟨_, _, runSig, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro key _ _ _ ⟨_, hkeyLt, hkey⟩
  have ⟨_, _, _, _⟩ := hkeyLt
  bstep depth hdepth
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  intro c _ _ _ ⟨_, _, runClimb, _⟩
  bstep pair hpair
  bfrag readD_bwp (by wlt) with root hroot
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine ⟨by omega, fun t => ?_⟩
  have esig := sigAgile_run hs (runSig t) rfl
    (by dsimp only; rw [hsigId]; rfl)
  have eclimb := climbAgile_run hs (runClimb t) rfl
    (by dsimp only; rw [hclimbId]; rfl)
  dsimp only at esig eclimb
  rw [hlanes] at esig
  rw [hdepth] at eclimb
  have esig : linksAt H Q mem (V sig.id) 32 (msg.v V).nat (DW.v V ⟨zero, gen, zero, zero⟩) (V zero.id) (recAt mem (V o.id)) := esig
  have up : Path H Q (blocksAt mem (V ksib.id) keyDepth) (V place.id).toNat (key.v V)
      (recAt mem (mem (V c.id)).1) := eclimb.1
  have at_ : (V place.id).toNat = (V nonce.id).toNat % 2 ^ keyDepth := by rw [hplace, hlow]; exact place_word _
  obtain ⟨hin, hch, open_, sum⟩ := esig
  obtain ⟨em, qm⟩ := hmsg t
  have salt_ : DW.v V ⟨salt, zero, zero, zero⟩ = saltOf (V salt.id) := by simp only [DW.v, h0]; rfl
  have start_ : DW.v V ⟨zero, gen, zero, zero⟩ = genOf (V nonce.id).toNat := by
    simp only [DW.v, h0, hgen, genOf]
    rw [← gen_word]; rfl
  rw [salt_] at em qm
  rw [em] at hin
  rw [start_, em] at hch open_
  rw [h0, em] at sum
  have eq := hsame t
  rw [hroot t, (hpair t).1] at eq
  change recAt mem (mem (V c.id)).1 = vk.v V at eq
  rw [eq, hkey t, ← open_, at_] at up
  exact ⟨blocks_length .., blocks_length .., qm, sum_of_word sum, hin, hch, up⟩

/-- Interface for the guarded Step, Replace and signature-term checks. -/
theorem signedAgileM_bwp (hs : IsComp H Q sponge) {l vk : DW} {nonce salt sig ksib zero : W .u64}
    (hl : l.Lt n) (hv : vk.Lt n) (hi : nonce.id < n) (hsalt : salt.id < n) (hsig : sig.id < n)
    (hk : ksib.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (signedAgileM l vk nonce salt sig ksib zero)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → ∃ s path, SigOk H Q (vk.v V) (V nonce.id).toNat (l.v V) s path)) := by
  refine (signedAgileM_at_bwp hs hl hv hi hsalt hsig hk hz h0).weaken ?_
  exact fun _ _ _ _ ⟨le, h⟩ => ⟨le, fun t => ⟨_, _, h t⟩⟩

open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (ScopedSemSponge)
open Contract (comp blk isComp_scoped)

/-- In a scoped trace, absence of this context and salt or a wrong digit sum
rules out an active check, even if some other salt would pass. -/
#tooth missing_or_wrong_salt_check :
    ∀ {f : Sponge64} {blocks : List Block64} {ctx steward : DW} {nonce salt sig ksib zero : W .u64},
    ctx.Lt n → steward.Lt n → nonce.id < n → salt.id < n → sig.id < n → ksib.id < n → zero.id < n →
    V zero.id = 0#64 →
    (blk (ctx.v V) (saltOf (V salt.id)) ∉ blocks ∨
      digitSum sigChains (salted (comp f) (ctx.v V) (V salt.id)) ≠ sigSum) →
    SemBWP mem (ScopedSemSponge f (· ∈ blocks)) (BookSem agileBook mem (ScopedSemSponge f (· ∈ blocks)))
      V g gVal n es (signedAgileM ctx steward nonce salt sig ksib zero) (fun _ _ _ => gVal = false) := by
  intro f blocks ctx steward nonce salt sig ksib zero hl hv hi hsalt hsig hk hz h0 bad
  refine (signedAgileM_at_bwp (isComp_scoped f (· ∈ blocks)) hl hv hi hsalt hsig hk hz h0).weaken ?_
  intro _ _ _ _ ⟨_, checked⟩
  cases gVal with
  | false => rfl
  | true =>
    obtain ⟨_, _, askedHere, sum, _⟩ := checked rfl
    exact False.elim (bad.elim (fun missing => missing askedHere) (fun wrong => wrong sum))

/-- The book interprets the signature symbol at the low word of the nonce.
The witness in `Signed` can use that exact word and the salt read by the call. -/
theorem signed_of_sigOk {steward ctx : Dg} {nonce : Word} {s : Sig} {path : List Dg}
    (h : SigOk H Q steward nonce.toNat ctx s path) :
    PanZk.ZkLean.AgileVerifier.Signed (bookInterp H Q).sg steward.nat ctx.nat := by
  refine ⟨nonce.toNat, s.salt.toNat, sg_val ⟨s, path, ?_⟩⟩
  rw [cellOf_nat, cellOf_nat, Nat.mod_eq_of_lt nonce.isLt]
  exact h

/-- A successful active check produces the verifier's `Signed` predicate at the
steward and context on its input wires. The nonce is the one read by the call. -/
theorem signedAgileM_signed (hs : IsComp H Q sponge) {ctx steward : DW} {nonce salt sig ksib zero : W .u64}
    (hl : ctx.Lt n) (hv : steward.Lt n) (hi : nonce.id < n) (hsalt : salt.id < n) (hsig : sig.id < n)
    (hk : ksib.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64)
    (len : es.vals.length = n) (hg : g.id < n) (active : (V g.id).getLsbD 0 = true) :
    let out := evalSOps (runSem (signedAgileM ctx steward nonce salt sig ksib zero) g n).2.2 es
    Agree V out → out.status = 0#64 → (∀ qr ∈ out.log, EnvLogOk mem sponge (BookSem agileBook mem sponge) qr) →
      PanZk.ZkLean.AgileVerifier.Signed (bookInterp H Q).sg (steward.v V).nat (ctx.v V).nat := by
  intro out agree ok log
  exact signed_of_sigOk (nonce := V nonce.id)
    (((signedAgileM_at_bwp hs hl hv hi hsalt hsig hk hz h0).hold len hg active agree ok log).2 rfl)

#assert_std_axioms climbAgile_run sigAgile_run signedAgileM_at_bwp signedAgileM_bwp
  missing_or_wrong_salt_check signed_of_sigOk signedAgileM_signed

end PanZk.Zkvm.SolanaSquared.Agile

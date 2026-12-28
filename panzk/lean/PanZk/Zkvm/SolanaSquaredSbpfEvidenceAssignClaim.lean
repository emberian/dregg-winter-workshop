-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignEmpty

/-! System Assign pays one signature fee and replaces the payer's empty
System account by an empty account of the requested owner. Both leaves
are the ledger's own encodings. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

namespace Assignment

def given (owner : Dg) (lam : Word) : Account :=
  .svm lam.toNat none (wide (dataHashSpec owner (0, [])))

def items (payer owner : Dg) (lam : Word) : List EvItem :=
  [.posted, .write payer (some (wallet (lam + feeW))) (given owner lam)]

def names (H : Comp) (salt payer : Dg) : List Dg := [H salt Dg.zero, payer]

/-- The assignment is a single write. The fee is restored in the old leaf
and charged once. The slot and fee are also bound in the claim trailer. -/
structure Effects (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (salt payer owner : Dg) (lam slot : Word) (tx claim : Dg) : Prop where
  rent : 128 * 0xa0f ≤ lam.toNat
  bounded : lam.toNat < 2^57
  fee : (lam + feeW).toNat = lam.toNat + 5000
  payload : Q salt Dg.zero
  names_in : ChainIn H Q Dg.zero (names H salt payer)
  transaction : tx = chain H (names H salt payer)
  account : ∀ s ∈ framedStates "solana-squared.account/v1" [(32, owner.words), (1, [0#64]), (0, [])],
    s.length = 25 ∧ sponge (s ++ p12List s)
  items_in : ∀ x ∈ items payer owner lam, x.In H Q tx
  blocks : ChainIn H Q Dg.zero (evBlocks H tx slot feeW (items payer owner lam))
  digest : claim = chain H (evBlocks H tx slot feeW (items payer owner lam))

theorem fee_exact {lam : Word} (h : lam.toNat < 2^57) :
    (lam + feeW).toNat = lam.toNat + 5000 := by
  rw [BitVec.toNat_add, show feeW.toNat = 5000 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- Project the actual statement that an evidence verifier receives. -/
theorem Effects.statement {salt payer owner tx claim : Dg} {lam slot : Word}
    (e : Effects H Q sponge salt payer owner lam slot tx claim) :
    let st := stOf tx slot feeW (items payer owner lam)
    st.before = [(wide payer, some (.svm (lam.toNat + 5000) none (wide (dataHashSpec Dg.zero (0, [])))))] ∧
    st.after = [(wide payer, .svm lam.toNat none (wide (dataHashSpec owner (0, []))))] ∧
    st.fee = 5000 ∧ st.calls = [] ∧ st.exits = [] := by
  dsimp only [stOf, items, wallet]
  rw [e.fee, dataHash_empty]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem leaf_bwp (hs : IsComp H Q sponge) {z lam : Wire} {key digest : DW}
    (hz : z.id < n) (vz : V z.id = 0#64) (hk : key.Lt n) (hd : digest.Lt n) (hl : lam.id < n) :
    SemBWP mem sponge C V g true n es
      (leafOf (zeroD z) key digest ⟨⟨z.id⟩, ⟨z.id⟩, z, z⟩ lam)
      (fun o n' _ =>
        let a := Account.svm (V lam.id).toNat none (wide (digest.v V))
        o.Lt n' ∧ o.v V = Book.leafOf H (key.v V) (some a) ∧
        ChainIn H Q Dg.zero (enc (wide (key.v V)) a)) := by
  unfold leafOf k
  dsimp only
  refine (SemBWP.of_semWP (wp_constW _)).step fun three _ _ _ ⟨_, h3, _, _⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun two _ _ _ ⟨_, h2, _, _⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun one _ _ _ ⟨_, h1, _, v1⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by dsimp only; omega) (by omega) h1)).step
    fun alt _ _ _ ⟨_, ha, _, va⟩ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by dsimp only; omega) (by omega) ha)).step
    fun tag _ _ _ ⟨_, ht, _, vt⟩ => ?_
  have vzD : (zeroD z).v V = Dg.zero := by simp [DW.v, zeroD, vz, Dg.zero]
  have h0 : (zeroD z).Lt n := dwLt hz hz hz hz
  refine (chainM_bwp hs _ (h0.mono (by omega)) ?_).weaken ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hk.mono (by omega)
    · exact hd.mono (by omega)
    · exact dwLt ht (by omega) (by omega) (by omega)
    all_goals exact h0.mono (by omega)
  intro o _ _ _ ⟨_, ho, h⟩
  have vt' : V tag.id = 1#64 := by simp [vt, va, vz, v1]
  have htag : DW.v V ⟨tag, lam, z, z⟩ = ⟨1#64, V lam.id, 0#64, 0#64⟩ := by
    simp only [DW.v, vt', vz]
  have hv := h rfl
  simp only [List.map_cons, List.map_nil, vzD, htag] at hv
  refine ⟨ho, ?_⟩
  simpa only [Book.leafOf, enc, nar_wide, w64, BitVec.ofNat_toNat, BitVec.setWidth_eq, chain] using hv

/- The transaction, the pair of leaves and the exact five-block claim.
The constant reader is abstracted so this rule uses only the common book
vocabulary. Its result must be the ledger's empty System account digest. -/
set_option maxHeartbeats 1600000 in
theorem claim_bwp (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {z lam slot : Wire} {salt payer owner tx : DW}
    (hz : z.id < n) (vz : V z.id = 0#64) (hl : lam.id < n) (ht : slot.id < n)
    (hsalt : salt.Lt n) (hk : payer.Lt n) (ho : owner.Lt n) (htx : tx.Lt n)
    (rent : 128 * 0xa0f ≤ (V lam.id).toNat) (bound : (V lam.id).toNat < 2^57)
    {empty : SemM DW}
    (he : ∀ {j s}, SemBWP mem sponge C V g true j s empty
      (fun o j' _ => j ≤ j' ∧ o.Lt j' ∧ o.v V = emptyData))
    {finish : DW → SemM Wire} {post : Wire → Nat → ESt → Prop}
    (done : ∀ (d : DW) m s, n ≤ m → d.Lt m →
      Effects H Q sponge (salt.v V) (payer.v V) (owner.v V) (V lam.id) (V slot.id) (tx.v V) (d.v V) →
      SemBWP mem sponge C V g true m s (finish d) post) :
    SemBWP mem sponge C V g true n es (do
      let zero := zeroD z
      sameD (← hashD (← chainM zero [← hashD salt zero]) payer) tx
      let ws ← framed "solana-squared.account/v1" [(32,owner.wires), (1,[z]), (0,[])]
      let none_ : Holds := ⟨⟨z.id⟩, ⟨z.id⟩, z, z⟩
      let pair ← chainM zero [← leafOf zero payer (← empty) none_ (← lam +w (← constW feeW)),
        ← leafOf zero payer (headD ws) none_ lam]
      let claim ← chainM zero [tx, ⟨← k 10,z,z,z⟩, ⟨← k 6,z,z,z⟩, pair, ⟨← k 9, ← constW feeW, slot, z⟩]
      finish claim) post := by
  have zL : (zeroD z).Lt n := dwLt hz hz hz hz
  have zV : (zeroD z).v V = Dg.zero := by simp [DW.v, zeroD, vz, Dg.zero]
  dsimp only
  refine (hashD_bwp hs hsalt zL).step fun a _ _ _ ⟨_, ha, hA⟩ => ?_
  refine (chainM_bwp hs [a] (zL.mono (by omega)) (by intro y hy; cases List.mem_singleton.mp hy; exact ha)).step
    fun b _ _ _ ⟨_, hb, hB⟩ => ?_
  refine (hashD_bwp hs hb (hk.mono (by omega))).step fun c _ _ _ ⟨_, hc, hC⟩ => ?_
  refine (sameD_bwp hc (htx.mono (by omega))).step fun _ _ _ _ ⟨_, hD⟩ => ?_
  obtain ⟨va, qa⟩ := hA rfl
  obtain ⟨vb, qb⟩ := hB rfl
  obtain ⟨vc, qc⟩ := hC rfl
  rw [zV] at va qa
  simp only [zV, List.map_cons, List.map_nil, va] at vb qb
  rw [vb] at vc qc
  have te : tx.v V = chain H (names H (salt.v V) (payer.v V)) := (hD rfl).symm.trans vc
  have tq : ChainIn H Q Dg.zero (names H (salt.v V) (payer.v V)) := ⟨qb.1, qc, trivial⟩
  refine (bwp_framed_logged hp "solana-squared.account/v1" [(32,owner.wires), (1,[z]), (0,[])] ?_).step ?_
  · intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact wires_lt (ho.mono (by omega))
    · intro w hw; rcases List.mem_singleton.1 hw with rfl; omega
    · exact fun _ h => absurd h List.not_mem_nil
  intro ws _ _ _ ⟨_, bw, lw, vw, qs⟩
  have hw := headD_lt' bw (by omega)
  have parts : ([(32,owner.wires), (1,[z]), (0,[])] : List Part).map (fun p => (p.1, vs V p.2)) =
      [(32, (owner.v V).words), (1, [0#64]), (0, [])] := by
    simp only [List.map_cons, List.map_nil, vs, DW.wires, Dg.words, DW.v, vz]
  rw [parts] at vw qs
  have dg : (headD ws).v V = dataHashSpec (owner.v V) (0, []) := by
    rw [headD_v' (by omega), vw]; rfl
  refine (SemBWP.step he) fun e _ _ _ ⟨_, le, ve⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW feeW)).step fun fee _ _ _ ⟨_, lf, _, vf⟩ => ?_
  refine (SemBWP.of_semWP (wp_addW (by omega) lf)).step fun old _ _ _ ⟨_, lo, _, vo⟩ => ?_
  refine (leaf_bwp hs (by omega) vz (hk.mono (by omega)) (le.mono (by omega)) lo).step
    fun bef _ _ _ ⟨lb, vb, qb⟩ => ?_
  refine (leaf_bwp hs (by omega) vz (hk.mono (by omega)) (hw.mono (by omega)) (by omega)).step
    fun aft _ _ _ ⟨la, va, qa'⟩ => ?_
  rw [vo, vf, ve] at vb qb
  rw [dg] at va qa'
  refine (chainM_bwp hs [bef, aft] (zL.mono (by omega)) ?_).step ?_
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact lb.mono (by omega)
    · cases List.mem_singleton.mp hy; exact la
  intro pair _ _ _ ⟨_, lp, pairOk⟩
  obtain ⟨vp, qp⟩ := pairOk rfl
  simp only [List.map_cons, List.map_nil, zV, vb, va] at vp qp
  have ok : ∀ x ∈ items (payer.v V) (owner.v V) (V lam.id), x.In H Q (tx.v V) := by
    intro x hx
    simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact True.intro
    refine ⟨qp, .svm _ _ (by unfold lim; omega) (narrow_wide _), qa', ?_⟩
    intro a h; cases h
    exact ⟨.svm _ _ (by rw [fee_exact bound]; unfold lim; omega) (narrow_wide _), qb⟩
  unfold k
  bstep ten v10
  bstep six v6
  bstep nine v9
  bstep fee' vf'
  refine (chainM_bwp hs _ (zL.mono (by omega)) ?_).step ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact htx.mono (by omega)
    · exact dwLt (by omega) (by omega) (by omega) (by omega)
    · exact dwLt (by omega) (by omega) (by omega) (by omega)
    · exact lp.mono (by omega)
    · exact dwLt (by omega) (by omega) (by omega) (by omega)
  intro d m s _ ⟨_, ld, hd⟩
  obtain ⟨vd, qd⟩ := hd rfl
  have postTag : DW.v V ⟨ten,z,z,z⟩ = Book.posted := by rw [DW.v, v10, vz]; rfl
  have writeTag : DW.v V ⟨six,z,z,z⟩ = ⟨6#64,0#64,0#64,0#64⟩ := by rw [DW.v, v6, vz]
  have tailTag : DW.v V ⟨nine,fee',slot,z⟩ = evEnd feeW (V slot.id) := by
    rw [DW.v, v9, vf', vz]; rfl
  simp only [List.map_cons, List.map_nil, zV, postTag, writeTag, tailTag, vp] at vd qd
  exact done d m s (by omega) ld ⟨rent, bound, fee_exact bound, qa, tq, te, qs, ok, qd, vd⟩

end Assignment

#assert_std_axioms Assignment.Effects.statement Assignment.claim_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

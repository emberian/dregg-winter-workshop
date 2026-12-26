-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Quorum
import PanZk.Zkvm.MlDsaBook.Sig

/-!
# Soundness of the device walk

The recursive call counts positions in the suffix. Moving back one device shifts
every such position by one, leaving zero free for the current signer. The count
may wrap only downwards. A poster offset that wraps cannot address the suffix.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp hashD_bwp sameD_bwp dwAt)
open PanZk.Bushel.PqSmartWallet (Bytes)
open PanZk.Bushel.PqQuorumWallet (dgB pq signedBytes)

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem shifted_position {i : Nat} {far len : Word} (hi : i < len.toNat)
    (he : i = (far - 1#64).toNat) : i.succ = far.toNat := by
  by_cases hz : far = 0#64
  · rw [hz] at he
    change i = 18446744073709551615 at he
    have := len.isLt
    omega
  have hf := BitVec.toNat_pos_of_ne_zero hz
  rw [BitVec.toNat_sub_of_le (show 1#64 ≤ far from hf)] at he
  change i = far.toNat - 1 at he
  omega

private theorem signed_cons {H : Comp} {Q : Asked} {n c need far : Word}
    {acc goal dev d : Dg} {alone on_ : Bool}
    (hn : n ≠ 0#64) (hq : Q acc dev)
    (position : alone = true → on_ = true → far = 0#64)
    (opened : on_ = true → ∀ name : Bytes, name.length = 32 → dgB name = dev →
      ∃ a, pq.sv name (signedBytes d) a = true)
    (tail : SignedList H Q (n - 1#64) (H acc dev) goal (c + (if on_ then 1#64 else 0#64))
      need d (far - 1#64) alone) :
    SignedList H Q n acc goal c need d far alone := by
  obtain ⟨ds, hlen, hchain, heq, idxs, hdup, hneed, hall⟩ := tail
  have hnpos := BitVec.toNat_pos_of_ne_zero hn
  have len : (dev :: ds).length = n.toNat := by
    rw [List.length_cons, hlen, BitVec.toNat_sub_of_le (show 1#64 ≤ n from hnpos)]
    change n.toNat - 1 + 1 = n.toNat
    omega
  refine ⟨dev :: ds, len, ⟨hq, hchain⟩, heq, ?_⟩
  have hmap : (idxs.map Nat.succ).Nodup :=
    List.Pairwise.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)) hdup
  have shifted : ∀ i ∈ idxs.map Nat.succ, (alone = true → i = far.toNat) ∧
      ∃ x, (dev :: ds)[i]? = some x ∧ ∀ name : Bytes, name.length = 32 → dgB name = x →
        ∃ a, pq.sv name (signedBytes d) a = true := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    obtain ⟨pos, x, hx, hopen⟩ := hall j hj
    have hjlt : j < ds.length := (List.getElem?_eq_some_iff.1 hx).choose
    rw [hlen] at hjlt
    exact ⟨fun a => shifted_position hjlt (pos a), x, hx, hopen⟩
  cases on_ with
  | false =>
    simp only [Bool.false_eq_true, ite_false, BitVec.add_zero] at hneed
    exact ⟨_, hmap, by rw [List.length_map]; exact hneed, shifted⟩
  | true =>
    refine ⟨0 :: idxs.map Nat.succ, List.nodup_cons.2 ⟨by simp, hmap⟩, ?_, ?_⟩
    · rw [List.length_cons, List.length_map]
      simp only [ite_true, BitVec.toNat_add, show (1#64).toNat = 1 by rfl] at hneed
      have hb := Nat.mod_le (c.toNat + 1) (2 ^ 64)
      omega
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨fun a => by rw [position a rfl]; rfl, dev, rfl, opened rfl⟩
      exact shifted i hi

private theorem quorum_input {V : Nat → Word} {acc goal d : Dg} {c need far alone : Word}
    (hv : ∀ i < 16, V (2 + i) = (quorumWords acc goal c need d far alone).getD i 0#64) :
    (dwAt 2).v V = acc ∧ (dwAt 6).v V = goal ∧ V 10 = c ∧ V 11 = need ∧
    (dwAt 12).v V = d ∧ V 16 = far ∧ V 17 = alone :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   hv 8 (by decide), hv 9 (by decide),
   Dg.ext (hv 10 (by decide)) (hv 11 (by decide)) (hv 12 (by decide)) (hv 13 (by decide)),
   hv 14 (by decide), hv 15 (by decide)⟩

set_option maxHeartbeats 2000000 in
theorem quorum_region {book : SemBook} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (K : BookContracts book)
    (h₁₆ : K 16 = sigC) (h₁₇ : K 17 = quorumC H Q) :
    RegionSatisfiesContract book sponge K quorumSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₇]
  unfold quorumProg
  mstep p hp
  mstep n hn
  mstep c hc
  mstep need hneed
  mstep far hfar
  mstep alone halone
  mstep zero h0
  mstep one h1
  refine (digestAt_bwp (by widx)).step ?_
  intro dev _ _ _ ⟨_, bdev, _⟩
  mstep q hq
  mstep s hsread
  mstep on_ hon
  mstep here hhere
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, hpos⟩
  mstep ks hks
  mstep t ht
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    obtain ⟨_, _, _, _⟩ := bdev
    simp only [DW.wires, dwAt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> try dsimp only
    all_goals omega)).weaken ?_
  intro ret _ _ _ ⟨_, _, hcall, _⟩
  unfold oneIf
  mstep up hup
  mstep c' hc'
  refine (hashD_bwp hs (by constructor <;> dsimp only [dwAt] <;> omega)
    (bdev.mono (by omega))).step ?_
  intro acc' _ _ _ ⟨_, bacc', hacc'⟩
  mstep n' hn'
  mstep more hmore
  mstep last hlast
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (bacc'.mono (by omega)) (by constructor <;> dsimp only [dwAt] <;> omega)).step ?_
  intro _ _ _ _ ⟨_, heq⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by widx) (by widx))).weaken ?_
  intro _ _ _ _ ⟨_, _, henough⟩
  mstep p' hp'
  mstep far' hfar'
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx)
    (quorum_carry (bacc'.mono (by omega)) (by constructor <;> dsimp only [dwAt] <;> omega)
      (by widx) (by widx) (by constructor <;> dsimp only [dwAt] <;> omega) (by widx) (by widx)) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩
  intro hne roots acc goal count threshold d off solo ecs
  subst cs
  obtain ⟨eacc, egoal, ec, eneed, ed, efar, ealone⟩ := quorum_input hvc
  have hlen := hn.trans e1
  have hcount := hc.trans ec
  have hthreshold := hneed.trans eneed
  have hoff := hfar.trans efar
  have hsolo := halone.trans ealone
  obtain ⟨hash, asked⟩ := hacc' rfl
  rw [eacc] at hash asked
  refine signed_cons (on_ := (V on_.id).getLsbD 0) hne asked ?_ ?_ ?_
  · intro soloT onT
    have eq := hpos (by simp [hsolo, soloT])
    rw [eq, hhere, maskOf_getLsbD_zero, hoff, h0, decide_eq_true_eq] at onT
    exact onT
  · intro onT name len ename
    have call := hcall (by simp [onT]) rfl
    rw [hks, show cSig.toNat = 16 by rfl, h₁₆, ht] at call
    rw [← ed]
    exact sigC_opens len ename roots (b := V s.2.id) call
  · rw [← hash, ← egoal, ← hthreshold, ← ed, ← hsolo]
    have count' : V c'.id = count + (if (V on_.id).getLsbD 0 then 1#64 else 0#64) := by
      rw [hc', hup, hcount, h1, h0]
    rw [h1, hlen] at hn'
    rw [h1, hoff] at hfar'
    rw [← count', ← hn', ← hfar']
    by_cases done : V n'.id = 0#64
    · have end_ : (true && (V last.id).getLsbD 0) = true := by
        rw [hlast, hmore, done]; decide
      rw [done]
      exact ⟨[], rfl, trivial, heq end_, [], List.nodup_nil, henough end_,
        fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨_, _, next⟩ := hnext (by simp [hmore, done])
      have next := next rfl
      rw [show cQuorum.toNat = 17 by rfl, h₁₇] at next
      exact next done roots _ _ _ _ _ _ (V alone.id) rfl

#assert_std_axioms quorum_region

end PanZk.Zkvm.WalletBook

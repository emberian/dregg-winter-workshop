-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Rules
import PanZk.Zkvm.WalletBook.QuorumSpec

/-!
# Region 17 and its two callers

The only way a device contributes to the count is a call to region 16 with that
device's name, the same message and the root table authenticated by the entry.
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

def quorumWords (acc goal : Dg) (c need : Word) (d : Dg) (far alone : Word) : List Word :=
  acc.words ++ (goal.words ++ ([c, need] ++ (d.words ++ [far, alone])))

def quorumC (H : Comp) (Q : Asked) : RegionContract := fun mem _ len cs _ =>
  len ≠ 0#64 → RootsOk mem cRoots →
  ∀ acc goal c need d far alone, cs = quorumWords acc goal c need d far alone →
    SignedList H Q len acc goal c need d far (alone.getLsbD 0)

theorem quorum_carry {n : Nat} {acc goal d : DW} {c need far : W .u64} {alone : W .mask}
    (ha : acc.Lt n) (hg : goal.Lt n) (hc : c.id < n) (hn : need.id < n)
    (hd : d.Lt n) (hf : far.id < n) (hal : alone.id < n) :
    ∀ w ∈ acc.wires ++ (goal.wires ++ ([c, need] ++ (d.wires ++ [far, (⟨alone.id⟩ : W .u64)]))), w.id < n := by
  intro w hw
  simp only [DW.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl) |
    (rfl | rfl | rfl | rfl) | rfl | rfl
  exact ha.a
  exact ha.b
  exact ha.c
  exact ha.d
  exact hg.a
  exact hg.b
  exact hg.c
  exact hg.d
  exact hc
  exact hn
  exact hd.a
  exact hd.b
  exact hd.c
  exact hd.d
  exact hf
  exact hal

section
variable {H : Comp} {Q : Asked} {book : SemBook} {sponge : SpongeRel} {mem : Heap}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem listM_bwp (K : BookContracts book) (h₁₇ : K 17 = quorumC H Q)
    {p len : W .u64} {acc goal : DW} {need : W .u64} {d : DW} {far : W .u64} {alone : W .mask}
    (hp : p.id < n) (hn : len.id < n) (ha : acc.Lt n) (hg : goal.Lt n) (hneed : need.id < n)
    (hd : d.Lt n) (hf : far.id < n) (hal : alone.id < n) :
    SemBWP mem sponge (ContractCallOk K mem) V g gVal n es (listM p len acc goal need d far alone)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → RootsOk mem cRoots → V len.id ≠ 0#64 ∧
        SignedList H Q (V len.id) (acc.v V) (goal.v V) 0#64 (V need.id) (d.v V)
          (V far.id) ((V alone.id).getLsbD 0))) := by
  unfold listM
  mstep zero h0
  mstep nz hnz
  refine (SemBWP.of_semWP (wp_requireW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, hreq⟩
  mstep k hk
  refine (bwp_callW (by widx) (by widx) (by widx)
    (quorum_carry (ha.mono (by omega)) (hg.mono (by omega)) (by widx) (by widx)
      (hd.mono (by omega)) (by widx) (by widx))).step ?_
  intro ret _ _ _ ⟨_, _, hcall, _⟩
  refine .pure fun _ _ _ => ⟨by omega, fun active roots => ?_⟩
  have hne := hreq active
  rw [hnz, maskOf_getLsbD_zero, decide_eq_true_eq] at hne
  have h := hcall active rfl
  rw [hk, show cQuorum.toNat = 17 by rfl, h₁₇] at h
  refine ⟨hne, h hne roots _ _ _ _ _ _ (V alone.id) ?_⟩
  rw [← h0]
  rfl

theorem newKeysM_bwp (hs : IsComp H Q sponge) (K : BookContracts book) (h₁₇ : K 17 = quorumC H Q)
    {p : W .u64} {keys d : DW} (hp : p.id < n) (hk : keys.Lt n) (hd : d.Lt n) :
    SemBWP mem sponge (ContractCallOk K mem) V g gVal n es (newKeysM p keys d)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → RootsOk mem cRoots → NewKeys H Q (keys.v V) (d.v V))) := by
  unfold newKeysM
  mstep zero h0
  mstep one h1
  mstep no hno
  refine (digestAt_bwp (by widx)).step ?_
  intro q _ _ _ ⟨_, bq, _⟩
  obtain ⟨ba, bb, bc, bd⟩ := bq
  mstep u1 h1a
  mstep u2 hac
  mstep u3 h1b
  mstep u4 hbc
  refine (hashD_bwp hs (x := zeroD zero) (y := ⟨q.a, q.b, q.c, zero⟩)
    (by constructor <;> dsimp only [zeroD] <;> omega) (by constructor <;> dsimp only <;> omega)).step ?_
  intro head _ _ _ ⟨_, bhead, hhead⟩
  mstep l hl
  refine (listM_bwp K h₁₇ (by widx) (by widx) (bhead.mono (by omega)) (hk.mono (by omega))
    (by widx) (hd.mono (by omega)) (by widx) (by widx)).weaken ?_
  intro _ _ _ _ ⟨_, hlist⟩
  refine ⟨by omega, fun active roots => ?_⟩
  obtain ⟨eh, asked⟩ := hhead active
  have hsig := (hlist active roots).2
  have ha := h1a active
  have hb := h1b active
  rw [h1] at ha hb
  rw [eh, hno, h0] at hsig
  simp only [zeroD, DW.v, h0] at asked hsig
  exact ⟨q.v V, ha, hac active, hb, hbc active, asked, hsig⟩

end

#assert_std_axioms listM_bwp newKeysM_bwp

end PanZk.Zkvm.WalletBook

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryIds
import PanZk.Zkvm.Word256Mul

/-!
# The two halves of the Agile word product

Region 21 publishes the low and high words at the returned pair. Both the
syntax checker and the interpreter read that pair through a guarded call.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (low high wp_mulW)
open PanZk.ZkLean.AgileVerifier (op64)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask}
  {gVal : Bool} {n : Nat} {es : ESt}

/-- Each word multiplication contributes these two limbs with no lost bits. -/
theorem mul64_split (a b : Word) :
    (low a b).toNat + 2 ^ 64 * (high a b).toNat = a.toNat * b.toNat := by
  have h := Word256.lt_mul_pow (m := 1) (n := 1) a.isLt b.isLt
  rw [Word256.pow64_succ 1] at h
  unfold low high
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h)]
  exact Nat.mod_add_div _ _

/-- Transfer a rule for a product region to an actual successful call record.
The reply log and its children come from the same book derivation. -/
theorem mulRegion_of_bwp {r : SRec} (id : Nat) (name : String) (nc : Nat) (prog : SemM (W .u64))
    (lookup : agileBook.srcs[id]? = some (SemM.regionC id name 1 nc prog))
    (P : Word → Word → List Word → Word → Prop)
    (rule : ∀ (a b : Word) (cs : List Word), cs.length = nc → ∀ (V : Nat → Word) (s : ESt),
      V 0 = a → V 1 = b → (∀ i < nc, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge (BookSem agileBook mem sponge) V ⟨2 + nc⟩ true (3 + nc) s prog
        (fun o _ _ => P a b cs (V o.id)))
    (sem : BookSem agileBook mem sponge r) (hr : r.region = BitVec.ofNat 64 id) (ok : r.status = 0#64) :
    P r.arg0 r.arg1 r.carry r.ret := by
  cases sem with
  | mk r calls run children =>
    obtain ⟨src, hs, hid, hlen, rs, hret, _, hst, hcalls, hlog⟩ := run
    have eq := agile_lookup id _ lookup src hs (hid.trans hr)
    subst src
    rw [← hret]
    refine Closing.meets_of_bwp id name 1 nc prog rule _ _ _ _ rs hlen (hst.trans ok) ?_
    intro qr hqr
    refine ⟨hlog qr hqr, fun c hc => children c ?_⟩
    rw [← hcalls]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

theorem mul64_region {r : SRec} (sem : BookSem agileBook mem sponge r)
    (hr : r.region = BitVec.ofNat 64 mul64Id) (ok : r.status = 0#64) :
    mem r.ret = (low r.arg0 r.arg1, high r.arg0 r.arg1) := by
  refine mulRegion_of_bwp mul64Id "ssq_agile_mul64" 0 mul64Prog rfl
    (fun a b _ ret => mem ret = (low a b, high a b)) ?_ sem hr ok
  intro a b _ _ V s h0 h1 _
  unfold mul64Prog
  refine (SemBWP.of_semWP (wp_arg0W _ (by decide))).step ?_
  intro x _ _ _ ⟨_, _, _, _, hx⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro y _ _ _ ⟨_, _, _, _, hy⟩
  refine (SemBWP.of_semWP (wp_mulW (by omega) (by omega))).step ?_
  intro m _ _ _ ⟨_, ⟨_, _⟩, lo, hi⟩
  bstep c hc
  refine .pure fun _ _ _ => ?_
  rw [lo, hi, hx, hy, h0, h1] at hc
  exact hc

theorem mul64M_bwp {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (mul64M a b)
      (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
        (gVal = true → V o.1.id = low (V a.id) (V b.id) ∧ V o.2.id = high (V a.id) (V b.id))) := by
  unfold mul64M
  bstep k hk
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)).step ?_
  intro ptr _ _ _ ⟨_, _, call, _⟩
  refine (bwp_consReadW (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, h₁, h₂, read, _⟩
  refine ⟨by omega, ⟨h₁, h₂⟩, fun t => ?_⟩
  have h : mem (V ptr.id) = (low (V a.id) (V b.id), high (V a.id) (V b.id)) :=
    mul64_region (call t) hk rfl
  simpa only [W.toConsPtr, h] using read t

/-- The mask disjunction of the ALU and the overflow checks of the multiplier
both use this fold on actual wire values. -/
theorem aluOr_bwp {α : SemTy} {K : SRec → Prop} {x : W α} {xs : List (W α)}
    (hx : x.id < n) (hs : ∀ w ∈ xs, w.id < n) :
    SemBWP mem sponge K V g gVal n es (orAllW x xs)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        V o.id = xs.foldl (fun a w => a ||| V w.id) (V x.id)) := by
  induction xs generalizing x n es with
  | nil => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hx, rfl⟩
  | cons y ys ih =>
    change SemBWP _ _ _ _ _ _ _ _ (orW x y >>= fun u => orAllW u ys) _
    refine (SemBWP.of_semWP (wp_orW hx (hs y List.mem_cons_self))).step ?_
    intro u m _ _ ⟨hn, hu, _, e⟩
    refine (ih hu (fun w hw => Nat.lt_trans (hs w (List.mem_cons_of_mem _ hw)) hn)).weaken ?_
    intro o _ _ _ ⟨hm, ho, h⟩
    exact ⟨Nat.le_trans (Nat.le_of_lt hn) hm, ho, by rw [h, e]; rfl⟩

#assert_std_axioms aluOr_bwp mul64_split mulRegion_of_bwp mul64_region mul64M_bwp

end PanZk.Zkvm.SolanaSquared.Agile

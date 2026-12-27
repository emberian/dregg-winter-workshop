-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletAuthorityBook
import Dsig.Tooth

/-!
# Soundness of the bound three-device wallet port (`WalletAuthorityBook`)

Proves `RegionSatisfiesContract` for region `0` (`entrySrc`) of
`PanZk.Zkvm.WalletAuthorityBook.book` and lifts it via `prove_sembook_sound`
to `walletAuthorityBook_semantics`: any accepted `SemBook` execution of
`WalletAuthorityBook.book` from region `0` with status `0` satisfies `PortStep`,
establishing:

* `terms` binds `[charter, k0, k1, k2, payee, caps, policy]` with pairwise distinct
  device keys `k0 ≠ k1`, `k0 ≠ k2`, `k1 ≠ k2`;
* `pre` binds `[prior, state, times, amounts]` and `now ≥ state.slot`;
* lifetime drawdown conservation (`state.spent + (if limited then n else 0) ≤ policy.drawdown`,
  exact without 64-bit wraparound);
* sliding-window monotonicity (`x0 = 0`, `x1 + x2 + x3 + n ≤ cap`, exact without
  64-bit wraparound) and per-tx cap for Hot/Standard (`kind < 2`);
* freeze preemption (`frozen_until ≤ now`) for Hot, Standard, and Freeze (`kind ∈ {0,1,3}`);
* Cold (`kind = 2`) bypass of freeze, window fullness, per-tx/window caps, and
  drawdown growth, preserving `(times, amounts, spent, frozen_until)`;
* single-leg, single-exit transaction commitment (`paid = n - fee > 0` for paying ops,
  `n = fee = 0` for Freeze/Thaw);
* distinct device Step signature threshold (`1` for Hot/Freeze, `2` for Standard,
  `3` for Cold/Thaw) over `m = chain H [tag, terms, inst, account, pre, post, op, tx]`;
* exact 17-word `StateAbi ⟨4, 17⟩` output layout matching `Closing.boundProg` (lane 18).
-/

namespace PanZk.Zkvm.WalletAuthorityBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 10000

/-! ## Concrete block layout and semantic postcondition -/

/-- Arena digest block `i` at cell `2 * i`. -/
def blk (mem : Heap) (i : Nat) : Dg := recAt mem (BitVec.ofNat 64 (2 * i))

/-- Live outflow contribution of a window slot `(time, value)` at `(now, window)`. -/
def liveAmt (now window time value : Word) : Word :=
  if now.toNat < (time + window).toNat then value else 0#64

/-- Required count of distinct device approvals for an operation kind. -/
def needCount (kind : Word) : Nat :=
  if kind = 0#64 ∨ kind = 3#64 then 1 else if kind = 1#64 then 2 else 3

/-- The single-value-exit digest committed by a paying operation (`owed([Crossing::value(payee, paid)])`). -/
def portDue (H : Comp) (payee : Dg) (paid : Word) : Dg :=
  H payee (H Dg.zero (H ⟨8#64, paid, 0#64, 0#64⟩ Dg.zero))

/-- Transaction digest committed by the port (`tx_of(salt, exits, [account])`). -/
def portTx (H : Comp) (salt payee account : Dg) (kind paid : Word) : Dg :=
  chain H [H salt (if kind.toNat < 3 then portDue H payee paid else Dg.zero), account]

/-- Domain-separated approval message signed by the distinct device keys. -/
def portMsg (H : Comp) (terms inst account pre post op tx : Dg) : Dg :=
  chain H [⟨0x5741504f52543031#64, 0#64, 0#64, 0#64⟩, terms, inst, account, pre, post, op, tx]

/-- What an accepted run of `WalletAuthorityBook.book` establishes about the transition
from `pre` to `post` under `terms`, emitting the 17-word `StateAbi ⟨4, 17⟩` outputs `outs`. -/
structure PortStep (H : Comp) (Q : Asked) (mem : Heap) (terms pre post : Dg) (outs : List Word) : Prop where
  k01 : blk mem 1 ≠ blk mem 2
  k02 : blk mem 1 ≠ blk mem 3
  k12 : blk mem 2 ≠ blk mem 3
  termsEq : terms = chain H [blk mem 0, blk mem 1, blk mem 2, blk mem 3, blk mem 4, blk mem 5, blk mem 6]
  termsIn : ChainIn H Q Dg.zero [blk mem 0, blk mem 1, blk mem 2, blk mem 3, blk mem 4, blk mem 5, blk mem 6]
  preEq : pre = chain H [blk mem 7, blk mem 8, blk mem 9, blk mem 10]
  preIn : ChainIn H Q Dg.zero [blk mem 7, blk mem 8, blk mem 9, blk mem 10]
  feeLe : (blk mem 19).a.toNat ≤ (blk mem 14).d.toNat
  kindLt : (blk mem 14).c.toNat < 5
  slotMono : (blk mem 8).a.toNat ≤ (blk mem 14).b.toNat
  winPos : 0 < (blk mem 5).a.toNat
  freezePos : 0 < (blk mem 6).a.toNat
  nowLt : (blk mem 14).b.toNat < lim
  amtLt : (blk mem 14).d.toNat < lim
  winLt : (blk mem 5).a.toNat < lim
  perTxLt : (blk mem 5).b.toNat < lim
  hotCapLt : (blk mem 5).c.toNat < lim
  stdCapLt : (blk mem 5).d.toNat < lim
  freezeForLt : (blk mem 6).a.toNat < lim
  drawdownLt : (blk mem 6).b.toNat < lim
  spentLt : (blk mem 8).c.toNat < lim
  timesLt : (blk mem 9).a.toNat < lim ∧ (blk mem 9).b.toNat < lim ∧
    (blk mem 9).c.toNat < lim ∧ (blk mem 9).d.toNat < lim
  amountsLt : (blk mem 10).a.toNat < lim ∧ (blk mem 10).b.toNat < lim ∧
    (blk mem 10).c.toNat < lim ∧ (blk mem 10).d.toNat < lim
  timesLe : (blk mem 9).a.toNat ≤ (blk mem 14).b.toNat ∧ (blk mem 9).b.toNat ≤ (blk mem 14).b.toNat ∧
    (blk mem 9).c.toNat ≤ (blk mem 14).b.toNat ∧ (blk mem 9).d.toNat ≤ (blk mem 14).b.toNat
  drawdownLe : (blk mem 8).c.toNat + (if (blk mem 14).c.toNat < 2 then (blk mem 14).d.toNat else 0) ≤
    (blk mem 6).b.toNat
  payingPos : (blk mem 14).c.toNat < 3 → 0 < ((blk mem 14).d - (blk mem 19).a).toNat
  limitedWindow : (blk mem 14).c.toNat < 2 →
    liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).a (blk mem 10).a = 0#64 ∧
    (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).b (blk mem 10).b).toNat +
      (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).c (blk mem 10).c).toNat +
      (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).d (blk mem 10).d).toNat +
      (blk mem 14).d.toNat ≤ (if (blk mem 14).c = 0#64 then (blk mem 5).c else (blk mem 5).d).toNat ∧
    (blk mem 14).d.toNat ≤ (if (blk mem 14).c = 0#64 then (blk mem 5).b else (blk mem 5).d).toNat
  nonPayingZero : ¬ ((blk mem 14).c.toNat < 3) → (blk mem 14).d = 0#64
  unfrozen : ((blk mem 14).c.toNat < 2 ∨ (blk mem 14).c = 3#64) →
    (blk mem 8).b.toNat ≤ (blk mem 14).b.toNat
  postEq : post = chain H [
    blk mem 11,
    ⟨(blk mem 14).b,
     if (blk mem 14).c = 3#64 then (blk mem 14).b + (blk mem 6).a
       else if (blk mem 14).c = 4#64 then 0#64 else (blk mem 8).b,
     (blk mem 8).c + if (blk mem 14).c.toNat < 2 then (blk mem 14).d else 0#64,
     0#64⟩,
    if (blk mem 14).c.toNat < 2 then ⟨(blk mem 9).b, (blk mem 9).c, (blk mem 9).d, (blk mem 14).b⟩
      else blk mem 9,
    if (blk mem 14).c.toNat < 2 then ⟨(blk mem 10).b, (blk mem 10).c, (blk mem 10).d, (blk mem 14).d⟩
      else blk mem 10]
  sigs :
    let op := blk mem 14
    let paid := op.d - (blk mem 19).a
    let tx := portTx H (blk mem 15) (blk mem 4) (blk mem 12) op.c paid
    let m := portMsg H terms (blk mem 13) (blk mem 12) pre post op tx
    ∃ b0 b1 b2 : Bool,
      (b0 = true → op.a.toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (blk mem 1) op.a.toNat m s p) ∧
      (b1 = true → op.a.toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (blk mem 2) op.a.toNat m s p) ∧
      (b2 = true → op.a.toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (blk mem 3) op.a.toNat m s p) ∧
      needCount op.c ≤ b0.toNat + b1.toNat + b2.toNat
  outsEq :
    let op := blk mem 14
    let paid := op.d - (blk mem 19).a
    let tx := portTx H (blk mem 15) (blk mem 4) (blk mem 12) op.c paid
    outs = [0#64, 0#64 - op.d, 0#64] ++ tx.words ++ [op.a, op.b] ++ (blk mem 12).words ++ (blk mem 13).words

/-- Full book contracts replacing region `0`'s trivial `cs.length = 8` contract with `PortStep`. -/
def fullContracts (H : Comp) (Q : Asked) : BookContracts book
  | 0, mem, _, _, cs, ret =>
      cs.length = 8 ∧
      PortStep H Q mem (dgAt cs 4) (dgAt cs 0) (recAt mem (mem ret).1)
        ((List.range 17).map (spineWord mem (mem ret).2))
  | 1, mem, a0, a1, cs, ret => stepContracts H Q 1 mem a0 a1 cs ret
  | 2, mem, a0, a1, cs, ret => stepContracts H Q 2 mem a0 a1 cs ret
  | _ + 3, _, _, _, _, _ => False

/-! ## Fragment WP lemmas -/

section Helpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem spinePtr_succ (heap : Heap) (p : Word) :
    ∀ j, spinePtr heap p (j + 1) = spinePtr heap (heap p).2 j
  | 0 => rfl
  | j + 1 => congrArg (fun q => (heap q).2) (spinePtr_succ heap p j)

private theorem spineWord_succ (heap : Heap) (p : Word) (j : Nat) :
    spineWord heap p (j + 1) = spineWord heap (heap p).2 j := by
  simp only [spineWord, spinePtr_succ]

private theorem map_spineWord_range_succ (heap : Heap) (p : Word) (k : Nat) :
    (List.range (k + 1)).map (spineWord heap p) =
      (heap p).1 :: (List.range k).map (spineWord heap (heap p).2) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg (List.cons (heap p).1) (List.map_congr_left fun j _ => spineWord_succ heap p j)

theorem blockAt_bwp (i : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (blockAt i)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V = blk mem i)) := by
  unfold blockAt
  bstep p hp
  refine (readD_bwp (by wlt)).weaken fun o n' _ _ ⟨_, ho, hr⟩ => ⟨by omega, ho, fun hg => ?_⟩
  rw [hr hg, hp]; rfl

end Helpers

/-- Step a `blockAt` call, unpacking all four wire bounds and its value equation. -/
local macro "bblk" i:term " with " o:ident h:ident : tactic => `(tactic| (
  refine SemBWP.step (blockAt_bwp $i) ?_
  intro $o _ _ _ ⟨_, ⟨_, _, _, _⟩, $h⟩
  replace $h := guard_true $h))

section Helpers2
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem different_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g true n es (different x y)
      (fun _ n' _ => n ≤ n' ∧ x.v V ≠ y.v V) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold different
  bstep ea hea
  bstep eb heb
  bstep lo hlo
  bstep ec hec
  bstep ed hed
  bstep hi hhi
  bstep eq heq
  bstep neq hneq
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).weaken fun _ n' _ _ ⟨_, _, hreq⟩ => ⟨by omega, ?_⟩
  have h1 := hreq rfl
  rw [hneq, BitVec.getLsbD_not, heq, BitVec.getLsbD_and, hlo, BitVec.getLsbD_and,
      hhi, BitVec.getLsbD_and, hea, heb, hec, hed] at h1
  simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, maskOf_getLsbD_zero] at h1
  intro hxy
  have ha : V x.a.id = V y.a.id := congrArg Dg.a hxy
  have hb : V x.b.id = V y.b.id := congrArg Dg.b hxy
  have hc : V x.c.id = V y.c.id := congrArg Dg.c hxy
  have hd : V x.d.id = V y.d.id := congrArg Dg.d hxy
  simp [ha, hb, hc, hd] at h1

private theorem recentM_bwp {now window time value zero : W .u64}
    (hnow : now.id < n) (hwin : window.id < n) (ht : time.id < n) (hv : value.id < n)
    (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (recentM now window time value zero)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        (V time.id).toNat < lim ∧ (V value.id).toNat < lim ∧
        (V time.id).toNat ≤ (V now.id).toNat ∧
        V o.id = liveAmt (V now.id) (V window.id) (V time.id) (V value.id)) := by
  unfold recentM
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, htLt⟩
  have htLt := htLt rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, hvLt⟩
  have hvLt := hvLt rfl
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, htLe⟩
  have htLe := htLe rfl
  bstep endT hend
  bstep live hlive
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken fun o n' _ _ ⟨_, ho, _, hm⟩ => ?_
  refine ⟨by omega, ho, htLt, hvLt, htLe, ?_⟩
  rw [hm, hlive, maskOf_getLsbD_zero, hend, h0]
  simp only [decide_eq_true_eq]
  rfl

private theorem approval_bwp {C : BookContracts book}
    (oneC : C 1 = stepContracts H Q 1) (twoC : C 2 = stepContracts H Q 2)
    (hs : IsComp H Q sponge) (i : Nat) {vk m : DW} {nonce zero one : W .u64}
    (hvk : vk.Lt n) (hm : m.Lt n) (hnonce : nonce.id < n) (hz : zero.id < n) (ho : one.id < n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (approval i vk m nonce zero one)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        (V o.id = 0#64 ∨
          (V o.id = 1#64 ∧ (V nonce.id).toNat % 2 ^ keyDepth < legKeys ∧
            ∃ s path, SigOk H Q (vk.v V) (V nonce.id).toNat (m.v V) s path))) := by
  unfold approval
  bblk i with a ha
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hle⟩
  have hle : (V a.a.id).toNat ≤ 1 := by simpa [h1] using hle rfl
  bstep present hp
  refine bwp_withGuard_bind (by wlt) fun g' _ _ _ _ => ?_
  refine (signedM_bwp (C := C) (most := legKeys) oneC twoC hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)).weaken ?_
  intro _ _ _ _ ⟨_, hsig⟩
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_⟩
  by_cases hzA : V a.a.id = 0#64
  · exact .inl hzA
  · have honeA : V a.a.id = 1#64 := BitVec.eq_of_toNat_eq (by
      have hne : (V a.a.id).toNat ≠ 0 := fun h0' => hzA (BitVec.eq_of_toNat_eq h0')
      change (V a.a.id).toNat = 1
      omega)
    have hgt : (true && (V present.id).getLsbD 0) = true := by
      rw [hp, maskOf_getLsbD_zero]; simp [hzA]
    exact .inr ⟨honeA, hsig hgt⟩

private theorem forIn_amountM_bwp : ∀ (xs : List (W .u64)) {n : Nat} {es : ESt},
    (∀ x ∈ xs, x.id < n) →
    SemBWP mem sponge CallOk V g true n es
      (forIn xs PUnit.unit fun x _ => do amountM x; pure (ForInStep.yield PUnit.unit))
      (fun _ n' _ => n ≤ n' ∧ ∀ x ∈ xs, (V x.id).toNat < lim)
  | [], _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ hx => absurd hx List.not_mem_nil⟩
  | x :: xs, _, _, hxs => by
    simp only [List.forIn_cons, sem_bind_assoc, sem_pure_bind]
    have hx : x.id < _ := hxs x List.mem_cons_self
    refine SemBWP.step (amountM_bwp hx) ?_
    intro _ n₁ es₁ _ ⟨hn₁, hlt⟩
    have hlt := hlt rfl
    refine (forIn_amountM_bwp xs (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) hn₁)).weaken ?_
    intro _ n₂ _ _ ⟨hn₂, hall⟩
    exact ⟨Nat.le_trans hn₁ hn₂, List.forall_mem_cons.2 ⟨hlt, hall⟩⟩

private theorem forIn_consAllocW_bwp : ∀ (xs : List (W .u64)) (acc : List Word) {tail : W .u64} {n : Nat} {es : ESt},
    tail.id < n → (∀ x ∈ xs, x.id < n) →
    (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
    SemBWP mem sponge CallOk V g true n es
      (forIn xs tail fun x r => do let c ← consAllocW x r; pure (ForInStep.yield c.fromConsPtr))
      (fun out n' _ => n ≤ n' ∧ out.id < n' ∧
        (List.range (xs.length + acc.length)).map (spineWord mem (V out.id)) =
          xs.reverse.map (fun w => V w.id) ++ acc)
  | [], acc, tail, _, _, htail, _, hacc =>
      .pure fun _ _ _ => ⟨Nat.le_refl _, htail, by simpa using hacc⟩
  | x :: xs, acc, tail, _, _, htail, hxs, hacc => by
    simp only [List.forIn_cons, sem_bind_assoc, sem_pure_bind]
    have hx : x.id < _ := hxs x List.mem_cons_self
    refine (bwp_consAllocW hx htail).step ?_
    intro c n₁ es₁ _ ⟨hn₁, hc, hmem, _⟩
    have hmem := hmem rfl
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) =
        V x.id :: acc := by
      show (List.range (acc.length + 1)).map (spineWord mem (V c.id)) = V x.id :: acc
      rw [map_spineWord_range_succ, hmem]
      exact congrArg (List.cons (V x.id)) hacc
    refine (forIn_consAllocW_bwp xs (V x.id :: acc) (tail := c.fromConsPtr) hc
      (fun y hy => Nat.lt_trans (hxs y (List.mem_cons_of_mem _ hy)) hn₁) hacc').weaken ?_
    intro out n₂ _ _ ⟨hn₂, hout, hsp⟩
    refine ⟨Nat.le_trans (Nat.le_of_lt hn₁) hn₂, hout, ?_⟩
    have hlen : (x :: xs).length + acc.length = xs.length + (V x.id :: acc).length := by
      simp only [List.length_cons]; omega
    rw [hlen, hsp]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- Stage 3 (lines 132–137): pack `post` root pointer and the 17 `StateAbi ⟨4, 17⟩` output words. -/
private theorem entry_pack_bwp {zero opA opB opD : W .u64} {post tx account inst : DW}
    (h0 : zero.id < n) (ha : opA.id < n) (hb : opB.id < n) (hd : opD.id < n)
    (hp : post.Lt n) (ht : tx.Lt n) (hac : account.Lt n) (hin : inst.Lt n)
    (vz0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es
      (do
        let gain ← zero -w opD
        let root ← allocD post
        let mut tail := zero
        for x in ([zero, gain, zero] ++ tx.wires ++ [opA, opB] ++ account.wires ++ inst.wires).reverse do
          tail := (← consAllocW x tail).fromConsPtr
        return (← consAllocW root.fromHashPtr tail).fromConsPtr)
      (fun ret _ _ =>
        recAt mem (mem (V ret.id)).1 = post.v V ∧
        (List.range 17).map (spineWord mem (mem (V ret.id)).2) =
          [0#64, 0#64 - V opD.id, 0#64] ++ (tx.v V).words ++ [V opA.id, V opB.id] ++
            (account.v V).words ++ (inst.v V).words) := by
  obtain ⟨_, _, _, _⟩ := ht
  obtain ⟨_, _, _, _⟩ := hac
  obtain ⟨_, _, _, _⟩ := hin
  bstep gain hgain
  refine SemBWP.step (allocD_bwp (by dlt)) ?_
  intro root _ _ _ ⟨_, _, hroot⟩
  have hroot := hroot rfl
  refine SemBWP.step (forIn_consAllocW_bwp
    ([zero, gain, zero] ++ tx.wires ++ [opA, opB] ++ account.wires ++ inst.wires).reverse [] (tail := zero)
    (by wlt)
    (by
      intro x hx
      simp only [DW.wires, List.mem_reverse, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt)
    rfl) ?_
  intro tail _ _ _ ⟨_, _, htail⟩
  refine (bwp_consAllocW (by wlt) (by wlt)).step ?_
  intro ret _ _ _ ⟨_, _, hret, _⟩
  have hret := hret rfl
  refine .pure fun _ _ _ => ⟨by dsimp only [W.fromConsPtr, W.fromHashPtr] at hret ⊢; rw [hret]; exact hroot, ?_⟩
  dsimp only [W.fromConsPtr, W.fromHashPtr] at hret ⊢
  rw [hret]
  dsimp only
  have hlen : ([zero, gain, zero] ++ tx.wires ++ [opA, opB] ++ account.wires ++ inst.wires).reverse.length + ([] : List Word).length = 17 := by
    simp [DW.wires]
  rw [← hlen, htail, List.reverse_reverse, List.append_nil]
  simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, vz0, hgain, DW.v, Dg.words]

/-- Stage 2 (lines 119–137): build `post`, `tx`, `m`, verify three distinct Step approvals, and pack outputs. -/
private theorem entry_commit_bwp (hs : IsComp H Q sponge)
    {zero one paid total need : W .u64} {paying limited freeze thaw : W .mask}
    {state policy times amounts next account inst op salt payee terms pre k0 k1 k2 : DW}
    (hz : zero.id < n) (ho : one.id < n) (hpd : paid.id < n) (htot : total.id < n) (hnd : need.id < n)
    (hpay : paying.id < n) (hlim : limited.id < n) (hfrz : freeze.id < n) (hthw : thaw.id < n)
    (hst : state.Lt n) (hpl : policy.Lt n) (htm : times.Lt n) (ham : amounts.Lt n)
    (hnx : next.Lt n) (hac : account.Lt n) (hin : inst.Lt n) (hop : op.Lt n)
    (hsl : salt.Lt n) (hpy : payee.Lt n) (htr : terms.Lt n) (hpr : pre.Lt n)
    (hk0 : k0.Lt n) (hk1 : k1.Lt n) (hk2 : k2.Lt n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk (fullContracts H Q) mem) V g true n es
      (do
        let frozen ← muxW freeze (← op.b +w policy.a) (← muxW thaw zero state.b)
        let times' ← muxD limited ⟨times.b, times.c, times.d, op.b⟩ times
        let amounts' ← muxD limited ⟨amounts.b, amounts.c, amounts.d, op.d⟩ amounts
        let post ← chainM ⟨zero, zero, zero, zero⟩ [next, ⟨op.b, frozen, total, zero⟩, times', amounts']
        let eight ← constW 8#64
        let due ← hashD payee (← hashD ⟨zero, zero, zero, zero⟩ (← hashD ⟨eight, paid, zero, zero⟩ ⟨zero, zero, zero, zero⟩))
        let tx ← chainM ⟨zero, zero, zero, zero⟩ [← hashD salt (← muxD paying due ⟨zero, zero, zero, zero⟩), account]
        let tag ← constW 0x5741504f52543031#64
        let m ← chainM ⟨zero, zero, zero, zero⟩ [⟨tag, zero, zero, zero⟩, terms, inst, account, pre, post, op, tx]
        let a ← approval 16 k0 m op.a zero one
        let b ← approval 17 k1 m op.a zero one
        let c ← approval 18 k2 m op.a zero one
        requireLeW need (← (← a +w b) +w c)
        let gain ← zero -w op.d
        let root ← allocD post
        let mut tail := zero
        for x in ([zero, gain, zero] ++ tx.wires ++ [op.a, op.b] ++ account.wires ++ inst.wires).reverse do
          tail := (← consAllocW x tail).fromConsPtr
        return (← consAllocW root.fromHashPtr tail).fromConsPtr)
      (fun ret _ _ =>
        let frozenV := if (V freeze.id).getLsbD 0 then V op.b.id + V policy.a.id
          else if (V thaw.id).getLsbD 0 then 0#64 else V state.b.id
        let timesV := if (V limited.id).getLsbD 0 then ⟨V times.b.id, V times.c.id, V times.d.id, V op.b.id⟩ else times.v V
        let amountsV := if (V limited.id).getLsbD 0 then ⟨V amounts.b.id, V amounts.c.id, V amounts.d.id, V op.d.id⟩ else amounts.v V
        let postV := chain H [next.v V, ⟨V op.b.id, frozenV, V total.id, 0#64⟩, timesV, amountsV]
        let dueV := portDue H (payee.v V) (V paid.id)
        let txV := chain H [H (salt.v V) (if (V paying.id).getLsbD 0 then dueV else Dg.zero), account.v V]
        let msgV := portMsg H (terms.v V) (inst.v V) (account.v V) (pre.v V) postV (op.v V) txV
        recAt mem (mem (V ret.id)).1 = postV ∧
        (List.range 17).map (spineWord mem (mem (V ret.id)).2) =
          [0#64, 0#64 - V op.d.id, 0#64] ++ txV.words ++ [V op.a.id, V op.b.id] ++
            (account.v V).words ++ (inst.v V).words ∧
        ∃ b0 b1 b2 : Bool,
          (b0 = true → (V op.a.id).toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (k0.v V) (V op.a.id).toNat msgV s p) ∧
          (b1 = true → (V op.a.id).toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (k1.v V) (V op.a.id).toNat msgV s p) ∧
          (b2 = true → (V op.a.id).toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (k2.v V) (V op.a.id).toNat msgV s p) ∧
          (V need.id).toNat ≤ b0.toNat + b1.toNat + b2.toNat) := by
  obtain ⟨_, _, _, _⟩ := hst
  obtain ⟨_, _, _, _⟩ := hpl
  obtain ⟨_, _, _, _⟩ := htm
  obtain ⟨_, _, _, _⟩ := ham
  obtain ⟨_, _, _, _⟩ := hop
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bstep freezeEnd hfreezeEnd
  bstep frozen1 hfrozen1
  bstep frozen hfrozen
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with times' htimes'
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with amounts' hamounts'
  bfrag chainM_bwp hs _ (by dlt) (by dall) with post hpost
  bstep eight h8
  bfrag hashD_bwp hs (by dlt) (by dlt) with due0 hdue0
  bfrag hashD_bwp hs (by dlt) (by dlt) with due1 hdue1
  bfrag hashD_bwp hs (by dlt) (by dlt) with due hdue
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with payDue hpayDue
  bfrag hashD_bwp hs (by dlt) (by dlt) with tx0 htx0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with tx htx
  bstep tag htag
  bfrag chainM_bwp hs _ (by dlt) (by dall) with msg hmsg
  refine SemBWP.step (approval_bwp (C := fullContracts H Q) rfl rfl hs 16 (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro a _ _ _ ⟨_, _, ha⟩
  refine SemBWP.step (approval_bwp (C := fullContracts H Q) rfl rfl hs 17 (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro b _ _ _ ⟨_, _, hb⟩
  refine SemBWP.step (approval_bwp (C := fullContracts H Q) rfl rfl hs 18 (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) h0 h1) ?_
  intro c _ _ _ ⟨_, _, hc⟩
  bstep ab hab
  bstep abc habc
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hneedLe⟩
  have hneedLe := hneedLe rfl
  refine (entry_pack_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) h0).weaken ?_
  intro ret _ _ _ ⟨hretHead, hretOuts⟩
  have hFrozenEq : V frozen.id = if (V freeze.id).getLsbD 0 then V op.b.id + V policy.a.id
      else if (V thaw.id).getLsbD 0 then 0#64 else V state.b.id := by
    rw [hfrozen, hfreezeEnd, hfrozen1, h0]
  have hPostVal : post.v V = chain H [next.v V, ⟨V op.b.id, V frozen.id, V total.id, 0#64⟩, times'.v V, amounts'.v V] := by
    have hp1 := hpost.1
    rw [vz] at hp1
    simpa [List.map_cons, List.map_nil, DW.v, h0, chain] using hp1
  have hDueVal : due.v V = portDue H (payee.v V) (V paid.id) := by
    rw [hdue.1, hdue1.1, hdue0.1, vz]; simp only [DW.v, h8, h0, portDue]
  have hTxVal : tx.v V = chain H [H (salt.v V) (if (V paying.id).getLsbD 0 then portDue H (payee.v V) (V paid.id) else Dg.zero), account.v V] := by
    have ht1 := htx.1
    rw [vz] at ht1
    simpa [List.map_cons, List.map_nil, htx0.1, hpayDue, hDueVal, vz, chain] using ht1
  have hMsgVal : msg.v V = portMsg H (terms.v V) (inst.v V) (account.v V) (pre.v V) (post.v V) (op.v V) (tx.v V) := by
    have hm1 := hmsg.1
    rw [vz] at hm1
    simpa [List.map_cons, List.map_nil, DW.v, htag, h0, portMsg, chain] using hm1
  have hPostEq' : post.v V = chain H [next.v V,
      ⟨V op.b.id, if (V freeze.id).getLsbD 0 then V op.b.id + V policy.a.id else if (V thaw.id).getLsbD 0 then 0#64 else V state.b.id, V total.id, 0#64⟩,
      if (V limited.id).getLsbD 0 then ⟨V times.b.id, V times.c.id, V times.d.id, V op.b.id⟩ else times.v V,
      if (V limited.id).getLsbD 0 then ⟨V amounts.b.id, V amounts.c.id, V amounts.d.id, V op.d.id⟩ else amounts.v V] := by
    rw [hPostVal, hFrozenEq, htimes', hamounts']; rfl
  refine ⟨hretHead.trans hPostEq', by rw [hretOuts, hTxVal], decide (V a.id = 1#64), decide (V b.id = 1#64), decide (V c.id = 1#64), ?_, ?_, ?_, ?_⟩
  · intro hba
    have ha1 : V a.id = 1#64 := of_decide_eq_true hba
    rcases ha with ha0 | ⟨_, hmod, hsig⟩
    · exact absurd (ha0.symm.trans ha1) (by decide)
    · rw [hMsgVal, hPostEq', hTxVal] at hsig; exact ⟨hmod, hsig⟩
  · intro hbb
    have hb1 : V b.id = 1#64 := of_decide_eq_true hbb
    rcases hb with hb0 | ⟨_, hmod, hsig⟩
    · exact absurd (hb0.symm.trans hb1) (by decide)
    · rw [hMsgVal, hPostEq', hTxVal] at hsig; exact ⟨hmod, hsig⟩
  · intro hbc
    have hc1 : V c.id = 1#64 := of_decide_eq_true hbc
    rcases hc with hc0 | ⟨_, hmod, hsig⟩
    · exact absurd (hc0.symm.trans hc1) (by decide)
    · rw [hMsgVal, hPostEq', hTxVal] at hsig; exact ⟨hmod, hsig⟩
  · have hSumNat : (V abc.id).toNat =
        (decide (V a.id = 1#64)).toNat + (decide (V b.id = 1#64)).toNat + (decide (V c.id = 1#64)).toNat := by
      rw [habc, hab]
      rcases ha with ha0 | ⟨ha1, _⟩ <;> rcases hb with hb0 | ⟨hb1, _⟩ <;> rcases hc with hc0 | ⟨hc1, _⟩ <;>
        (simp only [*]; decide)
    rw [← hSumNat]; exact hneedLe

/-- Stage 1 (lines 108–137): drawdown, guarded payment/window/freeze checks, then Stage 2. -/
private theorem entry_tail_bwp (hs : IsComp H Q sponge)
    {zero one paid need x0 x1 x2 x3 : W .u64} {paying limited hot freeze thaw : W .mask}
    {caps state policy times amounts next account inst op salt payee terms pre k0 k1 k2 : DW}
    (hz : zero.id < n) (ho : one.id < n) (hpd : paid.id < n) (hnd : need.id < n)
    (hx0 : x0.id < n) (hx1 : x1.id < n) (hx2 : x2.id < n) (hx3 : x3.id < n)
    (hpay : paying.id < n) (hlim : limited.id < n) (hhot : hot.id < n) (hfrz : freeze.id < n) (hthw : thaw.id < n)
    (hcp : caps.Lt n) (hst : state.Lt n) (hpl : policy.Lt n) (htm : times.Lt n) (ham : amounts.Lt n)
    (hnx : next.Lt n) (hac : account.Lt n) (hin : inst.Lt n) (hop : op.Lt n)
    (hsl : salt.Lt n) (hpy : payee.Lt n) (htr : terms.Lt n) (hpr : pre.Lt n)
    (hk0 : k0.Lt n) (hk1 : k1.Lt n) (hk2 : k2.Lt n)
    (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk (fullContracts H Q) mem) V g true n es
      (do
        let total ← state.c +w (← muxW limited op.d zero)
        requireLeW total policy.b
        let _ ← withGuard paying (requireLtW zero paid)
        let _ ← withGuard limited (do
          requireEqW x0 zero
          let spent ← (← x1 +w x2) +w (← x3 +w op.d)
          let cap ← muxW hot caps.c caps.d
          requireLeW spent cap
          requireLeW op.d (← muxW hot caps.b caps.d))
        let _ ← withGuard (← ~w paying) (requireEqW op.d zero)
        let _ ← withGuard (← limited ||w freeze) (requireLeW state.b op.b)
        let frozen ← muxW freeze (← op.b +w policy.a) (← muxW thaw zero state.b)
        let times' ← muxD limited ⟨times.b, times.c, times.d, op.b⟩ times
        let amounts' ← muxD limited ⟨amounts.b, amounts.c, amounts.d, op.d⟩ amounts
        let post ← chainM ⟨zero, zero, zero, zero⟩ [next, ⟨op.b, frozen, total, zero⟩, times', amounts']
        let eight ← constW 8#64
        let due ← hashD payee (← hashD ⟨zero, zero, zero, zero⟩ (← hashD ⟨eight, paid, zero, zero⟩ ⟨zero, zero, zero, zero⟩))
        let tx ← chainM ⟨zero, zero, zero, zero⟩ [← hashD salt (← muxD paying due ⟨zero, zero, zero, zero⟩), account]
        let tag ← constW 0x5741504f52543031#64
        let m ← chainM ⟨zero, zero, zero, zero⟩ [⟨tag, zero, zero, zero⟩, terms, inst, account, pre, post, op, tx]
        let a ← approval 16 k0 m op.a zero one
        let b ← approval 17 k1 m op.a zero one
        let c ← approval 18 k2 m op.a zero one
        requireLeW need (← (← a +w b) +w c)
        let gain ← zero -w op.d
        let root ← allocD post
        let mut tail := zero
        for x in ([zero, gain, zero] ++ tx.wires ++ [op.a, op.b] ++ account.wires ++ inst.wires).reverse do
          tail := (← consAllocW x tail).fromConsPtr
        return (← consAllocW root.fromHashPtr tail).fromConsPtr)
      (fun ret _ _ =>
        let totalV := V state.c.id + if (V limited.id).getLsbD 0 then V op.d.id else 0#64
        let frozenV := if (V freeze.id).getLsbD 0 then V op.b.id + V policy.a.id
          else if (V thaw.id).getLsbD 0 then 0#64 else V state.b.id
        let timesV := if (V limited.id).getLsbD 0 then ⟨V times.b.id, V times.c.id, V times.d.id, V op.b.id⟩ else times.v V
        let amountsV := if (V limited.id).getLsbD 0 then ⟨V amounts.b.id, V amounts.c.id, V amounts.d.id, V op.d.id⟩ else amounts.v V
        let postV := chain H [next.v V, ⟨V op.b.id, frozenV, totalV, 0#64⟩, timesV, amountsV]
        let dueV := portDue H (payee.v V) (V paid.id)
        let txV := chain H [H (salt.v V) (if (V paying.id).getLsbD 0 then dueV else Dg.zero), account.v V]
        let msgV := portMsg H (terms.v V) (inst.v V) (account.v V) (pre.v V) postV (op.v V) txV
        totalV.toNat ≤ (V policy.b.id).toNat ∧
        ((V paying.id).getLsbD 0 = true → 0 < (V paid.id).toNat) ∧
        ((V limited.id).getLsbD 0 = true →
          V x0.id = 0#64 ∧
          ((V x1.id + V x2.id) + (V x3.id + V op.d.id)).toNat ≤ (if (V hot.id).getLsbD 0 then V caps.c.id else V caps.d.id).toNat ∧
          (V op.d.id).toNat ≤ (if (V hot.id).getLsbD 0 then V caps.b.id else V caps.d.id).toNat) ∧
        ((V paying.id).getLsbD 0 = false → V op.d.id = 0#64) ∧
        (((V limited.id).getLsbD 0 = true ∨ (V freeze.id).getLsbD 0 = true) → (V state.b.id).toNat ≤ (V op.b.id).toNat) ∧
        recAt mem (mem (V ret.id)).1 = postV ∧
        (List.range 17).map (spineWord mem (mem (V ret.id)).2) =
          [0#64, 0#64 - V op.d.id, 0#64] ++ txV.words ++ [V op.a.id, V op.b.id] ++
            (account.v V).words ++ (inst.v V).words ∧
        ∃ b0 b1 b2 : Bool,
          (b0 = true → (V op.a.id).toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (k0.v V) (V op.a.id).toNat msgV s p) ∧
          (b1 = true → (V op.a.id).toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (k1.v V) (V op.a.id).toNat msgV s p) ∧
          (b2 = true → (V op.a.id).toNat % 2 ^ keyDepth < legKeys ∧ ∃ s p, SigOk H Q (k2.v V) (V op.a.id).toNat msgV s p) ∧
          (V need.id).toNat ≤ b0.toNat + b1.toNat + b2.toNat) := by
  obtain ⟨_, _, _, _⟩ := hcp
  obtain ⟨_, _, _, _⟩ := hst
  obtain ⟨_, _, _, _⟩ := hpl
  obtain ⟨_, _, _, _⟩ := hop
  bstep inc hinc
  bstep total htotal
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_; intro _ _ _ _ ⟨_, _, hdrawLe⟩
  have hdrawLe := hdrawLe rfl
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_; intro _ _ _ _ ⟨_, _, hpayPos⟩
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_; intro _ _ _ _ ⟨_, _, hx0Eq⟩
  bstep s12 hs12
  bstep s3n hs3n
  bstep spent hspent
  bstep cap hcap
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_; intro _ _ _ _ ⟨_, _, hspentLe⟩
  bstep perCap hperCap
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).weaken ?_; intro _ _ _ _ ⟨_, _, hnLePer⟩
  bstep notPaying hnotPaying
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_; intro _ _ _ _ ⟨_, _, hnonPay0⟩
  bstep blkFreeze hblkFreeze
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).weaken ?_; intro _ _ _ _ ⟨_, _, hunfrozen⟩
  refine (entry_commit_bwp hs (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) h0 h1).weaken ?_
  intro ret _ _ _ ⟨hpostRet, houtsRet, hsigs⟩
  have hTotEq : V total.id = V state.c.id + if (V limited.id).getLsbD 0 then V op.d.id else 0#64 := by
    rw [htotal, hinc, h0]
  rw [hTotEq] at hdrawLe hpostRet hsigs
  refine ⟨hdrawLe, fun hp => ?_, fun hl => ?_, fun hnp => ?_, fun huf => ?_, hpostRet, houtsRet, hsigs⟩
  · simpa [h0] using hpayPos (by simp [hp])
  · have hg : (true && (V limited.id).getLsbD 0) = true := by simp [hl]
    refine ⟨by simpa [h0] using hx0Eq hg, ?_, ?_⟩
    · have h := hspentLe hg; rwa [hspent, hs12, hs3n, hcap] at h
    · have h := hnLePer hg; rwa [hperCap] at h
  · have hg : (true && (V notPaying.id).getLsbD 0) = true := by
      rw [hnotPaying, BitVec.getLsbD_not, hnp]; decide
    simpa [h0] using hnonPay0 hg
  · have hg : (true && (V blkFreeze.id).getLsbD 0) = true := by
      rw [hblkFreeze, BitVec.getLsbD_or]; rcases huf with h | h <;> simp [h]
    exact hunfrozen hg

end Helpers2

/-! ## Book region proofs and end-to-end semantics -/

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

private theorem device_regions_full (hs : IsComp H Q sponge) (src : SemSrc) (member : src ∈ [climbSrc, sigSrc]) :
    RegionSatisfiesContract book sponge (fullContracts H Q) src := by
  have original : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) src := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact climb_region hs
    · exact sig_region hs
  have calls : src.ops.all (callsOf (· == 9)) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  intro mem a0 a1 fuel cs rs hcs st log
  have key := original mem a0 a1 fuel cs rs hcs st fun qr m => ⟨(log qr m).1, fun c e ok => by
    have nine := evalSrc_calls src calls a0 a1 fuel cs rs qr m c e
    have nine : c.carry.length = 9 := by simpa using nine
    have h := (log qr m).2 c e ok
    generalize c.region.toNat = k at h ⊢
    match k, h with
    | 0, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 1, h => exact h
    | 2, h => exact h
    | _ + 3, h => exact False.elim h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact key

set_option maxHeartbeats 4000000 in
/-- **Region `0` (`entrySrc`) satisfies `PortStep`.** -/
theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (fullContracts H Q) entrySrc := by
  unfold entrySrc
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hPreC : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hTermsC : DW.v V (dwAt 6) = dgAt cs 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge (ContractCallOk (fullContracts H Q) mem) V _ true _ es₁ entry
    (fun r _ _ => cs.length = 8 ∧
      PortStep H Q mem (dgAt cs 4) (dgAt cs 0) (recAt mem (mem (V r.id)).1)
        ((List.range 17).map (spineWord mem (mem (V r.id)).2)))
  rw [← hPreC, ← hTermsC]
  unfold entry
  dsimp only
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep three h3
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  -- Policy blocks `0..6` and `terms` pin
  bblk 0 with charter hch
  bblk 1 with k0 hk0
  bblk 2 with k1 hk1
  bblk 3 with k2 hk2
  refine SemBWP.step (different_bwp (by dlt) (by dlt)) ?_; intro _ _ _ _ ⟨_, hk01⟩
  refine SemBWP.step (different_bwp (by dlt) (by dlt)) ?_; intro _ _ _ _ ⟨_, hk02⟩
  refine SemBWP.step (different_bwp (by dlt) (by dlt)) ?_; intro _ _ _ _ ⟨_, hk12⟩
  bblk 4 with payee hpayee
  bblk 5 with caps hcaps
  bblk 6 with policy hpolicy
  bfrag chainM_bwp hs _ (by dlt) (by dall) with terms hterms
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_; intro _ _ _ _ ⟨_, htermsSame⟩
  have htermsSame := htermsSame rfl
  -- Pre-state blocks `7..10` and `pre` pin
  bblk 7 with prior hprior
  bblk 8 with state hstate
  bblk 9 with times htimes
  bblk 10 with amounts hamounts
  bfrag chainM_bwp hs _ (by dlt) (by dall) with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_; intro _ _ _ _ ⟨_, hpreSame⟩
  have hpreSame := hpreSame rfl
  -- Next state, account, instance, op, salt, fee
  bblk 11 with next hnext
  bblk 12 with account haccount
  bblk 13 with inst hinst
  bblk 14 with op hop
  bblk 15 with salt hsalt
  bblk 19 with feeBlk hfeeBlk
  -- Fee, paid, kind, operation masks, required signature count
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_; intro _ _ _ _ ⟨_, _, hfeeLe⟩
  have hfeeLe := hfeeLe rfl
  bstep paid hpaid
  bstep five h5
  bstep uKind hkindLt
  bstep paying hpaying
  bstep limited hlimited
  bstep hot hhot
  bstep std hstd
  bstep freeze hfreeze
  bstep four h4
  bstep thaw hthaw
  bstep hf hhf
  bstep need2 hneed2
  bstep need hneed
  -- Slot monotonicity & positive parameters
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_; intro _ _ _ _ ⟨_, _, hslotMono⟩
  have hslotMono := hslotMono rfl
  bstep uWin hwinPos
  bstep uFrz hfreezePos
  -- Range checks (`< 2^62`) on 9 quantities
  refine SemBWP.step (forIn_amountM_bwp [op.b, op.d, caps.a, caps.b, caps.c, caps.d, policy.a, policy.b, state.c]
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt)) ?_
  intro _ _ _ _ ⟨_, hAmts⟩
  -- Recent sliding-window entries
  refine SemBWP.step (recentM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro x0 _ _ _ ⟨_, _, ht0Lt, ha0Lt, ht0Le, hx0⟩
  refine SemBWP.step (recentM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro x1 _ _ _ ⟨_, _, ht1Lt, ha1Lt, ht1Le, hx1⟩
  refine SemBWP.step (recentM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro x2 _ _ _ ⟨_, _, ht2Lt, ha2Lt, ht2Le, hx2⟩
  refine SemBWP.step (recentM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro x3 _ _ _ ⟨_, _, ht3Lt, ha3Lt, ht3Le, hx3⟩
  -- Finish via modular tail (`entry_tail_bwp`)
  refine (entry_tail_bwp hs
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) h0 h1).weaken ?_
  intro ret _ _ _ ⟨hdrawLe, hpayPos, hlimWin, hnonPay0, hunfrozen, hpostRet, houtsRet, hsigs⟩
  refine ⟨hcs, ?_⟩
  -- Project wire equations onto `blk mem i`
  have hB : ∀ (d : DW) (i : Nat), d.v V = blk mem i →
      V d.a.id = (blk mem i).a ∧ V d.b.id = (blk mem i).b ∧
      V d.c.id = (blk mem i).c ∧ V d.d.id = (blk mem i).d := fun d i h =>
    ⟨congrArg Dg.a h, congrArg Dg.b h, congrArg Dg.c h, congrArg Dg.d h⟩
  obtain ⟨hstA', hstB', hstC', _⟩ := hB state 8 hstate
  obtain ⟨hcpA', hcpB', hcpC', hcpD'⟩ := hB caps 5 hcaps
  obtain ⟨hplA', hplB', _, _⟩ := hB policy 6 hpolicy
  obtain ⟨htmA', htmB', htmC', htmD'⟩ := hB times 9 htimes
  obtain ⟨hamA', hamB', hamC', hamD'⟩ := hB amounts 10 hamounts
  obtain ⟨hopA', hopB', hopC', hopD'⟩ := hB op 14 hop
  obtain ⟨hfeA', _, _, _⟩ := hB feeBlk 19 hfeeBlk
  have hNowLt : (blk mem 14).b.toNat < lim := hopB' ▸ hAmts op.b (by simp)
  have hAmtLt : (blk mem 14).d.toNat < lim := hopD' ▸ hAmts op.d (by simp)
  have hWinLt : (blk mem 5).a.toNat < lim := hcpA' ▸ hAmts caps.a (by simp)
  have hPerTxLt : (blk mem 5).b.toNat < lim := hcpB' ▸ hAmts caps.b (by simp)
  have hHotCapLt : (blk mem 5).c.toNat < lim := hcpC' ▸ hAmts caps.c (by simp)
  have hStdCapLt : (blk mem 5).d.toNat < lim := hcpD' ▸ hAmts caps.d (by simp)
  have hFreezeForLt : (blk mem 6).a.toNat < lim := hplA' ▸ hAmts policy.a (by simp)
  have hDrawdownLt : (blk mem 6).b.toNat < lim := hplB' ▸ hAmts policy.b (by simp)
  have hSpentLt : (blk mem 8).c.toNat < lim := hstC' ▸ hAmts state.c (by simp)
  have hpBit : (V paying.id).getLsbD 0 = decide ((blk mem 14).c.toNat < 3) := by
    rw [hpaying, maskOf_getLsbD_zero, hopC', h3]; rfl
  have hlBit : (V limited.id).getLsbD 0 = decide ((blk mem 14).c.toNat < 2) := by
    rw [hlimited, maskOf_getLsbD_zero, hopC', h2]; rfl
  have hHotBit : (V hot.id).getLsbD 0 = decide ((blk mem 14).c = 0#64) := by
    rw [hhot, maskOf_getLsbD_zero, hopC', h0]
  have hStdBit : (V std.id).getLsbD 0 = decide ((blk mem 14).c = 1#64) := by
    rw [hstd, maskOf_getLsbD_zero, hopC', h1]
  have hFrzBit : (V freeze.id).getLsbD 0 = decide ((blk mem 14).c = 3#64) := by
    rw [hfreeze, maskOf_getLsbD_zero, hopC', h3]
  have hThwBit : (V thaw.id).getLsbD 0 = decide ((blk mem 14).c = 4#64) := by
    rw [hthaw, maskOf_getLsbD_zero, hopC', h4]
  have hPaidEq : V paid.id = (blk mem 14).d - (blk mem 19).a := by rw [hpaid, hopD', hfeA']
  have hNeedNat : (V need.id).toNat = needCount (blk mem 14).c := by
    rw [hneed, hhf, BitVec.getLsbD_or, hHotBit, hFrzBit, hneed2, hStdBit, h1, h2, h3]
    unfold needCount
    by_cases h0' : (blk mem 14).c = 0#64 <;> by_cases h3' : (blk mem 14).c = 3#64 <;>
      by_cases h1' : (blk mem 14).c = 1#64 <;> simp [h0', h3', h1']
  have hTotalNat : (V state.c.id + if (V limited.id).getLsbD 0 = true then V op.d.id else 0#64).toNat =
      (blk mem 8).c.toNat + (if (blk mem 14).c.toNat < 2 then (blk mem 14).d.toNat else 0) := by
    rw [hstC', hlBit, hopD']
    by_cases h : (blk mem 14).c.toNat < 2
    · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by unfold lim at hSpentLt hAmtLt; omega)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero]
  have hPostSimp :
      chain H [next.v V,
        ⟨V op.b.id,
         if (V freeze.id).getLsbD 0 = true then V op.b.id + V policy.a.id
           else if (V thaw.id).getLsbD 0 = true then 0#64 else V state.b.id,
         V state.c.id + if (V limited.id).getLsbD 0 = true then V op.d.id else 0#64, 0#64⟩,
        if (V limited.id).getLsbD 0 = true then ⟨V times.b.id, V times.c.id, V times.d.id, V op.b.id⟩ else times.v V,
        if (V limited.id).getLsbD 0 = true then ⟨V amounts.b.id, V amounts.c.id, V amounts.d.id, V op.d.id⟩ else amounts.v V] =
      chain H [blk mem 11,
        ⟨(blk mem 14).b,
         if (blk mem 14).c = 3#64 then (blk mem 14).b + (blk mem 6).a
           else if (blk mem 14).c = 4#64 then 0#64 else (blk mem 8).b,
         (blk mem 8).c + if (blk mem 14).c.toNat < 2 then (blk mem 14).d else 0#64, 0#64⟩,
        if (blk mem 14).c.toNat < 2 then ⟨(blk mem 9).b, (blk mem 9).c, (blk mem 9).d, (blk mem 14).b⟩ else blk mem 9,
        if (blk mem 14).c.toNat < 2 then ⟨(blk mem 10).b, (blk mem 10).c, (blk mem 10).d, (blk mem 14).d⟩ else blk mem 10] := by
    rw [hnext, hopB', hFrzBit, hplA', hThwBit, hstB', hstC', hlBit, hopD', htmB', htmC', htmD', htimes, hamB', hamC', hamD', hamounts]
    simp only [decide_eq_true_eq]
  have hTxSimp :
      chain H [H (salt.v V) (if (V paying.id).getLsbD 0 = true then portDue H (payee.v V) (V paid.id) else Dg.zero), account.v V] =
      portTx H (blk mem 15) (blk mem 4) (blk mem 12) (blk mem 14).c ((blk mem 14).d - (blk mem 19).a) := by
    rw [hsalt, hpBit, hpayee, hPaidEq, haccount]
    simp only [decide_eq_true_eq, portTx]
  refine {
    k01 := by rwa [hk0, hk1] at hk01
    k02 := by rwa [hk0, hk2] at hk02
    k12 := by rwa [hk1, hk2] at hk12
    termsEq := by
      rw [← htermsSame]
      simpa [List.map_cons, List.map_nil, vz, hch, hk0, hk1, hk2, hpayee, hcaps, hpolicy, chain] using hterms.1
    termsIn := by simpa [List.map_cons, List.map_nil, vz, hch, hk0, hk1, hk2, hpayee, hcaps, hpolicy] using hterms.2
    preEq := by
      rw [← hpreSame]
      simpa [List.map_cons, List.map_nil, vz, hprior, hstate, htimes, hamounts, chain] using hpre.1
    preIn := by simpa [List.map_cons, List.map_nil, vz, hprior, hstate, htimes, hamounts] using hpre.2
    feeLe := by rwa [hfeA', hopD'] at hfeeLe
    kindLt := by simpa [hopC', h5] using hkindLt
    slotMono := by rwa [hstA', hopB'] at hslotMono
    winPos := by simpa [h0, hcpA'] using hwinPos
    freezePos := by simpa [h0, hplA'] using hfreezePos
    nowLt := hNowLt
    amtLt := hAmtLt
    winLt := hWinLt
    perTxLt := hPerTxLt
    hotCapLt := hHotCapLt
    stdCapLt := hStdCapLt
    freezeForLt := hFreezeForLt
    drawdownLt := hDrawdownLt
    spentLt := hSpentLt
    timesLt := ⟨htmA' ▸ ht0Lt, htmB' ▸ ht1Lt, htmC' ▸ ht2Lt, htmD' ▸ ht3Lt⟩
    amountsLt := ⟨hamA' ▸ ha0Lt, hamB' ▸ ha1Lt, hamC' ▸ ha2Lt, hamD' ▸ ha3Lt⟩
    timesLe := ⟨htmA' ▸ hopB' ▸ ht0Le, htmB' ▸ hopB' ▸ ht1Le, htmC' ▸ hopB' ▸ ht2Le, htmD' ▸ hopB' ▸ ht3Le⟩
    drawdownLe := by rw [← hTotalNat]; rwa [hplB'] at hdrawLe
    payingPos := fun hp => by
      have h := hpayPos (by simp [hpBit, hp])
      rwa [hPaidEq] at h
    limitedWindow := fun hl => by
      obtain ⟨hx00, hsp, hper⟩ := hlimWin (by simp [hlBit, hl])
      have hLiveLt : ∀ (t v : Word), v.toNat < lim → (liveAmt (blk mem 14).b (blk mem 5).a t v).toNat < lim := by
        intro t v hv; unfold liveAmt; split
        · exact hv
        · unfold lim; decide
      have hL1 := hLiveLt (blk mem 9).b (blk mem 10).b (hamB' ▸ ha1Lt)
      have hL2 := hLiveLt (blk mem 9).c (blk mem 10).c (hamC' ▸ ha2Lt)
      have hL3 := hLiveLt (blk mem 9).d (blk mem 10).d (hamD' ▸ ha3Lt)
      refine ⟨by rwa [hx0, hopB', hcpA', htmA', hamA'] at hx00, ?_, ?_⟩
      · rw [hx1, hx2, hx3, hopB', hcpA', htmB', htmC', htmD', hamB', hamC', hamD', hopD', hHotBit, hcpC', hcpD'] at hsp
        simp only [decide_eq_true_eq, BitVec.toNat_add] at hsp
        have h12 : ((liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).b (blk mem 10).b).toNat +
            (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).c (blk mem 10).c).toNat) % 2 ^ 64 =
            (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).b (blk mem 10).b).toNat +
            (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).c (blk mem 10).c).toNat :=
          Nat.mod_eq_of_lt (by unfold lim at hL1 hL2; omega)
        have h3n : ((liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).d (blk mem 10).d).toNat +
            (blk mem 14).d.toNat) % 2 ^ 64 =
            (liveAmt (blk mem 14).b (blk mem 5).a (blk mem 9).d (blk mem 10).d).toNat +
            (blk mem 14).d.toNat :=
          Nat.mod_eq_of_lt (by unfold lim at hL3 hAmtLt; omega)
        rw [h12, h3n, Nat.mod_eq_of_lt (by unfold lim at hL1 hL2 hL3 hAmtLt; omega)] at hsp
        omega
      · rw [hopD', hHotBit, hcpB', hcpD'] at hper
        simpa only [decide_eq_true_eq] using hper
    nonPayingZero := fun hnp => by
      have h := hnonPay0 (by rw [hpBit]; simp [hnp])
      rwa [hopD'] at h
    unfrozen := fun huf => by
      have h : (V state.b.id).toNat ≤ (V op.b.id).toNat := by
        rcases huf with h | h
        · exact hunfrozen (.inl (by simp [hlBit, h]))
        · exact hunfrozen (.inr (by simp [hFrzBit, h]))
      rwa [hstB', hopB'] at h
    postEq := hpostRet.trans hPostSimp
    sigs := by
      obtain ⟨b0, b1, b2, hs0, hs1, hs2, hnd⟩ := hsigs
      refine ⟨b0, b1, b2, ?_, ?_, ?_, ?_⟩
      · intro h; have := hs0 h; rwa [hk0, hopA', htermsSame, hinst, hTxSimp, haccount, hpreSame, hop, ← hpostRet] at this
      · intro h; have := hs1 h; rwa [hk1, hopA', htermsSame, hinst, hTxSimp, haccount, hpreSame, hop, ← hpostRet] at this
      · intro h; have := hs2 h; rwa [hk2, hopA', htermsSame, hinst, hTxSimp, haccount, hpreSame, hop, ← hpostRet] at this
      · rwa [hNeedNat] at hnd
    outsEq := by
      rw [houtsRet, hopD', hTxSimp, hopA', hopB', haccount, hinst]
  }

theorem book_anchors_ok : checkBookAnchors book 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem book_regions (hs : IsComp H Q sponge) :
    ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge (fullContracts H Q) src := by
  intro src m
  have hsrcs : book.srcs = [entrySrc, climbSrc, sigSrc] := rfl
  rw [hsrcs] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact entry_region hs
  · exact device_regions_full hs climbSrc (by simp)
  · exact device_regions_full hs sigSrc (by simp)

/-- **Whole-book soundness of the bound three-device wallet port.**
Every accepted run of `WalletAuthorityBook.book` from region `0` with status `0`
satisfies `PortStep` on its carried `(terms, pre)`, returned `post`, and 17 `StateAbi ⟨4, 17⟩` outputs. -/
theorem walletAuthorityBook_semantics (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem book mem sponge rec) (hEntry : rec.region = 0#64) (ok : rec.status = 0#64) :
    PortStep H Q mem (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1)
      ((List.range 17).map (spineWord mem (mem rec.ret).2)) :=
  (prove_sembook_sound book 0 book_anchors_ok sponge (fullContracts H Q) (book_regions hs)
    mem rec sem hEntry ok).2

/-! ## Security corollaries and negative refusal teeth -/

/-- Cold (`kind = 2`) and Thaw (`kind = 4`) require all three distinct device keys to sign. -/
theorem PortStep.cold_or_thaw_needs_all_three {mem : Heap} {terms pre post : Dg} {outs : List Word}
    (ps : PortStep H Q mem terms pre post outs)
    (hkind : (blk mem 14).c = 2#64 ∨ (blk mem 14).c = 4#64) :
    let op := blk mem 14
    let paid := op.d - (blk mem 19).a
    let tx := portTx H (blk mem 15) (blk mem 4) (blk mem 12) op.c paid
    let m := portMsg H terms (blk mem 13) (blk mem 12) pre post op tx
    op.a.toNat % 2 ^ keyDepth < legKeys ∧
    (∃ s p, SigOk H Q (blk mem 1) op.a.toNat m s p) ∧
    (∃ s p, SigOk H Q (blk mem 2) op.a.toNat m s p) ∧
    (∃ s p, SigOk H Q (blk mem 3) op.a.toNat m s p) := by
  obtain ⟨b0, b1, b2, h0, h1, h2, hneed⟩ := ps.sigs
  have hn3 : needCount (blk mem 14).c = 3 := by
    unfold needCount; rcases hkind with h | h <;> simp [h]
  rw [hn3] at hneed
  have hb0 : b0 = true := by cases b0 <;> cases b1 <;> cases b2 <;> simp at hneed ⊢
  have hb1 : b1 = true := by cases b0 <;> cases b1 <;> cases b2 <;> simp at hneed ⊢
  have hb2 : b2 = true := by cases b0 <;> cases b1 <;> cases b2 <;> simp at hneed ⊢
  obtain ⟨hm, s0⟩ := h0 hb0
  obtain ⟨_, s1⟩ := h1 hb1
  obtain ⟨_, s2⟩ := h2 hb2
  exact ⟨hm, s0, s1, s2⟩

/-- Paying operations (`Hot`, `Standard`, `Cold`) split `n = paid + fee` with `paid > 0` without wraparound. -/
theorem PortStep.paying_splits_fee {mem : Heap} {terms pre post : Dg} {outs : List Word}
    (ps : PortStep H Q mem terms pre post outs) (hpay : (blk mem 14).c.toNat < 3) :
    ((blk mem 14).d - (blk mem 19).a).toNat + (blk mem 19).a.toNat = (blk mem 14).d.toNat ∧
    0 < ((blk mem 14).d - (blk mem 19).a).toNat := by
  have hle := ps.feeLe
  have hpos := ps.payingPos hpay
  refine ⟨?_, hpos⟩
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hle)]
  omega

/-- Freeze (`kind = 3`) and Thaw (`kind = 4`) move zero lamports and zero fee. -/
theorem PortStep.freeze_thaw_zero_move {mem : Heap} {terms pre post : Dg} {outs : List Word}
    (ps : PortStep H Q mem terms pre post outs)
    (hft : (blk mem 14).c = 3#64 ∨ (blk mem 14).c = 4#64) :
    (blk mem 14).d = 0#64 ∧ (blk mem 19).a = 0#64 := by
  have hnp : ¬ ((blk mem 14).c.toNat < 3) := by rcases hft with h | h <;> simp [h]
  have hd0 := ps.nonPayingZero hnp
  have hf0 : (blk mem 19).a = 0#64 := by
    have hle := ps.feeLe
    rw [hd0] at hle
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hle ⊢; omega)
  exact ⟨hd0, hf0⟩

/-- Cold (`kind = 2`) leaves the hot/standard sliding window, lifetime drawdown counter, and freeze slot untouched. -/
theorem PortStep.cold_preserves_limits_state {mem : Heap} {terms pre post : Dg} {outs : List Word}
    (ps : PortStep H Q mem terms pre post outs) (hcold : (blk mem 14).c = 2#64) :
    post = chain H [blk mem 11, ⟨(blk mem 14).b, (blk mem 8).b, (blk mem 8).c, 0#64⟩, blk mem 9, blk mem 10] := by
  have h := ps.postEq
  simp [hcold] at h
  exact h

#tooth tooth_duplicate_device_key_refused :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {terms pre post : Dg} {outs : List Word},
      blk mem 1 = blk mem 2 → ¬ PortStep H Q mem terms pre post outs := by
  intro _ _ _ _ _ _ _ heq ps
  exact ps.k01 heq

#tooth tooth_frozen_blocks_hot_std_and_freeze :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {terms pre post : Dg} {outs : List Word},
      (blk mem 14).b.toNat < (blk mem 8).b.toNat →
      ((blk mem 14).c = 0#64 ∨ (blk mem 14).c = 1#64 ∨ (blk mem 14).c = 3#64) →
      ¬ PortStep H Q mem terms pre post outs := by
  intro _ _ mem _ _ _ _ hfrz hkind ps
  have huf : (blk mem 14).c.toNat < 2 ∨ (blk mem 14).c = 3#64 := by
    rcases hkind with h | h | h
    · exact .inl (by rw [h]; decide)
    · exact .inl (by rw [h]; decide)
    · exact .inr h
  have := ps.unfrozen huf
  omega

#tooth tooth_two_sigs_cannot_pass_cold :
    ∀ b0 b1 b2 : Bool, b0.toNat + b1.toNat + b2.toNat ≤ 2 →
      ¬ (needCount 2#64 ≤ b0.toNat + b1.toNat + b2.toNat) := by
  intro b0 b1 b2 hle hge
  unfold needCount at hge
  simp at hge
  omega

#tooth tooth_cold_bypasses_freeze_window_and_drawdown :
    let kind : Word := 2#64
    let now : Word := 5#64
    let frozenUntil : Word := 100#64
    let window : Word := 20#64
    let t0 : Word := 1#64
    let a0 : Word := 50#64
    let spent : Word := 100#64
    let drawdown : Word := 100#64
    let n : Word := 500#64
    now.toNat < frozenUntil.toNat ∧
    liveAmt now window t0 a0 ≠ 0#64 ∧
    spent.toNat + (if kind.toNat < 2 then n.toNat else 0) ≤ drawdown.toNat ∧
    ¬ (kind.toNat < 2 ∨ kind = 3#64) := by
  decide

#assert_std_axioms
  entry_region
  book_anchors_ok
  book_regions
  walletAuthorityBook_semantics
  PortStep.cold_or_thaw_needs_all_three
  PortStep.paying_splits_fee
  PortStep.freeze_thaw_zero_move
  PortStep.cold_preserves_limits_state
  tooth_duplicate_device_key_refused
  tooth_frozen_blocks_hot_std_and_freeze
  tooth_two_sigs_cannot_pass_cold
  tooth_cold_bypasses_freeze_window_and_drawdown

end PanZk.Zkvm.WalletAuthorityBook

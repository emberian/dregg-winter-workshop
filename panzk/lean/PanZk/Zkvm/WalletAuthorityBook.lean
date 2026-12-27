-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders
import Dsig.Tactics.StdAxioms

/-!
# A bound native-lamport port for a three-device wallet

The port pays a single pinned L1 address. It recomputes the transaction
with exactly one leg and its one value exit, so the fee cannot take the
place of the payment. Hot, standard and cold take one, two and three
distinct device signatures. A freeze takes one, an early thaw all three.
Each signature covers the account, instance, slot, nonce, operation,
amount, policy, both states and transaction. Four recent payments fit.
A fifth waits until the oldest expires. Hot and standard have an absolute
lifetime drawdown budget. Cold execution bypasses these limits.

The charter and wallet-state digests are sealed by the devices. The port
enforces its own rules. It does not execute the general payload decoder,
witness rules, clock or guardian circuit of WalletAuthority.
-/
namespace PanZk.Zkvm.WalletAuthorityBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

private abbrev U := W .u64

private def blockAt (i : Nat) : SemM DW := do
  readD (← constW (BitVec.ofNat 64 (2*i)))

private def different (x y : DW) : SemM Unit := do
  let lo ← (← x.a === y.a) &&w (← x.b === y.b)
  let hi ← (← x.c === y.c) &&w (← x.d === y.d)
  let eq ← lo &&w hi
  requireW (← ~w eq)

private def approval (i : Nat) (vk m : DW) (nonce zero one : U) : SemM U := do
  let a ← blockAt i
  requireLeW a.a one
  let present ← neZeroW a.a
  let _ ← withGuard present (signedM m vk nonce a.b a.c a.d zero legKeys)
  return a.a

private def recentM (now window time value zero : U) : SemM U := do
  amountM time
  amountM value
  requireLeW time now
  let endTime ← time +w window
  let live ← now <w endTime
  muxW live value zero

private def entry : SemM U := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let charter ← blockAt 0
  let k0 ← blockAt 1
  let k1 ← blockAt 2
  let k2 ← blockAt 3
  different k0 k1
  different k0 k2
  different k1 k2
  let payee ← blockAt 4
  let caps ← blockAt 5
  let policy ← blockAt 6
  let terms ← chainM z [charter, k0, k1, k2, payee, caps, policy]
  sameD terms (dwAt 6)
  let prior ← blockAt 7
  let state ← blockAt 8
  let times ← blockAt 9
  let amounts ← blockAt 10
  let pre ← chainM z [prior, state, times, amounts]
  sameD pre (dwAt 2)
  let next ← blockAt 11
  let account ← blockAt 12
  let inst ← blockAt 13
  let op ← blockAt 14
  let nonce := op.a
  let now := op.b
  let kind := op.c
  let n := op.d
  let salt ← blockAt 15
  let fee := (← blockAt 19).a
  requireLeW fee n
  let paid ← n -w fee
  requireLtW kind (← constW 5#64)
  let paying ← kind <w three
  let limited ← kind <w two
  let hot ← kind === zero
  let std ← kind === one
  let freeze ← kind === three
  let thaw ← kind === (← constW 4#64)
  let need ← muxW (← hot ||w freeze) one (← muxW std two three)
  requireLeW state.a now
  requireLtW zero caps.a
  requireLtW zero policy.a
  for x in [now, n, caps.a, caps.b, caps.c, caps.d, policy.a, policy.b, state.c] do
    amountM x
  let x0 ← recentM now caps.a times.a amounts.a zero
  let x1 ← recentM now caps.a times.b amounts.b zero
  let x2 ← recentM now caps.a times.c amounts.c zero
  let x3 ← recentM now caps.a times.d amounts.d zero
  let total ← state.c +w (← muxW limited n zero)
  requireLeW total policy.b
  let _ ← withGuard paying (requireLtW zero paid)
  let _ ← withGuard limited (do
    requireEqW x0 zero
    let spent ← (← x1 +w x2) +w (← x3 +w n)
    let cap ← muxW hot caps.c caps.d
    requireLeW spent cap
    requireLeW n (← muxW hot caps.b caps.d))
  let _ ← withGuard (← ~w paying) (requireEqW n zero)
  let _ ← withGuard (← limited ||w freeze) (requireLeW state.b now)
  let frozen ← muxW freeze (← now +w policy.a) (← muxW thaw zero state.b)
  let times' ← muxD limited ⟨times.b, times.c, times.d, now⟩ times
  let amounts' ← muxD limited ⟨amounts.b, amounts.c, amounts.d, n⟩ amounts
  let post ← chainM z [next, ⟨now, frozen, total, zero⟩, times', amounts']
  let eight ← constW 8#64
  let due ← hashD payee (← hashD z (← hashD ⟨eight, paid, zero, zero⟩ z))
  let tx ← chainM z [← hashD salt (← muxD paying due z), account]
  let tag ← constW 0x5741504f52543031#64
  let m ← chainM z [⟨tag, zero, zero, zero⟩, terms, inst, account, pre, post, op, tx]
  let a ← approval 16 k0 m nonce zero one
  let b ← approval 17 k1 m nonce zero one
  let c ← approval 18 k2 m nonce zero one
  requireLeW need (← (← a +w b) +w c)
  let gain ← zero -w n
  let root ← allocD post
  let mut tail := zero
  for x in ([zero, gain, zero] ++ tx.wires ++ [nonce, now] ++ account.wires ++ inst.wires).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

def book : SemBook where
  name := "wallet_authority_port"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionC 0 "wallet_authority_port" 1 8 entry, climbSrc, sigSrc]

def abi : StateAbi := ⟨4, 17⟩

/-- Four per-entry guards are enough even when all live amounts are maximal. -/
theorem window_exact (a b c n : Nat) (ha : a < 2^62) (hb : b < 2^62)
    (hc : c < 2^62) (hn : n < 2^62) :
    (a+b+c+n) % 2^64 = a+b+c+n := Nat.mod_eq_of_lt (by omega)

/-- Shifting out the oldest entry loses no live outflow. -/
theorem shift_live (now window : Nat) (f : Nat × Nat → Nat)
    (meaning : ∀ p, f p = if now < p.1 + window then p.2 else 0)
    (a b c d : Nat × Nat) (n : Nat) (positive : 0 < window) (free : f a = 0) :
    ([b,c,d,(now,n)].map f).sum = ([a,b,c,d].map f).sum + n := by
  have e : f (now,n) = n := by rw [meaning]; simp [positive]
  simp [free, e, Nat.add_assoc]

/-- The recursive regions for the tree and signature have the step book's contracts.
The entry must still establish the port policy from their results. -/
def contracts (H : Comp) (Q : Asked) : BookContracts book
  | 0, _, _, _, cs, _ => cs.length = 8
  | 1, mem, a0, a1, cs, ret => stepContracts H Q 1 mem a0 a1 cs ret
  | 2, mem, a0, a1, cs, ret => stepContracts H Q 2 mem a0 a1 cs ret
  | _ + 3, _, _, _, _, _ => False

theorem device_regions {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (src : SemSrc) (member : src ∈ [climbSrc, sigSrc]) :
    RegionSatisfiesContract book sponge (contracts H Q) src := by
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
    | 0, h => exact absurd (nine.symm.trans h) (by decide)
    | 1, h => exact h
    | 2, h => exact h
    | _ + 3, h => exact False.elim h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact key

#assert_std_axioms window_exact
#assert_std_axioms shift_live
#assert_std_axioms device_regions

end PanZk.Zkvm.WalletAuthorityBook

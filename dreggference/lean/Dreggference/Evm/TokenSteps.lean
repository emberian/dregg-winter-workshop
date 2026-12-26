-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymPack
import Dreggference.Evm.TokenCode
import Dreggference.Evm.Weth9Trace

/-!
# Along a token's path

The steps with which a written path (`SymPack`) is shown to succeed, and the words that token code
computes: masks of addresses, a mapping's slot, comparisons.
-/

namespace Dreggference.Evm.TokenRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode
set_option autoImplicit false

/-! ## Steps along a path -/

section
variable {Q : State → Nat → Bytes → Prop} {m : Nat} {env : Env} {r : Option Bytes} {st : State} {g : Nat} {k : Tree}

/-- A definition gives its observation the value `v` its expression has. -/
theorem ok_def {n : Nat} {x : Expr} (v : U256) (hv : x.eval env = v) (hm : m ≤ n)
    (h : k.ok Q (n + 1) (env.withObs n v) r st g) : (Tree.guard (.op2 .eq (.obs n) x) true k).ok Q m env r st g := by
  subst hv
  simp only [Tree.ok, letOf]
  rw [ite_eq_left hm]
  exact h

/-- A condition that holds. -/
theorem ok_cond {c : Expr} {d : Bool} (hl : letOf m c d = none) (hc : decide (c.eval env ≠ 0) = d)
    (h : k.ok Q m env r st g) : (Tree.guard c d k).ok Q m env r st g := by
  simp only [Tree.ok, hl]
  exact ⟨hc, h⟩

/-- Go on with what the rest of the path reads: observations `ob` of which `P` is known. -/
theorem ok_forget {ctx : CallContext} {store : U256 → U256} {rd : Nat → Bytes} (P : (Nat → U256) → Prop)
    (hE : env = { ctx, store, rd, obs := env.obs }) (hp : P env.obs)
    (h : ∀ ob, P ob → k.ok Q m { ctx, store, rd, obs := ob } r st g) : k.ok Q m env r st g := by
  rw [hE]; exact h _ hp

/-! The gas is `G - c`: `G` at the start and `c` paid, a literal the step adds up to. -/

theorem ok_charge {G c n : Nat} (c' : Nat) (e : c + n = c') (hG : c' ≤ G) (h : k.ok Q m env r st (G - c')) :
    (Tree.charge n k).ok Q m env r st (G - c) := by
  subst e; exact ⟨by omega, by rw [Nat.sub_sub]; exact h⟩

theorem ok_read {G c : Nat} {key : Expr} (c' : Nat) (e : c + 2100 = c') (hG : c' ≤ G) (h : k.ok Q m env none st (G - c')) :
    (Tree.sload key k).ok Q m env r st (G - c) := by
  subst e; exact ⟨by omega, by rw [Nat.sub_sub]; exact h⟩

theorem ok_write {G c : Nat} {key v : Expr} (K V : U256) (hk : key.eval env = K) (hv : v.eval env = V) (c' : Nat)
    (e : c + 22100 = c') (hG : c' ≤ G) (hs : env.ctx.isStatic = false)
    (h : k.ok Q m env none (st.setStorageValue env.ctx.recipient K V) (G - c')) :
    (Tree.sstore key v k).ok Q m env r st (G - c) := by
  subst e hk hv; exact ⟨hs, by omega, by rw [Nat.sub_sub]; exact h⟩

theorem ok_gas {G c i : Nat} (c' : Nat) (e : c + 2 = c') (hG : c' ≤ G)
    (h : ∀ v : U256, G - c' ≤ v.toNat → k.ok Q (i + 1) (env.withObs i v) r st (G - c')) :
    (Tree.eff .gas [] [i] k).ok Q m env r st (G - c) := by
  subst e; exact ⟨by omega, fun v hv => by rw [Nat.sub_sub] at hv ⊢; exact h v hv⟩

/-- The size of a returned word. -/
theorem ok_size {G c i : Nat} {x : U256} (c' : Nat) (e : c + 2 = c') (hG : c' ≤ G)
    (h : k.ok Q (i + 1) (env.withObs i (Nat.toU256 32)) (some x.toBytes) st (G - c')) :
    (Tree.eff .returndatasize [] [i] k).ok Q m env (some x.toBytes) st (G - c) := by
  subst e; exact ⟨by omega, _, rfl, by rw [U256.length_toBytes, Nat.sub_sub]; exact h⟩

/-- A read of the running account's storage that the path takes as an observation. -/
theorem ok_sload {G c : Nat} {key : Expr} {i : Nat} (v : U256) (hv : (st.get env.ctx.recipient).storage.get (key.eval env) = v)
    (c' : Nat) (e : c + 2100 = c') (hG : c' ≤ G) (h : k.ok Q (i + 1) (env.withObs i v) none st (G - c')) :
    (Tree.eff .sload [key] [i] k).ok Q m env r st (G - c) := by
  subst hv e; exact ⟨by omega, by rw [Nat.sub_sub]; exact h⟩

/-- A call whose code runs: with the operands' words, the input's bytes and the run of the code. -/
theorem ok_call {op : MessageOp} {x0 x1 x2 x3 x4 x5 : Expr} {ms i n : Nat} {input : Data} (hop : op = .staticcall ∨ op = .delegatecall)
    (a1 : U256) (o1 o2 l1 l2 : Nat) {bs : Bytes} {need used : Nat} {st' : State}
    (h1 : x1.eval env = a1) (h2 : (x2.eval env).toNat = o1) (h3 : (x3.eval env).toNat = l1) (h4 : (x4.eval env).toNat = o2)
    (h5 : (x5.eval env).toNat = l2) (hin : input.bytes env = bs) (hd : env.ctx.depthLeft ≠ 0)
    (hdl : getDelegatedCodeAddress (st.get a1.toAddress).code = none) (hpre : ¬ env.ctx.block.rules.isPrecompile a1.toAddress)
    (hlen : bs.length = l1) (hroom : o1 + l1 ≤ ms) (hrl : (env.rd i).length < W) (hrn : min l2 (env.rd i).length = n)
    (hrun : Runs (childCtx env.ctx op a1.toAddress (st.get a1.toAddress).code bs) st need used (env.rd i) st')
    (hreq : need ≤ (x0.eval env).toNat) (he : expCosts ms [(o1, l1), (o2, l2)] = 0) {G c : Nat} (c' : Nat)
    (e : c + 2600 + used = c') (hG : c' ≤ G) (hn : need ≤ except64th (G - (c + 2600)))
    (h : k.ok Q (i + 1) (env.withObs i 1) (some (env.rd i)) st' (G - c')) :
    (Tree.call op [x0, x1, x2, x3, x4, x5] (.lit ms) input i n k).ok Q m env r st (G - c) := by
  subst h1 h2 h3 h4 h5 hin e
  simp only [Tree.ok, List.map_cons, List.map_nil, Size.eval, he, Nat.add_zero]
  refine ⟨hop, hd, hdl, hpre, hlen, hroom, hrl, hrn, need, used, st', hrun, hreq, by omega, ?_, ?_⟩
  · rw [Nat.sub_sub]; exact hn
  · rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc]; exact h
end

/-- A read of an account's storage after a write to it. -/
theorem get_written (st : State) (t : Address) (a v x : U256) :
    ((st.setStorageValue t a v).get t).storage.get x = if x = a then v else (st.get t).storage.get x := by
  rw [State.setStorageValue_get_self]
  by_cases h : x = a
  · subst h; rw [ite_eq_left rfl]; exact Storage.get_set_self _ _ _
  · rw [ite_eq_right h]; exact Storage.get_set_ne _ (Ne.symm h) _

theorem forwards {g need : Nat} (h : need + need / 63 + 1 ≤ g) : need ≤ except64th g := by unfold except64th; omega

/-- The value of an expression on what was observed so far. -/
macro "evl" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Expr.eval, Data.bytes, Store.eval, Env.withObs, Op1.fn, Op2.fn, Op3.fn, EnvOp.read,
    reduceIte, Nat.reduceEqDiff, List.append_nil, $ls,*])

/-- A charge or a read that observes nothing. -/
macro "paid" : tactic => `(tactic| refine ⟨by omega, ?_⟩)

/-! ## Words -/

/-- `2 ^ 160 - 1`, the mask of an address. -/
def mask : U256 := Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff
/-- `2 ^ 255 - 1`. -/
def low : U256 := Nat.toU256 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem mask_eq : Nat.toU256 1 <<< (Nat.toU256 160).toNat - Nat.toU256 1 = mask := by decide +kernel

theorem and_mask {x : U256} (h : x.toNat < 2 ^ 160) : U256.and mask x = x := mask_of_lt x h
theorem and_comm' (x y : U256) : U256.and x y = U256.and y x := by
  apply U256.toNat_inj; rw [U256.toNat_and, U256.toNat_and, Nat.and_comm]
theorem mask_and {x : U256} (h : x.toNat < 2 ^ 160) : U256.and x mask = x := by rw [and_comm']; exact and_mask h
theorem and_low {x : U256} (h : x.toNat < 2 ^ 255) : U256.and low x = x := by
  apply U256.toNat_inj
  rw [U256.toNat_and, low, lit_toNat, show (0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : Nat) % W = 2 ^ 255 - 1 by decide +kernel,
    Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
theorem low_toNat : low.toNat = 2 ^ 255 - 1 := by decide +kernel

theorem top_zero {x : U256} (h : x.toNat < 2 ^ 255) : x >>> (Nat.toU256 255).toNat = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, lit_toNat, Nat.shiftRight_eq_div_pow, show 255 % W = 255 by decide +kernel, Nat.div_eq_of_lt h]
  rfl

theorem gt_zero {x y : U256} (h : x.toNat ≤ y.toNat) : U256.gtCheck x y = 0 := by
  by_cases h0 : U256.gtCheck x y = 0
  · exact h0
  · have := U256.lt_iff_toNat_lt_toNat.1 (U256.gtCheck_ne_zero_iff.1 h0); omega
theorem lt_zero {x y : U256} (h : y.toNat ≤ x.toNat) : U256.ltCheck x y = 0 := by
  by_cases h0 : U256.ltCheck x y = 0
  · exact h0
  · have := U256.lt_iff_toNat_lt_toNat.1 (U256.ltCheck_ne_zero_iff.1 h0); omega

theorem one_ne : U256.eqCheck (Nat.toU256 1) 0 = 0 := by decide +kernel
theorem iszero_zero : U256.eqCheck 0 0 = 1 := by decide +kernel
theorem iszero_one : U256.eqCheck 1 0 = 0 := by decide +kernel

/-- The call data of `transfer(dst, amt)`. -/
def transferData (dst amt : U256) : Bytes := [0xa9, 0x05, 0x9c, 0xbb] ++ (dst.toBytes ++ amt.toBytes)

/-- The accounts after a transfer in the storage of `t`: the sender's word less the amount, then the
recipient's, as it is by then, more the amount. -/
def moved (st : State) (t : Address) (A B amt : U256) : State :=
  (st.setStorageValue t A ((st.get t).storage.get A - amt)).setStorageValue t B
    (amt + if B = A then (st.get t).storage.get A - amt else (st.get t).storage.get B)

/-- The slot of `x` in the mapping at `base`: Keccak-256 of the two words. -/
def mapSlot (base x : U256) : U256 := Bytes.keccak (x.toBytes ++ base.toBytes)

theorem word_take (x : U256) : x.toBytes.take 32 = x.toBytes := List.take_of_length_le (by rw [U256.length_toBytes])

/-- A word argument, read back from the call data it was put in. -/
theorem arg_slice (pre post : Bytes) (a : U256) {n : Nat} (hn : pre.length = n) :
    Bytes.toU256 ((pre ++ (a.toBytes ++ post)).sliceD n 32 0) = a := by
  subst hn
  unfold List.sliceD
  rw [List.drop_left, Weth9.takeD_of_le 0 32 _ (by rw [List.length_append, U256.length_toBytes]; omega),
    List.take_append_of_le_length (by rw [U256.length_toBytes]), word_take]
  exact U256.toU256_toBytes a

theorem data_dst (dst amt : U256) : Bytes.toU256 ((transferData dst amt).sliceD ((Nat.toU256 0).toNat + 4) 32 0) = dst := by
  rw [toU256_zero_toNat]; exact arg_slice [0xa9, 0x05, 0x9c, 0xbb] amt.toBytes dst rfl

theorem data_amt (dst amt : U256) : Bytes.toU256 ((transferData dst amt).sliceD ((Nat.toU256 0).toNat + 36) 32 0) = amt := by
  rw [toU256_zero_toNat]
  have := arg_slice ([0xa9, 0x05, 0x9c, 0xbb] ++ dst.toBytes) [] amt (n := 36) (by simp [U256.length_toBytes])
  simpa [transferData] using this

theorem slice_all (a : U256) : a.toBytes.sliceD 0 32 0 = a.toBytes := by
  unfold List.sliceD
  rw [List.drop_zero, Weth9.takeD_of_le 0 32 _ (by rw [U256.length_toBytes]), word_take]

theorem transferData_length (dst amt : U256) : (transferData dst amt).length = 68 := by
  simp [transferData, U256.length_toBytes]

theorem transferData_all (dst amt : U256) :
    (transferData dst amt).sliceD ((Nat.toU256 0).toNat + 0) 68 0 = transferData dst amt := by
  rw [toU256_zero_toNat]
  unfold List.sliceD
  rw [List.drop_zero, Weth9.takeD_of_le 0 68 _ (by rw [transferData_length]),
    List.take_of_length_le (by rw [transferData_length])]

/-! ## Where the tokens keep things -/

/-- USDC on Base: the proxy's implementation and administrator. Balances are at slot 9. -/
def usdcImplAt : U256 := Nat.toU256 0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3
def usdcAdminAt : U256 := Nat.toU256 0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b
/-- The beacon of the stock tokens on Robinhood Chain, `0xe10b…1b00`, as a word. -/
def beaconWord : U256 := Nat.toU256 0xe10b6f6b275de231345c20d14ab812db62151b00
/-- Where a stock token's balances are: ERC-7201's slot of `openzeppelin.storage.ERC20`. -/
def balancesAt : U256 := Nat.toU256 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00
/-- The token's own pause. -/
def pausedAt : U256 := Nat.toU256 0x8d25ea8ee309999a79f0af498fbab0e424669497170669bd9e93b81a62babc01
/-- The multiplier, the one that comes next, and when. -/
def multiplierAt : U256 := Nat.toU256 0x395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d00
def nextMultiplierAt : U256 := Nat.toU256 0x395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d01
def multiplierTimeAt : U256 := Nat.toU256 0x395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d02

/-- The rules these tokens run under: `Usual`, with shifts and `PUSH0`. -/
structure Modern (rules : ForkRules) : Prop extends Usual rules where
  shifts : rules.opcodes.shifts = true
  push0 : rules.opcodes.push0 = true
  precompiles : ∀ a ∈ rules.precompiles, a.toNat ≤ 256

theorem Modern.features {rules : ForkRules} (h : Modern rules) : ∀ f ∈ features, f.get rules.opcodes = true := by
  intro f hf
  simp only [TokenCode.features, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact h.shifts
  · exact h.push0

/-- Prague's and Osaka's rules are such rules. -/
theorem modern_prague : Modern (Fork.ruleSet .prague) :=
  { access := by decide, stateGas := by decide, cold := by decide, net := by decide, shifts := by decide, push0 := by decide,
    precompiles := by decide +kernel }
theorem modern_osaka : Modern (Fork.ruleSet .osaka) :=
  { access := by decide, stateGas := by decide, cold := by decide, net := by decide, shifts := by decide, push0 := by decide,
    precompiles := by decide +kernel }

/-- A context that runs `bytes` on the call data `sel ‖ args` runs what the path of that entry point says. -/
theorem holds_code {ctx : CallContext} (hu : Modern ctx.block.rules) {bytes : List UInt8} (hcode : ctx.code = ⟨⟨bytes⟩⟩)
    (hlen : bytes.length ≤ 2 ^ 15) (sel args : Bytes) (hsel : sel.length = 4) (hn : args.length = 0 ∨ 28 ≤ args.length)
    (hcd : ctx.calldata = sel ++ args) :
    ({ features := features, selector := some (Bytes.toNat sel), cdsize := some (4 + args.length),
       code := some (Code.ofBytes 15 bytes) } : Cfg).Holds ctx where
  features := hu.features
  selector := by
    intro v hv
    cases hv
    rcases hn with h0 | hn
    · rw [List.length_eq_zero_iff] at h0; subst h0
      exact (Weth9.holds_selector sel hsel ctx (by rw [hcd, List.append_nil])).selector _ rfl
    · exact (Weth9.holds sel args.length hsel ctx args rfl hn hcd).selector _ rfl
  cdsize := by
    intro v hv
    cases hv
    rw [hcd, List.length_append, hsel]
  code := by
    intro c hc
    cases hc
    rw [hcode]
    exact Code.bytes_ofBytes 15 bytes hlen

theorem reads_code {bytes : List UInt8} (h : bytes.length ≤ 2 ^ 15) :
    Reads ⟨⟨bytes⟩⟩ (Code.ofBytes 15 bytes).getOp (Code.ofBytes 15 bytes).jumpOk :=
  ⟨Code.getOp_eq 15 bytes h, Code.jumpable 15 bytes h⟩

/-- An address past 256 is no precompile. -/
theorem Modern.not_precompile {rules : ForkRules} (h : Modern rules) {a : Address} (ha : 256 < a.toNat) :
    ¬ rules.isPrecompile a := fun hp => Nat.not_lt.2 (h.precompiles a hp) ha

theorem usdcProxy_length : usdcProxyBytes.length ≤ 2 ^ 15 := by decide +kernel
theorem usdcImpl_length : usdcImplBytes.length ≤ 2 ^ 15 := by decide +kernel
theorem equityProxy_length : equityProxyBytes.length ≤ 2 ^ 15 := by decide +kernel
theorem equityBeacon_length : equityBeaconBytes.length ≤ 2 ^ 15 := by decide +kernel
theorem equityImpl_length : equityImplBytes.length ≤ 2 ^ 15 := by decide +kernel

#assert_std_axioms modern_prague modern_osaka ok_def ok_cond holds_code reads_code equityImpl_length

end Dreggference.Evm.TokenRun

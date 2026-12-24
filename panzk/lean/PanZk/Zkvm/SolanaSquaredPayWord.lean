-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.PqSequentialBeacon
import PanZk.Bushel.GuardedWallet

/-!
# Payments a hash each, settled by one leg

The machine of `panzk_zkvm::solana_squared::payword`, whose bytes are the ones here. The account's key is a `Channel`: who
pays whom, the price of a tick, how many there may be, the slot from which the payer takes back what is left, and the end of
the payer's hash chain. The commitment holds how many ticks were settled and the string that settled them.

* `settle_pays`: a settlement moves the ticks since the last one at the channel's price, signed by the payee;
* `outflow_before_expiry`: before the expiry nothing else leaves the account;
* `settle_needs_word`: who settles tick `n` shows the payer's own string for it, or two strings hashed collide;
* `settle_accepted`: a payee with that string is not refused, however many ticks it settles;
* `paid_is_settled`, `never_over_cap`: over any run of the account the settlements add up to the ticks settled, and to no
  more than the cap;
* `channel_account`: in the kernel, such an account changes by accepted legs and deposits alone.
-/

namespace PanZk.Zkvm.SolanaSquaredPayWord

open PanZk.Bushel.PqSmartWallet (le le_length le_inj)
open PanZk.Bushel.GuardedWallet (Keyed Legs keyed_account digest50)
open PanZk.Zkvm.SolanaSquared (LegStatement VkAccount Backend Config L2State Action Asset Digest Key)
open Dsig.Crypto.PqSequentialBeacon (run run_add asks turbo str Broken same_or_broken)

set_option autoImplicit false

abbrev Bytes := List UInt8

structure Channel where
  payer : Bytes
  payee : Bytes
  asset : Asset
  price : Nat
  ticks : Nat
  expiry : Nat
  root : Bytes

structure State where
  settled : Nat
  anchor : Bytes
  deriving DecidableEq

inductive Move where
  | fund
  | settle (tick : Nat) (word : Bytes)
  | refund

/-- A signature check (key, message, signature), the chain's hash, the hash of commitments, what is signed of a leg, and what
each step of a channel's chain hashes beside the string. -/
structure Ctx where
  ed : Bytes → Bytes → Bytes → Bool
  H : Bytes → Bytes
  D : Bytes → Digest
  msg : LegStatement → Bytes
  tag : Channel → Key → Bytes

def numbers (c : Channel) : Bytes := le 8 c.asset.toNat ++ le 8 c.price ++ le 8 c.ticks ++ le 8 c.expiry

/-- `Channel::tag`, before the hash. -/
def tagBytes (c : Channel) (account : Bytes) : Bytes :=
  str "solana-squared.payword/v1" ++ account ++ c.payer ++ c.payee ++ numbers c

def Channel.bytes (c : Channel) : Bytes := c.payer ++ c.payee ++ numbers c ++ c.root

def State.bytes (s : State) : Bytes := le 8 s.settled ++ s.anchor

theorem state_bytes_inj {s t : State} (hs : s.settled < 256 ^ 8) (ht : t.settled < 256 ^ 8) (h : s.bytes = t.bytes) : s = t := by
  cases s; cases t
  obtain ⟨a, b⟩ := List.append_inj h (by simp [le_length])
  simp only [State.mk.injEq]
  exact ⟨le_inj 8 _ _ hs ht a, b⟩

/-- `MAX_TICKS`. -/
def maxTicks : Nat := 2 ^ 24

def next (s : State) : Move → State
  | .settle n w => ⟨n, w⟩
  | _ => s

/-- **What the receiver of a leg checks.** -/
def accepts (C : Ctx) (c : Channel) (st : LegStatement) (s : State) (m : Move) (sig : Bytes) : Bool :=
  decide (C.D s.bytes = st.before ∧ C.D (next s m).bytes = st.after) &&
    match st.deltas with
    | [d] =>
      decide (d.asset = c.asset) &&
        match m with
        | .fund => decide (0 ≤ d.delta.toInt) && C.ed c.payer (C.msg st) sig
        | .refund => decide (c.expiry ≤ st.slot ∧ d.delta.toInt ≤ 0) && C.ed c.payer (C.msg st) sig
        | .settle n w =>
          decide (s.settled < n ∧ n ≤ c.ticks ∧ n ≤ maxTicks ∧ d.delta.toInt = -(((n - s.settled) * c.price : Nat) : Int) ∧
            run C.H (C.tag c st.key) w (n - s.settled) = s.anchor) && C.ed c.payee (C.msg st) sig
    | _ => false

section Facts
variable {C : Ctx} {c : Channel} {st : LegStatement} {s : State} {m : Move} {sig : Bytes}

/-- What a leg takes into the account. -/
def moved (st : LegStatement) : Int := (st.deltas.map (·.delta.toInt)).sum

/-- **A settlement moves its ticks' price**, by the payee's signature, for a string that many steps before the last. -/
theorem settle_pays {n : Nat} {w : Bytes} (h : accepts C c st s (.settle n w) sig = true) :
    s.settled < n ∧ n ≤ c.ticks ∧ moved st = -(((n - s.settled) * c.price : Nat) : Int) ∧
      run C.H (C.tag c st.key) w (n - s.settled) = s.anchor ∧ C.ed c.payee (C.msg st) sig = true := by
  simp only [accepts, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i d e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨a, b, -, d, r⟩, g⟩ := h
    exact ⟨a, b, by simp [moved, e, d], r, g⟩
  · cases h

/-- **Before the expiry only settlements pay out**, and after it the payer signs for the rest. -/
theorem outflow_before_expiry (h : accepts C c st s m sig = true) (out : moved st < 0) :
    (∃ n w, m = .settle n w) ∨ (m = .refund ∧ c.expiry ≤ st.slot ∧ C.ed c.payer (C.msg st) sig = true) := by
  cases m with
  | settle n w => exact .inl ⟨n, w, rfl⟩
  | fund =>
    simp only [accepts, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · rename_i d e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [moved, e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at out
      omega
    · cases h
  | refund =>
    simp only [accepts, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .inr ⟨rfl, h.2.1.1, h.2.2⟩
    · cases h

/-- The strings `n` steps from `a` hash. -/
def chain (H : Bytes → Bytes) (tag a : Bytes) (n : Nat) : List Bytes := (List.range n).map (asks H tag a)

theorem chain_mono {H : Bytes → Bytes} {tag a : Bytes} {n : Nat} : ∀ x ∈ chain H tag a n, x ∈ chain H tag a (n + 1) := by
  intro x hx
  simp only [chain, List.mem_map, List.mem_range] at hx ⊢
  obtain ⟨i, hi, e⟩ := hx
  exact ⟨i, Nat.lt_succ_of_lt hi, e⟩

/-- Chains that end together began together, or two of their strings collide. -/
theorem run_back {H : Bytes → Bytes} {tag a b : Bytes} : ∀ n, run H tag a n = run H tag b n →
    a = b ∨ Broken H (chain H tag a n ++ chain H tag b n)
  | 0, h => .inl h
  | n + 1, h => by
    have last : ∀ x, asks H tag x n ∈ chain H tag x (n + 1) := fun x =>
      List.mem_map.2 ⟨n, List.mem_range.2 (Nat.lt_succ_self n), rfl⟩
    rcases same_or_broken (List.mem_append_left _ (last a)) (List.mem_append_right _ (last b)) h with e | bad
    · rcases run_back n (List.append_cancel_right e) with e | bad
      · exact .inl e
      · refine .inr (bad.mono fun x hx => ?_)
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (chain_mono x hx)
        · exact List.mem_append_right _ (chain_mono x hx)
    · exact .inr bad

/-- **Settling tick `n` takes the payer's string for it.** While the account's string is on the chain from the payer's `seed`,
an accepted settlement shows the seed's own string `c.ticks - n` steps on, and leaves the account on the chain; or two of the
strings hashed collide. -/
theorem settle_needs_word {seed : Bytes} {n : Nat} {w : Bytes} (h : accepts C c st s (.settle n w) sig = true)
    (on : s.anchor = run C.H (C.tag c st.key) seed (c.ticks - s.settled)) :
    w = run C.H (C.tag c st.key) seed (c.ticks - n) ∨
      Broken C.H (chain C.H (C.tag c st.key) w (n - s.settled) ++
        chain C.H (C.tag c st.key) (run C.H (C.tag c st.key) seed (c.ticks - n)) (n - s.settled)) := by
  obtain ⟨a, b, -, r, -⟩ := settle_pays h
  refine run_back _ ?_
  rw [r, on, run_add]
  congr 1
  omega

/-- **A payee with the string is paid**: every settlement that shows it, moves its price and is signed is accepted. -/
theorem settle_accepted {seed : Bytes} {n : Nat} {d : PanZk.Bushel.AssetDelta}
    (on : s.anchor = run C.H (C.tag c st.key) seed (c.ticks - s.settled)) (new : s.settled < n) (cap : n ≤ c.ticks)
    (small : c.ticks ≤ maxTicks) (hd : st.deltas = [d]) (asset : d.asset = c.asset)
    (price : d.delta.toInt = -(((n - s.settled) * c.price : Nat) : Int))
    (before : C.D s.bytes = st.before)
    (after : C.D (State.bytes ⟨n, run C.H (C.tag c st.key) seed (c.ticks - n)⟩) = st.after)
    (signed : C.ed c.payee (C.msg st) sig = true) :
    accepts C c st s (.settle n (run C.H (C.tag c st.key) seed (c.ticks - n))) sig = true := by
  have r : run C.H (C.tag c st.key) (run C.H (C.tag c st.key) seed (c.ticks - n)) (n - s.settled) = s.anchor := by
    rw [on, run_add]; congr 1; omega
  simp only [accepts, hd, Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨before, after⟩, decide_eq_true asset,
    decide_eq_true ⟨new, cap, Nat.le_trans cap small, price, r⟩, signed⟩

end Facts

/-! ## Runs of an account -/

/-- Accepted legs, one after another, with what the settlements among them paid. -/
inductive Runs (C : Ctx) (c : Channel) : State → Nat → State → Prop where
  | none (s : State) : Runs C c s 0 s
  | settle {s t : State} {paid : Nat} (st : LegStatement) (n : Nat) (w sig : Bytes)
      (ok : accepts C c st s (.settle n w) sig = true) (rest : Runs C c ⟨n, w⟩ paid t) :
      Runs C c s ((moved st).natAbs + paid) t
  | other {s t : State} {paid : Nat} (st : LegStatement) (m : Move) (sig : Bytes) (ok : accepts C c st s m sig = true)
      (still : next s m = s) (rest : Runs C c s paid t) : Runs C c s paid t

/-- **The settlements add up to the ticks settled.** -/
theorem paid_is_settled {C : Ctx} {c : Channel} {s t : State} {paid : Nat} (r : Runs C c s paid t) :
    s.settled ≤ t.settled ∧ paid = (t.settled - s.settled) * c.price := by
  induction r with
  | none s => exact ⟨Nat.le_refl _, by simp⟩
  | @settle s t paid st n w sig ok _ ih =>
    obtain ⟨a, -, m, -⟩ := settle_pays ok
    obtain ⟨b, e⟩ := ih
    simp only at b e
    refine ⟨by omega, ?_⟩
    rw [m, Int.natAbs_neg, Int.natAbs_natCast, e, ← Nat.add_mul]
    congr 1
    omega
  | other _ _ _ _ _ _ ih => exact ih

/-- And to no more than the cap. -/
theorem never_over_cap {C : Ctx} {c : Channel} {s t : State} {paid : Nat} (r : Runs C c s paid t) (hs : s.settled ≤ c.ticks) :
    t.settled ≤ c.ticks ∧ paid ≤ c.ticks * c.price := by
  have top : t.settled ≤ c.ticks := by
    induction r with
    | none => exact hs
    | settle _ _ _ _ ok _ ih => exact ih (settle_pays ok).2.1
    | other _ _ _ _ _ _ ih => exact ih hs
  exact ⟨top, by rw [(paid_is_settled r).2]; exact Nat.mul_le_mul_right _ (by omega)⟩

/-- **In the kernel an account under a channel's key changes by accepted legs and by deposits alone.** -/
theorem channel_account {Pf : Type} {cfg : Config} {be : Backend Pf} {K : Digest} {C : Ctx} {c : Channel}
    {s s' : L2State} {act : Action Pf} (G : Keyed (be.shown cfg s act) K fun st => ∃ s m sig, accepts C c st s m sig = true)
    (h : SolanaSquared.apply cfg be s act = some s') {k : Key} {v : VkAccount}
    (g : SolanaSquared.get k s.accounts = some (.vk v)) (hv : v.vk = K) :
    ∃ w, SolanaSquared.get k s'.accounts = some (.vk w) ∧
      ((∃ tx, Legs (fun st => ∃ s m sig, accepts C c st s m sig = true) tx s.slot k v w) ∨
        ∃ d, cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ w = { v with port := SolanaSquared.bump d.asset d.amount v.port }) :=
  keyed_account G h g hv

/-! ## A payee by its name -/

/-- `Dreggference.ObliviousNaming.deriveNameKeyWords`, of a name's bytes. -/
def nameKey (name : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (str "DRGNAME/KEY/v1" ++ le 8 name.length ++ (name ++ List.replicate (64 - name.length) 0)) 0x1f 50

/-- The account at a name's key is under the key `vk`. -/
def ownedBy (l : SolanaSquared.Ledger) (k : Key) (vk : Digest) : Prop :=
  ∃ v, SolanaSquared.get k l = some (.vk v) ∧ v.vk = vk

/-- A ledger gives a name one owner. -/
theorem one_owner {l : SolanaSquared.Ledger} {k : Key} {vk vk' : Digest} (h : ownedBy l k vk) (h' : ownedBy l k vk') : vk = vk' := by
  obtain ⟨v, g, rfl⟩ := h
  obtain ⟨w, g', rfl⟩ := h'
  rw [g] at g'
  cases g'
  rfl

/-! ## The bytes of Rust

`payword::tests::bytes_are_leans` has these strings: a channel of four ticks, its chain from the seed `7…7`, and a name. -/

section Vectors
open Dsig.Emit.MlDsa (hexBytes)

private def terms : Channel := ⟨List.replicate 32 1, List.replicate 32 2, 0#64, 3, 4, 50, []⟩
private def tag : Bytes := turbo (tagBytes terms (List.replicate 32 9 ++ List.replicate 18 0))
private def seed : Bytes := List.replicate 32 7
private def channel : Channel := { terms with root := run turbo tag seed 4 }

#guard tag == hexBytes "2e61ac9207dfd37dd56946bfca1a74d14f91d289e2ce159c3cfcc0d74201e83e"
#guard channel.root == hexBytes "cdcf94efc091c51680ca42fb28a77e225cca48b0c548ffb8b2f6d6a6b864b764"
#guard run turbo tag seed 3 == hexBytes "639c121bdf1b5897d5681402ea248c70ed0add1e97a0542b6288faf58d546084"
#guard digest50 "solana-squared.vk.payword/v1" [channel.bytes] ==
  hexBytes "f937c15be391ad9d86a97f06ef6ca63f40cb00211464e738d032fa68c78a47c9bb8900015aa533dee8bf6b8afaccb887f1b3"
#guard digest50 "solana-squared.payword/v1" [State.bytes ⟨0, channel.root⟩] ==
  hexBytes "601ef100c46a7a0c99b2c9689c2ab28666fb9fed37b3d4b2bdd66ee13c47113f27a4e7f2fb7b00bc4a4453123399db6ea691"
#guard nameKey (str "ember-01") ==
  hexBytes "38b44c8e1c1f3a3306b72bc6ca52422657b861253b1175bf93feef5cf08840c4ffbef584d71de5331117b27c108e0cb652bd"

end Vectors

/-! ## Teeth -/

def toy : Ctx := ⟨fun k _ s => k == s, Dsig.Crypto.PqSequentialBeacon.toy, fun _ => 0#400, fun _ => [], fun _ _ => [1]⟩

/-- Four ticks at 3 from the seed 7, until slot 50. -/
def toyC : Channel := ⟨[1], [2], 0#64, 3, 4, 50, run toy.H [1] [7] 4⟩

def toyLeg (slot : Nat) (delta : Int) : LegStatement := ⟨0#400, 0#400, 0, slot, 0#400, 0#400, [⟨0#64, BitVec.ofInt 64 delta⟩]⟩

/-- Three ticks are paid as three, for their string alone, to the payee alone, and once. -/
#tooth tooth_settle :
    let s : State := ⟨0, toyC.root⟩
    let w := run toy.H [1] [7]
    accepts toy toyC (toyLeg 0 (-9)) s (.settle 3 (w 1)) [2] = true ∧
      accepts toy toyC (toyLeg 0 (-12)) s (.settle 4 (w 1)) [2] = false ∧
      accepts toy toyC (toyLeg 0 (-12)) s (.settle 3 (w 1)) [2] = false ∧
      accepts toy toyC (toyLeg 0 (-9)) s (.settle 3 (w 1)) [1] = false ∧
      accepts toy toyC (toyLeg 0 0) ⟨3, w 1⟩ (.settle 3 (w 1)) [2] = false := by kernel_decide

/-- The payer waits for the expiry. -/
#tooth tooth_refund :
    accepts toy toyC (toyLeg 49 (-12)) ⟨0, toyC.root⟩ .refund [1] = false ∧
      accepts toy toyC (toyLeg 50 (-12)) ⟨0, toyC.root⟩ .refund [1] = true ∧
      accepts toy toyC (toyLeg 0 (-1)) ⟨0, toyC.root⟩ .fund [1] = false := by kernel_decide

#assert_std_axioms state_bytes_inj settle_pays outflow_before_expiry run_back settle_needs_word settle_accepted
  paid_is_settled never_over_cap channel_account one_owner tooth_settle tooth_refund

end PanZk.Zkvm.SolanaSquaredPayWord

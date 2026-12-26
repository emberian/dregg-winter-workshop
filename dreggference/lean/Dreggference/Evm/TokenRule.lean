-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenSteps
import Dreggference.Evm.Weth9Batch

/-!
# A token's rule: what its deployed code needs for a transfer to go through

A `Rule` pins what a token's `transfer` reads beside the two balances: the bytes of the token's account,
the words of its own storage that say whether it is paused and which code it runs, and the other accounts
its calls reach, with their bytes and words. `Rule.Law` says that where the pinned words are as pinned, a
transfer whose sender has the amount runs the deployed bytes to success and moves the two balances and
nothing else. `TokenLaws` has the rules of two tokens, with their laws.
-/

namespace Dreggference.Evm.TokenRule
open Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.TokenCode Dreggference.Evm.TokenRun
set_option autoImplicit false

/-- An account that the token's code calls or runs. -/
structure Other where
  addr : Address
  code : ByteArray
  /-- Words of its storage, each with what it has to be. -/
  fixed : List (U256 × U256)
  /-- A mapping whose word of each party has to be zero. -/
  clear : Option Nat

/-- What a token's `transfer` needs beside its balances. -/
structure Rule where
  code : ByteArray
  /-- The slot of the mapping of balances. -/
  base : Nat
  fixed : List (U256 × U256)
  others : List Other
  /-- The top bit of a balance's word is a freeze: balances stay below `2 ^ 255`. -/
  frozen : Bool
  /-- Gas that is enough. -/
  gas : Nat
  /-- Which transfers go through, of what the batch says in public. -/
  takes : Xfer → Bool

def Rule.slot (R : Rule) (a : Address) : U256 := mapSlot (Nat.toU256 R.base) a.toU256

def bal (st : State) (tok : Address) (x : U256) : U256 := (st.get tok).storage.get x

/-- The accounts after the transfer. -/
def Rule.after (R : Rule) (tok : Address) (st : State) (t : Xfer) : State :=
  moved st tok (R.slot t.src) (R.slot t.dst) t.amt

def Other.Holds (o : Other) (st : State) (ps : List Address) : Prop :=
  (st.get o.addr).code = o.code ∧ (∀ e ∈ o.fixed, bal st o.addr e.1 = e.2) ∧
    ∀ b, o.clear = some b → ∀ p ∈ ps, bal st o.addr (mapSlot (Nat.toU256 b) p.toU256) = 0

/-- The accounts a transfer needs, for the parties `ps`. -/
structure Rule.Ready (R : Rule) (st : State) (tok : Address) (ps : List Address) : Prop where
  code : (st.get tok).code = R.code
  fixed : ∀ e ∈ R.fixed, bal st tok e.1 = e.2
  apart : ∀ e ∈ R.fixed, ∀ p ∈ ps, e.1 ≠ R.slot p
  others : ∀ o ∈ R.others, o.Holds st ps
  frozen : R.frozen = true → ∀ p ∈ ps, (bal st tok (R.slot p)).toNat < 2 ^ 255

/-- A frame of the token's code on this transfer's call data. -/
structure Calls (R : Rule) (tok : Address) (t : Xfer) (ctx : CallContext) : Prop where
  rules : Modern ctx.block.rules
  code : ctx.code = R.code
  recipient : ctx.recipient = tok
  caller : ctx.caller = t.src
  value : ctx.value = 0
  dynamic : ctx.isStatic = false
  depth : 2 ≤ ctx.depthLeft
  data : ctx.calldata = transferData t.dst.toU256 t.amt

/-- There is such a frame for every transfer. -/
theorem calls_some (R : Rule) (tok : Address) (t : Xfer) : ∃ ctx, Calls R tok t ctx :=
  ⟨{ (default : CallContext) with
      code := R.code, recipient := tok, caller := t.src, value := 0, isStatic := false, depthLeft := 1024,
      calldata := transferData t.dst.toU256 t.amt, block := { (default : BlockContext) with fork := .prague } },
    modern_prague, rfl, rfl, rfl, rfl, rfl, by show (2 : Nat) ≤ 1024; decide, rfl⟩

/-- **The transfer runs**: every frame of the token's deployed bytes on it, from the accounts `st` with
the rule's gas, returns the word 1 and leaves exactly the accounts with the two balances moved. -/
def Rule.Ran (R : Rule) (tok : Address) (st : State) (t : Xfer) : Prop :=
  ∀ ctx, Calls R tok t ctx → Runs ctx st R.gas R.gas (Nat.toU256 1).toBytes (R.after tok st t)

/-- What the rule's code does. -/
def Rule.Law (R : Rule) : Prop :=
  ∀ (tok : Address) (st : State) (t : Xfer), R.Ready st tok [t.src, t.dst] → R.takes t = true →
    t.amt.toNat ≤ (bal st tok (R.slot t.src)).toNat →
    (R.frozen = true → (bal (R.after tok st t) tok (R.slot t.dst)).toNat < 2 ^ 255) →
    R.Ran tok st t

/-! ## What a transfer leaves -/

theorem after_self (R : Rule) (tok : Address) (st : State) (t : Xfer) (x : U256) :
    bal (R.after tok st t) tok x =
      if x = R.slot t.dst then t.amt + (if R.slot t.dst = R.slot t.src then bal st tok (R.slot t.src) - t.amt
        else bal st tok (R.slot t.dst))
      else if x = R.slot t.src then bal st tok (R.slot t.src) - t.amt else bal st tok x := by
  unfold bal Rule.after moved
  rw [get_written, get_written]

theorem after_other (R : Rule) (tok : Address) (st : State) (t : Xfer) {a : Address} (ha : a ≠ tok) :
    (R.after tok st t).get a = st.get a := by
  unfold Rule.after moved
  rw [State.setStorageValue_get_ne _ (Ne.symm ha), State.setStorageValue_get_ne _ (Ne.symm ha)]

theorem after_code (R : Rule) (tok : Address) (st : State) (t : Xfer) (a : Address) :
    ((R.after tok st t).get a).code = (st.get a).code ∧ ((R.after tok st t).get a).nonce = (st.get a).nonce ∧
      ((R.after tok st t).get a).balance = (st.get a).balance := by
  by_cases ha : a = tok
  · subst ha
    unfold Rule.after moved
    rw [State.setStorageValue_get_self, State.setStorageValue_get_self]
    exact ⟨rfl, rfl, rfl⟩
  · rw [after_other R tok st t ha]; exact ⟨rfl, rfl, rfl⟩

/-- A transfer among the parties keeps what the next one needs, but for the balances' own bound. -/
theorem Rule.Ready.next {R : Rule} {st : State} {tok : Address} {ps : List Address} (h : R.Ready st tok ps)
    (hne : ∀ o ∈ R.others, o.addr ≠ tok) {t : Xfer} (hs : t.src ∈ ps) (hd : t.dst ∈ ps)
    (hz : R.frozen = true → ∀ p ∈ ps, (bal (R.after tok st t) tok (R.slot p)).toNat < 2 ^ 255) :
    R.Ready (R.after tok st t) tok ps where
  code := (after_code R tok st t tok).1.trans h.code
  fixed := fun e he => by
    rw [after_self, ite_eq_right (h.apart e he _ hd), ite_eq_right (h.apart e he _ hs)]; exact h.fixed e he
  apart := h.apart
  others := fun o ho => by
    unfold Other.Holds bal
    rw [after_other R tok st t (hne o ho)]
    exact h.others o ho
  frozen := hz

theorem Rule.Ready.sub {R : Rule} {st : State} {tok : Address} {ps qs : List Address} (h : R.Ready st tok ps)
    (hq : ∀ q ∈ qs, q ∈ ps) : R.Ready st tok qs :=
  ⟨h.code, h.fixed, fun e he p hp => h.apart e he p (hq p hp), fun o ho => ⟨(h.others o ho).1, (h.others o ho).2.1,
    fun b hb p hp => (h.others o ho).2.2 b hb p (hq p hp)⟩, fun hz p hp => h.frozen hz p (hq p hp)⟩

/-! ## Transfers in order -/

/-- The transfers `ts`, in order, each its own transaction, take the accounts from `st` to `st'`: each
sender has its amount when its turn comes, and each transfer runs the token's bytes (`Rule.Ran`). -/
inductive Batch (R : Rule) (tok : Address) : State → List Xfer → State → Prop
  | nil (st : State) : Batch R tok st [] st
  | cons {st st' : State} {t : Xfer} {ts : List Xfer} : t.amt.toNat ≤ (bal st tok (R.slot t.src)).toNat →
      R.Ran tok st t → Batch R tok (R.after tok st t) ts st' → Batch R tok st (t :: ts) st'

/-- The accounts after a batch. -/
def Rule.afters (R : Rule) (tok : Address) (ts : List Xfer) (st : State) : State := ts.foldl (R.after tok) st

theorem Batch.ends {R : Rule} {tok : Address} {st st' : State} {ts : List Xfer} (h : Batch R tok st ts st') :
    st' = R.afters tok ts st := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih

/-- **A transfer between two accounts keeps what they have together**, where the recipient's balance does
not pass `2 ^ 256`. -/
theorem after_sum {R : Rule} {tok : Address} {st : State} {t : Xfer} (hle : t.amt.toNat ≤ (bal st tok (R.slot t.src)).toNat)
    (hfit : t.amt.toNat + (bal st tok (R.slot t.dst)).toNat < 2 ^ 256) (hab : R.slot t.src ≠ R.slot t.dst) :
    (bal (R.after tok st t) tok (R.slot t.src)).toNat + (bal (R.after tok st t) tok (R.slot t.dst)).toNat =
      (bal st tok (R.slot t.src)).toNat + (bal st tok (R.slot t.dst)).toNat := by
  rw [after_self, after_self, ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hab), U256.toNat_add,
    U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.2 hle)]
  have : (t.amt.toNat + (bal st tok (R.slot t.dst)).toNat) % 2 ^ 256 = t.amt.toNat + (bal st tok (R.slot t.dst)).toNat :=
    Nat.mod_eq_of_lt hfit
  show _ + (t.amt.toNat + (bal st tok (R.slot t.dst)).toNat) % 2 ^ 256 = _
  rw [this]; omega

#assert_std_axioms calls_some Batch.ends after_sum Rule.Ready.next

end Dreggference.Evm.TokenRule

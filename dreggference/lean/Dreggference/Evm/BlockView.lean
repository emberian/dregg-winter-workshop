-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StateHolds
import Dreggference.Evm.TxPlain
import Dreggference.Evm.StateInvBody
import Dsig.Tooth

/-!
# The state view and its update log

The frame access checker and the block statements share these definitions. At an account
the view records its nonce, balance and code digest. At a storage key it records the word.
-/

namespace Dreggference.Evm.BlockLog
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds
set_option autoImplicit false

/-! ## Views -/

/-- What the state trie holds of an account besides its storage: nonce, balance, code hash. -/
structure AcctW where
  nonce : Nat
  balance : Nat
  code : Raw
  deriving DecidableEq, Repr, Inhabited

def acctW (acc : Account) : AcctW := ⟨acc.nonce.toNat, acc.balance.toNat, kec acc.code.data.toList⟩

/-- The words of an empty account: no nonce, no balance, the hash of no code. -/
def emptyW : AcctW := ⟨0, 0, kec []⟩

/-- A key a block touches: an account's nonce, balance and code, or one storage slot. -/
inductive Key where
  | acct (a : Address)
  | slot (a : Address) (x : U256)
  deriving DecidableEq

/-- The account a key belongs to. -/
def Key.addr : Key → Address
  | .acct a => a
  | .slot a _ => a

/-- A key's word. -/
inductive Val where
  | acct (w : AcctW)
  | word (v : Nat)
  deriving DecidableEq

/-- What a state holds at every key. -/
def view (st : State) : Key → Val
  | .acct a => .acct (acctW (st.get a))
  | .slot a x => .word ((st.get a).storage.get x).toNat

/-- The last entry for `k`. -/
def look : List (Key × Val) → Key → Option Val
  | [], _ => none
  | e :: es, k => (look es k).or (if e.1 = k then some e.2 else none)

/-- A view updated by entries in order. -/
def upd (f : Key → Val) (ws : List (Key × Val)) : Key → Val := fun k => (look ws k).getD (f k)

theorem look_append (xs ys : List (Key × Val)) (k : Key) :
    look (xs ++ ys) k = (look ys k).or (look xs k) := by
  induction xs with
  | nil => simp [look]
  | cons x xs ih => simp only [List.cons_append, look, ih, Option.or_assoc]

theorem upd_append (f : Key → Val) (xs ys : List (Key × Val)) : upd f (xs ++ ys) = upd (upd f xs) ys := by
  funext k
  simp only [upd, look_append]
  cases look ys k <;> rfl

theorem upd_nil (f : Key → Val) : upd f [] = f := rfl

theorem look_none_of {ws : List (Key × Val)} {k : Key} (h : ∀ e ∈ ws, e.1 ≠ k) : look ws k = none := by
  induction ws with
  | nil => rfl
  | cons e es ih =>
    simp only [look, ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), Option.none_or]
    simp [h e (List.mem_cons_self ..)]

theorem look_mem {ws : List (Key × Val)} {k : Key} {v : Val} (h : look ws k = some v) : (k, v) ∈ ws := by
  induction ws with
  | nil => cases h
  | cons e es ih =>
    simp only [look] at h
    cases hl : look es k with
    | some w => rw [hl] at h; cases h; exact List.mem_cons_of_mem _ (ih hl)
    | none =>
      rw [hl, Option.none_or] at h
      split at h
      · next he => cases h; rw [← he]; exact List.mem_cons_self ..
      · cases h

/-- When a view agrees with the log's entries, it agrees after both are updated by the same
writes. -/
theorem agree_append {f : Key → Val} {cur ws : List (Key × Val)}
    (h : ∀ k v, look cur k = some v → f k = v) :
    ∀ k v, look (cur ++ ws) k = some v → upd f ws k = v := by
  intro k v hk
  rw [look_append] at hk
  unfold upd
  cases hw : look ws k with
  | some w => rw [hw] at hk; cases hk; rfl
  | none => rw [hw, Option.none_or] at hk; exact h k v hk

/-- The writes in order and the `after` entries update a view the same way when `after` has the
log's last entry at every key, and the view agrees with `before`. -/
theorem upd_after {f : Key → Val} {before ws after : List (Key × Val)}
    (hb : ∀ k v, look before k = some v → f k = v)
    (ha : ∀ k, look (before ++ ws) k = look after k) : upd f ws = upd f after := by
  funext k
  have := ha k
  rw [look_append] at this
  unfold upd
  cases hw : look ws k with
  | some w => rw [hw] at this; rw [← this]; rfl
  | none =>
    rw [hw, Option.none_or] at this
    rw [← this]
    cases hbk : look before k with
    | none => rfl
    | some v => exact hb k v hbk

/-! ## Two states with one view -/

/-- Two codes with one hash are one code, when they are among `Q` and `Q` holds no collision. -/
theorem code_eq_in {Q : List Raw} (nb : ¬ Clash Q) {c c' : ByteArray} (hq : c.data.toList ∈ Q)
    (hq' : c'.data.toList ∈ Q) (h : kec c.data.toList = kec c'.data.toList) : c = c' := by
  have he := kec_inj_in nb hq hq' h
  rcases c with ⟨d⟩; rcases c' with ⟨d'⟩
  simp only at he
  rw [Array.toList_inj.mp he]

/-- Two members of a list without a collision do not collide. -/
theorem noPair {Q : List Raw} (nb : ¬ Clash Q) {a b : Raw} (ha : a ∈ Q) (hb : b ∈ Q) : ¬ Clash [a, b] :=
  fun c => nb (c.mono fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rw [List.mem_singleton.mp hx]; exact hb)

theorem code_eq_of_kec {c c' : ByteArray} (h : kec c.data.toList = kec c'.data.toList)
    (hc : ¬ Clash [c.data.toList, c'.data.toList]) : c = c' :=
  code_eq_in hc (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h

theorem isEmpty_congr_in {Q : List Raw} (nb : ¬ Clash Q) {x y : Account} (hx : x.code.data.toList ∈ Q)
    (hy : y.code.data.toList ∈ Q) (h : acctW x = acctW y) : x.isEmpty ↔ y.isEmpty := by
  simp only [acctW, AcctW.mk.injEq] at h
  obtain ⟨hn, hb, hk⟩ := h
  exact TxEnvelope.isEmpty_iff_fields (U256.toNat_inj _ _ hb) (UInt64.toNat_inj.mp hn) (code_eq_in nb hx hy hk)

theorem isEmpty_congr {x y : Account} (h : acctW x = acctW y) (hc : ¬ Clash [x.code.data.toList, y.code.data.toList]) :
    x.isEmpty ↔ y.isEmpty :=
  isEmpty_congr_in hc (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h

/-- An account is empty exactly when its words are the empty account's, when its code and the empty
code are among `Q` and `Q` holds no collision. -/
theorem acctW_empty_iff_in {Q : List Raw} (nb : ¬ Clash Q) {x : Account} (hx : x.code.data.toList ∈ Q)
    (h0 : ([] : Raw) ∈ Q) : x.isEmpty ↔ acctW x = emptyW := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : x.code.data.toList = [] := by
      rcases x with ⟨_, _, _, ⟨d⟩⟩
      apply List.eq_nil_of_length_eq_zero
      rw [Array.length_toList]; exact h1
    simp [acctW, emptyW, h2, h3, hd]; rfl
  · intro h
    simp only [acctW, emptyW, AcctW.mk.injEq] at h
    obtain ⟨hn, hb, hk⟩ := h
    have hcode : x.code = ByteArray.empty := code_eq_in (c' := .empty) nb hx h0 hk
    refine ⟨by rw [hcode]; rfl, UInt64.toNat_inj.mp hn, U256.toNat_inj _ _ (by rw [hb]; rfl)⟩

theorem acctW_empty_iff {x : Account} (hc : ¬ Clash [x.code.data.toList, []]) : x.isEmpty ↔ acctW x = emptyW :=
  acctW_empty_iff_in hc (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- An empty account has the empty account's words. -/
theorem acctW_of_isEmpty {x : Account} (he : x.isEmpty) : acctW x = emptyW := by
  obtain ⟨h1, h2, h3⟩ := he
  have hd : x.code.data.toList = [] := by
    rcases x with ⟨_, _, _, ⟨d⟩⟩
    apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList]; exact h1
  simp [acctW, emptyW, h2, h3, hd]; rfl

theorem storageTrie_congr {S : Node} {s s' : Storage} (h : ∀ x, (s.get x).toNat = (s'.get x).toNat)
    (hS : StorageTrie S s) : StorageTrie S s' := by
  have e : ∀ x, s.get x = s'.get x := fun x => U256.toNat_inj _ _ (h x)
  refine ⟨hS.1, fun x hx => ?_, fun k hk hn => hS.2.2 k hk fun x hx => hn x (by rwa [← e x])⟩
  rw [← e x] at hx ⊢; exact hS.2.1 x hx

theorem storageRootOf_congr {s s' : Storage} {r : Raw} (h : ∀ x, (s.get x).toNat = (s'.get x).toNat)
    (hS : StorageRootOf s r) : StorageRootOf s' r := by
  obtain ⟨S, hS, rfl⟩ := hS
  exact ⟨S, storageTrie_congr h hS, rfl⟩

theorem acctHeld_congr {x y : Account} {v : Raw} (h : acctW x = acctW y)
    (hs : ∀ k, (x.storage.get k).toNat = (y.storage.get k).toNat) (hx : AcctHeld x v) : AcctHeld y v := by
  obtain ⟨r, hr, rfl⟩ := hx
  simp only [acctW, AcctW.mk.injEq] at h
  obtain ⟨hn, hb, hk⟩ := h
  exact ⟨r, storageRootOf_congr hs hr, by rw [hn, hb, hk]⟩

/-- **Two states with one view are held by the same tries**, unless two of their codes have one
Keccak-256 digest. -/
theorem holds_congr {st st' : State} (h : view st = view st') (nb : ¬ Clash (codeBytes st ++ codeBytes st'))
    {T : Node} (hT : Holds T st) : Holds T st' := by
  have hc : ∀ a, ¬ Clash [(st.get a).code.data.toList, (st'.get a).code.data.toList] := fun a =>
    noPair nb (List.mem_append_left _ (mem_codeBytes st a)) (List.mem_append_right _ (mem_codeBytes st' a))
  have ha : ∀ a, acctW (st.get a) = acctW (st'.get a) := fun a => by
    have := congrFun h (.acct a); simpa [view] using this
  have hs : ∀ a x, ((st.get a).storage.get x).toNat = ((st'.get a).storage.get x).toNat := fun a x => by
    have := congrFun h (.slot a x); simpa [view] using this
  refine ⟨hT.1, fun a he => ?_, fun a hne => ?_, fun k hk hn => hT.2.2.2 k hk fun a hne => hn a fun h' =>
    hne ((isEmpty_congr (ha a) (hc a)).mpr h')⟩
  · exact storageTrie_congr (hs a) (hT.2.1 a ((isEmpty_congr (ha a) (hc a)).mpr he))
  · have hne' : ¬ (st.get a).isEmpty := fun h' => hne ((isEmpty_congr (ha a) (hc a)).mp h')
    obtain ⟨v, hv, hav⟩ := hT.2.2.1 a hne'
    exact ⟨v, hv, acctHeld_congr (ha a) (hs a) hav⟩

#assert_std_axioms look_append upd_append upd_after holds_congr

theorem acctW_withBalance (x : Account) (v : U256) :
    acctW (x.withBalance v) = { acctW x with balance := v.toNat } := by
  simp only [acctW, Account.withBalance]

end Dreggference.Evm.BlockLog

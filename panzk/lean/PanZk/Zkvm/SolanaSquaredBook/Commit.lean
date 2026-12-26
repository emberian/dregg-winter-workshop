-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Places

/-!
# The commitment of a SolanaSquared state that the step book opens

A state is committed by three maps under one root each (`Places.mapRoot`), in which no two keys share a place: its accounts by address, the
transactions done, and what is registered. `rootOf` commits an `L2State`.

**The registry** has verifier keys, by the whole key, and the entries of mints, by the id of their asset (`regKey`): ids have 64 bits, and
one of them is one mint's (`one_mint_an_asset`). The entry of a mint is `mintReg`, which is no key's digest, so nobody has the id of a mint by registering a key of their choice.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Digests of the ledger as four words

The ledger's digests have 50 bytes. The book takes those whose last 18 are zero: Solana's addresses, and digests of 32
bytes. -/

def wide (x : Dg) : Digest := (x.d ++ x.c ++ x.b ++ x.a).setWidth 400
def nar (x : Digest) : Dg := ⟨x.extractLsb' 0 64, x.extractLsb' 64 64, x.extractLsb' 128 64, x.extractLsb' 192 64⟩

theorem nar_wide (x : Dg) : nar (wide x) = x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [nar, wide, Dg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    first
      | (simp [hi, show i < 400 by omega]; done)
      | (have h1 : ¬ 64 + i < 64 := by omega
         have h2 : 64 + i < 400 := by omega
         simp [h1, h2, hi, BitVec.getLsbD_eq_getElem hi]; done)
      | (have h1 : ¬ 128 + i < 64 := by omega
         have h2 : 128 + i < 400 := by omega
         have h3 : ¬ 128 + i - 64 < 64 := by omega
         have h4 : 128 + i - 64 - 64 = i := by omega
         simp [h1, h2, h3, h4, hi, BitVec.getLsbD_eq_getElem hi]; done)
      | (have h1 : ¬ 192 + i < 64 := by omega
         have h2 : 192 + i < 400 := by omega
         have h3 : ¬ 192 + i - 64 < 64 := by omega
         have h5 : ¬ 192 + i - 64 - 64 < 64 := by omega
         have h4 : 192 + i - 64 - 64 - 64 = i := by omega
         simp [h1, h2, h3, h4, h5, hi, BitVec.getLsbD_eq_getElem hi]; done)

theorem wide_inj {x y : Dg} (h : wide x = wide y) : x = y := by rw [← nar_wide x, h, nar_wide]

/-- The digest is of four words. -/
def Narrow (x : Digest) : Prop := x = wide (nar x)

theorem narrow_wide (x : Dg) : Narrow (wide x) := by unfold Narrow; rw [nar_wide]

/-- **The number of a key**, all of it: two keys have one number only if they are one (`slotOf_inj`). Where the tree has it is `placeOf`. -/
def slotOf (k : Dg) : Nat := k.nat
def slot (k : Digest) : Nat := slotOf (nar k)

theorem slotOf_inj {j k : Dg} (h : slotOf j = slotOf k) : j = k := Dg.nat_inj h
theorem slotOf_lt (k : Dg) : slotOf k < 2 ^ 256 := k.nat_lt
theorem dgOf_slotOf (k : Dg) : dgOf (slotOf k) = k := dgOf_nat k

theorem slot_inj {j k : Digest} (hj : Narrow j) (hk : Narrow k) (h : slot j = slot k) : j = k := by
  have : nar j = nar k := slotOf_inj h
  rw [hj, hk, this]

theorem slot_wide (k : Dg) : slot (wide k) = slotOf k := by rw [slot, nar_wide]

/-! ## Records -/

def w64 (n : Nat) : Word := BitVec.ofNat 64 n

/-- Amounts are below this, so sums and differences of two of them fit a word with its sign. -/
def lim : Nat := 2 ^ 62

/-- Balances as one block: how many entries, the lamports, the other asset and its amount. -/
def portW : Balances → Dg
  | [(_, n)] => ⟨1#64, BitVec.ofInt 64 n, 0#64, 0#64⟩
  | [(_, n), (a, m)] => ⟨2#64, BitVec.ofInt 64 n, a, BitVec.ofInt 64 m⟩
  | _ => Dg.zero

def tagPlain : Word := 5#64
def tagFloor : Word := 6#64

/-- An account of the ledger as six blocks: key; verifier key or data; kind and counters; floor; commitment; port. -/
def enc (k : Key) : Account → List Dg
  | .svm l none x => [nar k, nar x, ⟨1#64, w64 l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero]
  | .svm l (some (a, n)) x => [nar k, nar x, ⟨2#64, w64 l, a, w64 n⟩, Dg.zero, Dg.zero, Dg.zero]
  | .mint l a n x => [nar k, nar x, ⟨3#64, w64 l, a, w64 n⟩, Dg.zero, Dg.zero, Dg.zero]
  | .vk v => [nar k, nar v.vk, ⟨if v.floor.isSome then tagFloor else tagPlain, w64 v.nonce, 0#64, 0#64⟩,
      (v.floor.map nar).getD Dg.zero, nar v.commitment, portW v.port]

/-- The balances the book keeps: lamports, and one other asset. -/
inductive GoodPort : Balances → Prop where
  | none : GoodPort []
  | one (n : Nat) (h : n < lim) : GoodPort [(native, (n : Int))]
  | two (n : Nat) (a : Asset) (m : Nat) (h : n < lim) (ha : a ≠ native) (h' : m < lim) :
      GoodPort [(native, (n : Int)), (a, (m : Int))]

structure GoodVk (v : VkAccount) : Prop where
  vk : Narrow v.vk
  floor : ∀ f, v.floor = some f → Narrow f
  commitment : Narrow v.commitment
  nonce : v.nonce < 2 ^ 64
  port : GoodPort v.port

inductive GoodAcc : Account → Prop where
  | svm (l : Nat) (x : Digest) (h : l < lim) (hx : Narrow x) : GoodAcc (.svm l none x)
  | token (l : Nat) (a : Asset) (n : Nat) (x : Digest) (h : l < lim) (ha : a ≠ native) (hn : n < lim) (hx : Narrow x) :
      GoodAcc (.svm l (some (a, n)) x)
  | mint (l : Nat) (a : Asset) (n : Nat) (x : Digest) (h : l < lim) (ha : a ≠ native) (hn : n < lim) (hx : Narrow x) :
      GoodAcc (.mint l a n x)
  | vk (v : VkAccount) (h : GoodVk v) : GoodAcc (.vk v)

theorem enc_two (k : Key) (a : Account) : 2 ≤ (enc k a).length := by
  cases a with
  | svm l t x => cases t with
    | none => simp [enc]
    | some t => obtain ⟨_, _⟩ := t; simp [enc]
  | mint => simp [enc]
  | vk => simp [enc]

/-- The digest of an account's record is a value of its address. -/
theorem enc_val {k : Key} {a : Account} (h : ChainIn H Q Dg.zero (enc k a)) : Val H Q (slot k) (chain H (enc k a)) := by
  refine ⟨slotOf_lt _, enc k a, ?_, ?_, h, rfl⟩
  · rw [show slot k = slotOf (nar k) from rfl, dgOf_slotOf]
    cases a with
    | svm l t x => cases t with
      | none => rfl
      | some t => obtain ⟨_, _⟩ := t; rfl
    | mint => rfl
    | vk => rfl
  · exact enc_two k a

/-- And of any record that begins with its address. -/
theorem val_of {k : Dg} {R : List Dg} (hh : R.head? = some k) (l : 2 ≤ R.length) (h : ChainIn H Q Dg.zero R) : Val H Q (slotOf k) (chain H R) :=
  ⟨slotOf_lt _, R, by rw [dgOf_slotOf]; exact hh, l, h, rfl⟩

/-- What a leaf was where it may have had nothing. -/
theorem val_if {k : Dg} {R : List Dg} {b : Bool} (hh : R.head? = some k) (l : 2 ≤ R.length) (h : ChainIn H Q Dg.zero R) :
    (if b then chain H R else Dg.zero) = Dg.zero ∨ Val H Q (slotOf k) (if b then chain H R else Dg.zero) := by
  cases b
  · exact .inl rfl
  · exact .inr (val_of hh l h)

/-- The value of the ledger's map at the address numbered `i`. -/
def accLeaf (H : Comp) (l : Ledger) (i : Nat) : Dg :=
  match l.find? fun e => slot e.1 == i with
  | some e => chain H (enc e.1 e.2)
  | none => Dg.zero

/-- The digest a mint is registered by, and its blocks. The first word is the id of its asset. -/
def assetOfL (key : Dg) : List Dg := [key, ⟨2#64, 0#64, 0#64, 0#64⟩]
def mintOf (H : Comp) (key : Dg) : Dg := chain H (assetOfL key)

/-! ## What a set's tree keeps

An element is a digest of four words, or a mint's: that of four words with a bit beside them. -/

/-- The entry in the registry of the mint whose digest is `m`. -/
def mintReg (m : Dg) : Digest := wide m ||| 1#400 <<< 256
def isMint (x : Digest) : Bool := x.getLsbD 256

/-- Where the id `a` of an asset is in the registry. No verifier key is there: the first word of one is not zero. -/
def idKey (a : Word) : Dg := ⟨0#64, a, 0#64, 0#64⟩

/-- What an element is kept by: a digest by itself, a mint by the id of its asset. -/
def regKey (x : Digest) : Dg := if isMint x then idKey (nar x).a else nar x
def regNum (x : Digest) : Nat := slotOf (regKey x)
/-- And what is kept: the key, and the mint's digest. -/
def regL (x : Digest) : List Dg := [regKey x, if isMint x then nar x else Dg.zero]
/-- The record of the digest `x`, and of the mint `m`. -/
def elemL (x : Dg) : List Dg := [x, Dg.zero]
def mintL (m : Dg) : List Dg := [idKey m.a, m]

theorem wide_low (x : Dg) (i : Nat) (h : 256 ≤ i) : (wide x).getLsbD i = false := by
  simp only [wide, BitVec.getLsbD_setWidth]
  rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp

theorem isMint_wide (x : Dg) : isMint (wide x) = false := wide_low x 256 (Nat.le_refl _)

theorem isMint_mintReg (m : Dg) : isMint (mintReg m) = true := by
  unfold isMint mintReg
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; simp

theorem nar_mintReg (m : Dg) : nar (mintReg m) = m := by
  have low : ∀ k i : Nat, k + i < 256 → (mintReg m).getLsbD (k + i) = (wide m).getLsbD (k + i) := fun k i h => by
    unfold mintReg
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; simp [h]
  have e : nar (mintReg m) = nar (wide m) := by
    simp only [nar, Dg.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i hi
      simp only [BitVec.getElem_extractLsb']
      exact low _ i (by omega)
  rw [e, nar_wide]

theorem mintReg_inj {m n : Dg} (h : mintReg m = mintReg n) : m = n := by rw [← nar_mintReg m, h, nar_mintReg]

theorem regKey_wide (x : Dg) : regKey (wide x) = x := by simp [regKey, isMint_wide, nar_wide]
theorem regNum_wide (x : Dg) : regNum (wide x) = slotOf x := by rw [regNum, regKey_wide]
theorem regL_wide (x : Dg) : regL (wide x) = elemL x := by simp [regL, elemL, regKey_wide, isMint_wide]
theorem regKey_mint (m : Dg) : regKey (mintReg m) = idKey m.a := by simp [regKey, isMint_mintReg, nar_mintReg]
theorem regNum_mint (m : Dg) : regNum (mintReg m) = slotOf (idKey m.a) := by rw [regNum, regKey_mint]
theorem regL_mint (m : Dg) : regL (mintReg m) = mintL m := by simp [regL, mintL, regKey_mint, isMint_mintReg, nar_mintReg]

/-- An element of a set: a digest that is not zero, or a mint's. -/
inductive Elem : Digest → Prop where
  | key (x : Dg) (h : x ≠ Dg.zero) : Elem (wide x)
  | mint (m : Dg) (h : m ≠ Dg.zero) : Elem (mintReg m)

theorem regL_inj {x y : Digest} (hx : Elem x) (hy : Elem y) (h : regL x = regL y) : x = y := by
  cases hx with
  | key a ha => cases hy with
    | key b hb => rw [regL_wide, regL_wide] at h; rw [(List.cons.inj h).1]
    | mint n hn => rw [regL_wide, regL_mint] at h; simp only [elemL, mintL, List.cons.injEq, and_true] at h; exact absurd h.2.symm hn
  | mint m hm => cases hy with
    | key b hb => rw [regL_wide, regL_mint] at h; simp only [elemL, mintL, List.cons.injEq, and_true] at h; exact absurd h.2 hm
    | mint n hn => rw [regL_mint, regL_mint] at h; simp only [mintL, List.cons.injEq, and_true] at h; rw [h.2]

/-- Every mint of the ledger `l` is registered in `reg`, and its asset is the one of its entry. -/
def MintsIn (H : Comp) (Q : Asked) (reg : List Digest) (l : Ledger) : Prop :=
  ∀ e ∈ l, ∀ n b m d, e.2 = .mint n b m d →
    b = (mintOf H (nar e.1)).a ∧ mintReg (mintOf H (nar e.1)) ∈ reg ∧ ChainIn H Q Dg.zero (assetOfL (nar e.1))

theorem MintsIn.put {reg : List Digest} {l : Ledger} (h : MintsIn H Q reg l) {k : Key} {v : Account}
    (hv : ∀ n b m d, v = .mint n b m d →
      b = (mintOf H (nar k)).a ∧ mintReg (mintOf H (nar k)) ∈ reg ∧ ChainIn H Q Dg.zero (assetOfL (nar k))) :
    MintsIn H Q reg (put k v l) := by
  intro e he n b m d eq
  rcases mem_put he with rfl | he
  · exact hv n b m d eq
  · exact h e he n b m d eq

theorem MintsIn.cons {reg : List Digest} {l : Ledger} (h : MintsIn H Q reg l) (x : Digest) : MintsIn H Q (x :: reg) l :=
  fun e he n b m d eq => let ⟨a, r, q⟩ := h e he n b m d eq; ⟨a, List.mem_cons_of_mem _ r, q⟩

/-- The value of a set's map at the number `i`. -/
def setLeaf (H : Comp) (l : List Digest) (i : Nat) : Dg :=
  match l.find? fun x => regNum x == i with
  | some x => chain H (regL x)
  | none => Dg.zero

theorem setLeaf_cons (x : Digest) (l : List Digest) : setLeaf H (x :: l) = set (setLeaf H l) (regNum x) (chain H (regL x)) := by
  funext j
  unfold setLeaf set
  rw [List.find?_cons]
  by_cases h : regNum x = j
  · subst h; simp
  · have q : (regNum x == j) = false := by simp [h]
    rw [ite_eq_right (fun q => h q.symm)]; simp only [q]

theorem regL_ne (x : Digest) : regL x ≠ [] := by simp [regL]

theorem mem_of_setLeaf (nb : ¬ Broken H Q) {x : Digest} {l : List Digest} (hn : ∀ y ∈ l, Elem y) (hq : ∀ y ∈ l, ChainIn H Q Dg.zero (regL y)) (hx : Elem x)
    (qx : ChainIn H Q Dg.zero (regL x)) (h : setLeaf H l (regNum x) = chain H (regL x)) : x ∈ l := by
  unfold setLeaf at h
  split at h
  · rename_i y e
    have m := List.mem_of_find?_eq_some e
    rw [← regL_inj (hn y m) hx (chain_eq nb (hq y m) qx h)]; exact m
  · exact absurd h.symm (chain_ne_zero nb qx (regL_ne x))

theorem fresh_of_setLeaf (nb : ¬ Broken H Q) {i : Nat} {l : List Digest} (hq : ∀ y ∈ l, ChainIn H Q Dg.zero (regL y)) (h : setLeaf H l i = Dg.zero) :
    ∀ y ∈ l, regNum y ≠ i := by
  unfold setLeaf at h
  split at h
  · rename_i y e; exact absurd h (chain_ne_zero nb (hq y (List.mem_of_find?_eq_some e)) (regL_ne y))
  · rename_i e
    intro y hy q
    have := List.find?_eq_none.1 e y hy
    simp [q] at this

/-- The record of an element is a value of what it is kept by. -/
theorem entry_val {x : Digest} (h : ChainIn H Q Dg.zero (regL x)) : Val H Q (regNum x) (chain H (regL x)) :=
  val_of rfl (by simp [regL]) h

theorem get_of_leaf (nb : ¬ Broken H Q) {R : List Dg} {k : Dg} (hR : ChainIn H Q Dg.zero R) (hh : R.head? = some k) :
    ∀ {l : Ledger}, (∀ e ∈ l, Narrow e.1) → (∀ e ∈ l, ChainIn H Q Dg.zero (enc e.1 e.2)) →
      accLeaf H l (slotOf k) = chain H R → ∃ a, get (wide k) l = some a ∧ enc (wide k) a = R
  | [], _, _, h => by
    refine absurd h.symm (chain_ne_zero nb hR ?_)
    rintro rfl; cases hh
  | (j, a) :: l, hn, hc, h => by
    unfold accLeaf at h
    rw [List.find?_cons] at h
    by_cases q : slot j = slotOf k
    · simp only [q, beq_self_eq_true] at h
      have e := chain_eq nb (hc _ List.mem_cons_self) hR h
      have hj : nar j = k := by
        have : (enc j a).head? = some (nar j) := by
          cases a with
          | svm l t x => cases t with
            | none => rfl
            | some t => obtain ⟨_, _⟩ := t; rfl
          | mint => rfl
          | vk => rfl
        rw [e, hh] at this; exact (Option.some.inj this).symm
      have hw : j = wide k := by rw [← hj]; exact hn _ List.mem_cons_self
      subst hw
      exact ⟨a, by simp [get], e⟩
    · have ne : j ≠ wide k := fun e => q (by rw [e, slot_wide])
      have q' : (slot j == slotOf k) = false := by simp [q]
      simp only [q'] at h
      obtain ⟨a', g, e⟩ := get_of_leaf nb hR hh (fun e he => hn e (List.mem_cons_of_mem _ he))
        (fun e he => hc e (List.mem_cons_of_mem _ he)) h
      exact ⟨a', by simp only [get, ite_eq_right ne]; exact g, e⟩

theorem accLeaf_put {k : Key} {v : Account} : ∀ {l : Ledger}, (get k l).isSome = true → l.Pairwise (fun a b => slot a.1 ≠ slot b.1) →
    accLeaf H (put k v l) = set (accLeaf H l) (slot k) (chain H (enc k v))
  | [], h, _ => by cases h
  | (j, a) :: l, h, hp => by
    funext i
    unfold put
    by_cases e : j = k
    · subst e
      rw [ite_eq_left rfl]
      by_cases q : slot j = i
      · simp [accLeaf, set, q]
      · have q' : (slot j == i) = false := by simp [q]
        simp only [accLeaf, set, List.find?_cons, q', ite_eq_right (Ne.symm q)]
    · rw [ite_eq_right e]
      simp only [get, ite_eq_right e] at h
      have ih := congrFun (accLeaf_put (k := k) (v := v) h (List.pairwise_cons.1 hp).2) i
      simp only [accLeaf, set] at ih
      simp only [accLeaf, set, List.find?_cons]
      by_cases q : slot j = i
      · obtain ⟨x, gx⟩ := Option.isSome_iff_exists.1 h
        have mk : ∀ {l : Ledger}, get k l = some x → (k, x) ∈ l := by
          intro l
          induction l with
          | nil => intro g; cases g
          | cons y l ih =>
            obtain ⟨m, b⟩ := y
            intro g
            unfold get at g
            split at g
            · rename_i s; subst s; cases g; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih g)
        have ne := (List.pairwise_cons.1 hp).1 _ (mk gx)
        simp only [q, beq_self_eq_true]
        rw [ite_eq_right (fun s => ne (q.trans s))]
      · have q' : (slot j == i) = false := by simp [q]
        simp only [q']; exact ih

theorem put_slots {k : Key} {v : Account} : ∀ {l : Ledger}, (get k l).isSome = true → l.Pairwise (fun a b => slot a.1 ≠ slot b.1) →
    (put k v l).Pairwise (fun a b => slot a.1 ≠ slot b.1)
  | [], h, _ => by cases h
  | (j, a) :: l, h, hp => by
    unfold put
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hp
    by_cases e : j = k
    · subst e; rw [ite_eq_left rfl]; exact List.pairwise_cons.2 ⟨h₁, h₂⟩
    · rw [ite_eq_right e]
      simp only [get, ite_eq_right e] at h
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, put_slots h h₂⟩
      rcases mem_put hx with rfl | hx
      · obtain ⟨y, gy⟩ := Option.isSome_iff_exists.1 h
        have : ∃ z, (k, z) ∈ l := by
          clear h₁ h₂ hp h hx
          induction l with
          | nil => cases gy
          | cons z l ih =>
            obtain ⟨m, b⟩ := z
            unfold get at gy
            split at gy
            · rename_i s; subst s; exact ⟨b, List.mem_cons_self⟩
            · obtain ⟨z, hz⟩ := ih gy; exact ⟨z, List.mem_cons_of_mem _ hz⟩
        obtain ⟨z, hz⟩ := this
        exact h₁ (k, z) hz
      · exact h₁ _ hx

/-- What the map has at the address of an account that is there. -/
theorem accLeaf_get {k : Key} {a : Account} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → get k l = some a → accLeaf H l (slot k) = chain H (enc k a)
  | (j, b) :: l, p, g => by
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 p
    unfold accLeaf
    rw [List.find?_cons]
    unfold get at g
    by_cases e : j = k
    · subst e; rw [ite_eq_left rfl] at g; cases g; simp
    · rw [ite_eq_right e] at g
      have m : (k, a) ∈ l := by
        clear p p₁ p₂ e
        induction l with
        | nil => cases g
        | cons y l ih =>
          obtain ⟨m, b⟩ := y
          unfold get at g
          split at g
          · rename_i s; subst s; cases g; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih g)
      rw [show (slot j == slot k) = false by simpa using p₁ _ m]
      exact accLeaf_get p₂ g

theorem get_ne_none {k : Key} {a : Account} : ∀ {l : Ledger}, (k, a) ∈ l → get k l ≠ none
  | (j, b) :: l, m => by
    unfold get
    split
    · simp
    · rename_i ne
      rcases List.mem_cons.1 m with e | m
      · exact absurd (congrArg Prod.fst e).symm ne
      · exact get_ne_none m

/-- One element is kept by one key. -/
theorem one_by_key {l : List Digest} (p : l.Pairwise fun a b => regNum a ≠ regNum b) {x y : Digest} (hx : x ∈ l) (hy : y ∈ l) (e : regNum x = regNum y) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd e (p₁ _ hy')
    · exact absurd e.symm (p₁ _ hx')
    · exact ih p₂ hx' hy'

/-! ## The state -/

def vaultW : Balances → Word
  | [(_, n)] => BitVec.ofInt 64 n
  | _ => 0#64

/-- The hashes of a header (`SolanaSquared.Commit`), by the maps of this file. -/
noncomputable def commit (H : Comp) : Commit where
  accounts x := wide (chain H [mapRoot H (accLeaf H x.1), mapRoot H (setLeaf H x.2.2.2), ⟨w64 x.2.1, w64 x.2.2.1, 0#64, 0#64⟩])
  registry r := wide (mapRoot H (setLeaf H r))

/-- The four words a statement holds of a header. -/
def headerRoot (H : Comp) (h : Header) : Dg :=
  chain H [nar h.accountTreeRoot, nar h.vkRegistryRoot, ⟨vaultW h.l1BridgeVaultBalances, w64 h.slot, w64 h.dreggBondPool, 0#64⟩]

noncomputable def rootOf (H : Comp) (s : L2State) : Dg := headerRoot H (header (commit H) s)

structure GoodLedger (l : Ledger) : Prop where
  keys : ∀ e ∈ l, Narrow e.1
  accounts : ∀ e ∈ l, GoodAcc e.2
  slots : l.Pairwise fun a b => slot a.1 ≠ slot b.1

/-- A set of digests a tree keeps: none of them zero, no two kept by one key. -/
structure GoodSet (l : List Digest) : Prop where
  all : ∀ x ∈ l, Elem x
  slots : l.Pairwise fun a b => regNum a ≠ regNum b

/-- The states the book keeps. -/
structure Good (s : L2State) : Prop where
  ledger : GoodLedger s.accounts
  done : GoodSet s.done
  registry : GoodSet s.registry
  vault : ∃ v : Nat, v < lim ∧ s.vault = [(native, (v : Int))]
  fees : s.fees < lim
  inbox : s.inbox < 2 ^ 64
  slot : s.slot < 2 ^ 64
  bond : s.bondPool < 2 ^ 64

/-- The blocks of the ledger's part of the commitment were asked. -/
structure LedgerIn (H : Comp) (Q : Asked) (l : Ledger) : Prop where
  tree : WholeIn H Q (accLeaf H l)
  records : ∀ e ∈ l, ChainIn H Q Dg.zero (enc e.1 e.2)

/-- And those of a set's. -/
structure SetIn (H : Comp) (Q : Asked) (l : List Digest) : Prop where
  tree : WholeIn H Q (setLeaf H l)
  records : ∀ x ∈ l, ChainIn H Q Dg.zero (regL x)

/-- The blocks of the state's trees were asked, and its mints are registered. -/
structure StateIn (H : Comp) (Q : Asked) (s : L2State) : Prop where
  ledger : LedgerIn H Q s.accounts
  done : SetIn H Q s.done
  registry : SetIn H Q s.registry
  mints : MintsIn H Q s.registry s.accounts

/-- **One mint an asset**: two mints of a ledger whose asset has one id are one mint. Nothing is assumed of 64-bit ids: the
registry keeps an entry by its asset's id. -/
theorem one_mint_an_asset (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s) {k k' : Key} {n n' m m' : Nat} {b : Asset}
    {d d' : Digest} (h : (k, .mint n b m d) ∈ s.accounts) (h' : (k', .mint n' b m' d') ∈ s.accounts) : k = k' := by
  obtain ⟨e, r, q⟩ := w.mints _ h _ _ _ _ rfl
  obtain ⟨e', r', q'⟩ := w.mints _ h' _ _ _ _ rfl
  have t := mintReg_inj (one_by_key g.registry.slots r r' (by rw [regNum_mint, regNum_mint, ← e, ← e']))
  have k0 := (List.cons.inj (chain_eq nb q q' t)).1
  exact (g.ledger.keys _ h).trans ((congrArg wide k0).trans (g.ledger.keys _ h').symm)

/-- The blocks from the trees' roots up to the state's root were asked. -/
def RootIn (H : Comp) (Q : Asked) (s : L2State) : Prop :=
  ChainIn H Q Dg.zero [mapRoot H (accLeaf H s.accounts), mapRoot H (setLeaf H s.done), ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩] ∧
    ChainIn H Q Dg.zero [nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩]

#assert_std_axioms nar_wide enc_val entry_val regL_inj get_of_leaf accLeaf_put put_slots mem_of_setLeaf fresh_of_setLeaf
  one_mint_an_asset

end PanZk.Zkvm.SolanaSquared.Book

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import Dsig.Tactics.StdAxioms

/-!
# The commitment of a SolanaSquared state that the step book opens

`H` compresses two digests of four words into one. A list of digests is committed by `chain`, a set of records by a
binary tree of depth `depth` in which a record's place is the low bits of its key (`slot`): an absent place holds the
zero digest. `rootOf` commits an `L2State`.

`Broken H Q`: among the blocks `Q` that were hashed, two different ones have one digest, or one has the zero digest.
`Q` is a parameter: the blocks of one proof and of one state's own commitment are enough (`StateIn`), so `Broken` is a
collision that can be written down, not the existence of one.

* `chain_inj`: chains with one digest are of one list, or `Broken`.
* `path_opens`: a path from a value to the root of a tree shows the tree's own value there, and the same siblings
  carry any other value to the root of the tree with that value put there; or `Broken`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

abbrev Word := BitVec 64

/-- Four words: a digest, or a block of a record. -/
@[ext] structure Dg where
  a : Word
  b : Word
  c : Word
  d : Word
  deriving DecidableEq, Repr

def Dg.zero : Dg := ⟨0#64, 0#64, 0#64, 0#64⟩
def Dg.words (x : Dg) : List Word := [x.a, x.b, x.c, x.d]

/-- The compression function, and which blocks were given to it. -/
abbrev Comp := Dg → Dg → Dg
abbrev Asked := Dg → Dg → Prop

def Clash (H : Comp) (Q : Asked) : Prop := ∃ a b c d, Q a b ∧ Q c d ∧ (a, b) ≠ (c, d) ∧ H a b = H c d
def ZeroBlock (H : Comp) (Q : Asked) : Prop := ∃ a b, Q a b ∧ H a b = Dg.zero

/-- The blocks `Q` hold a collision, or a block with the zero digest. -/
def Broken (H : Comp) (Q : Asked) : Prop := Clash H Q ∨ ZeroBlock H Q

variable {H : Comp} {Q : Asked}

theorem block_inj (nb : ¬ Broken H Q) {a b c d : Dg} (h₁ : Q a b) (h₂ : Q c d) (e : H a b = H c d) : a = c ∧ b = d := by
  by_cases h : (a, b) = (c, d)
  · exact Prod.mk.inj h
  · exact absurd (.inl ⟨a, b, c, d, h₁, h₂, h, e⟩) nb

theorem block_ne_zero (nb : ¬ Broken H Q) {a b : Dg} (h : Q a b) : H a b ≠ Dg.zero := fun e => nb (.inr ⟨a, b, h, e⟩)

/-- Any queried block pair hashing to `Dg.zero` breaks `Q` via `ZeroBlock`. -/
theorem broken_of_zeroBlock (H : Comp) (a b : Dg) (hz : H a b = Dg.zero) :
    Broken H (fun x y => x = a ∧ y = b) :=
  .inr ⟨a, b, ⟨rfl, rfl⟩, hz⟩

/-! ## Lists -/

def chainFrom (H : Comp) (x : Dg) (l : List Dg) : Dg := l.foldl H x

/-- The digest of a list of digests. -/
def chain (H : Comp) (l : List Dg) : Dg := chainFrom H Dg.zero l

/-- The blocks of `chainFrom` were asked. -/
def ChainIn (H : Comp) (Q : Asked) : Dg → List Dg → Prop
  | _, [] => True
  | x, y :: l => Q x y ∧ ChainIn H Q (H x y) l

theorem chainFrom_append (x : Dg) (l m : List Dg) : chainFrom H x (l ++ m) = chainFrom H (chainFrom H x l) m :=
  List.foldl_append ..

theorem ChainIn.append {x : Dg} : ∀ {l m : List Dg}, ChainIn H Q x (l ++ m) ↔ ChainIn H Q x l ∧ ChainIn H Q (chainFrom H x l) m
  | [], m => by simp [ChainIn, chainFrom]
  | y :: l, m => by simp only [List.cons_append, ChainIn, ChainIn.append, and_assoc]; rfl

theorem chain_inj (nb : ¬ Broken H Q) : ∀ (n : Nat) {l m : List Dg}, l.length ≤ n → ChainIn H Q Dg.zero l → ChainIn H Q Dg.zero m →
    chain H l = chain H m → l = m := by
  intro n
  induction n with
  | zero =>
    intro l m hn hl hm e
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    rcases List.eq_nil_or_concat m with rfl | ⟨m', y, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hm e
      simp only [chain, chainFrom_append] at e
      exact absurd e.symm (block_ne_zero nb (ChainIn.append.1 hm).2.1)
  | succ n ih =>
    intro l m hn hl hm e
    rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩ <;> rcases List.eq_nil_or_concat m with rfl | ⟨m', y, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hm e
      simp only [chain, chainFrom_append] at e
      exact absurd e.symm (block_ne_zero nb (ChainIn.append.1 hm).2.1)
    · rw [List.concat_eq_append] at hl e
      simp only [chain, chainFrom_append] at e
      exact absurd e (block_ne_zero nb (ChainIn.append.1 hl).2.1)
    · simp only [List.concat_eq_append] at hl hm hn e ⊢
      simp only [chain, chainFrom_append] at e
      obtain ⟨hl₁, hl₂⟩ := ChainIn.append.1 hl
      obtain ⟨hm₁, hm₂⟩ := ChainIn.append.1 hm
      obtain ⟨e₁, rfl⟩ := block_inj nb hl₂.1 hm₂.1 e
      rw [ih (by simp only [List.length_append, List.length_singleton] at hn; omega) hl₁ hm₁ e₁]

theorem chain_eq (nb : ¬ Broken H Q) {l m : List Dg} (hl : ChainIn H Q Dg.zero l) (hm : ChainIn H Q Dg.zero m)
    (e : chain H l = chain H m) : l = m := chain_inj nb l.length (Nat.le_refl _) hl hm e

theorem chain_ne_zero (nb : ¬ Broken H Q) {l : List Dg} (hl : ChainIn H Q Dg.zero l) (ne : l ≠ []) : chain H l ≠ Dg.zero :=
  fun e => ne (chain_eq (m := []) nb hl trivial e)

/-! ## Trees -/

/-- The level above the leaves `f`. -/
def up (H : Comp) (f : Nat → Dg) : Nat → Dg := fun i => H (f (2 * i)) (f (2 * i + 1))

/-- The root of the tree of depth `n` over the leaves `f 0 .. f (2^n - 1)`. -/
def treeRoot (H : Comp) : Nat → (Nat → Dg) → Dg
  | 0, f => f 0
  | n + 1, f => treeRoot H n (up H f)

/-- The blocks of the tree were asked. -/
def TreeIn (H : Comp) (Q : Asked) : Nat → (Nat → Dg) → Prop
  | 0, _ => True
  | n + 1, f => (∀ i, i < 2 ^ n → Q (f (2 * i)) (f (2 * i + 1))) ∧ TreeIn H Q n (up H f)

/-- `siblings` take the value `v` at leaf `i` to `r`, by blocks that were asked. -/
def Path (H : Comp) (Q : Asked) : List Dg → Nat → Dg → Dg → Prop
  | [], i, v, r => i = 0 ∧ v = r
  | s :: l, i, v, r =>
    if i % 2 = 1 then Q s v ∧ Path H Q l (i / 2) (H s v) r else Q v s ∧ Path H Q l (i / 2) (H v s) r

def set (f : Nat → Dg) (i : Nat) (v : Dg) : Nat → Dg := fun j => if j = i then v else f j

theorem up_set (f : Nat → Dg) (i : Nat) (v : Dg) :
    up H (set f i v) = set (up H f) (i / 2) (if i % 2 = 1 then H (f (i - 1)) v else H v (f (i + 1))) := by
  funext j
  unfold up set
  by_cases h : j = i / 2
  · subst h
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · rw [ite_eq_left (show 2 * (i / 2) = i by omega), ite_eq_right (show ¬ 2 * (i / 2) + 1 = i by omega), ite_eq_left rfl,
        ite_eq_right (show ¬ i % 2 = 1 by omega), show 2 * (i / 2) + 1 = i + 1 by omega]
    · rw [ite_eq_right (show ¬ 2 * (i / 2) = i by omega), ite_eq_left (show 2 * (i / 2) + 1 = i by omega), ite_eq_left rfl,
        ite_eq_left m, show 2 * (i / 2) = i - 1 by omega]
  · rw [ite_eq_right (show ¬ 2 * j = i by omega), ite_eq_right (show ¬ 2 * j + 1 = i by omega), ite_eq_right h]

/-- **A path opens the tree, and writes it.** -/
theorem path_opens (nb : ¬ Broken H Q) : ∀ {l : List Dg} {i : Nat} {f : Nat → Dg} {v w r r' : Dg},
    TreeIn H Q l.length f → Path H Q l i v r → Path H Q l i w r' → r = treeRoot H l.length f →
      i < 2 ^ l.length ∧ v = f i ∧ r' = treeRoot H l.length (set f i w) ∧ TreeIn H Q l.length (set f i w)
  | [], i, f, v, w, r, r', _, ⟨hi, hv⟩, ⟨_, hw⟩, e => by
    subst hi hv hw
    exact ⟨by simp, e, by simp [treeRoot, set], trivial⟩
  | s :: l, i, f, v, w, r, r', ⟨ht, hu⟩, hp, hp', e => by
    simp only [Path] at hp hp'
    by_cases m : i % 2 = 1
    · rw [ite_eq_left m] at hp hp'
      obtain ⟨hi, hv, hr, hn⟩ := path_opens nb hu hp.2 hp'.2 e
      have hj : i / 2 < 2 ^ l.length := hi
      obtain ⟨es, ev⟩ := block_inj nb hp.1 (ht _ hj) hv
      rw [show 2 * (i / 2) = i - 1 by omega] at es
      rw [show 2 * (i / 2) + 1 = i by omega] at ev
      subst es
      have hs : set (up H f) (i / 2) (H (f (i - 1)) w) = up H (set f i w) := by rw [up_set, ite_eq_left m]
      rw [hs] at hr hn
      refine ⟨by rw [List.length_cons, Nat.pow_succ]; omega, ev, hr, fun j hj' => ?_, hn⟩
      by_cases q : j = i / 2
      · subst q
        simp only [set, ite_eq_right (show ¬ 2 * (i / 2) = i by omega), ite_eq_left (show 2 * (i / 2) + 1 = i by omega)]
        rw [show 2 * (i / 2) = i - 1 by omega]; exact hp'.1
      · simp only [set, ite_eq_right (show ¬ 2 * j = i by omega), ite_eq_right (show ¬ 2 * j + 1 = i by omega)]; exact ht j hj'
    · rw [ite_eq_right m] at hp hp'
      obtain ⟨hi, hv, hr, hn⟩ := path_opens nb hu hp.2 hp'.2 e
      have hj : i / 2 < 2 ^ l.length := hi
      obtain ⟨ev, es⟩ := block_inj nb hp.1 (ht _ hj) hv
      rw [show 2 * (i / 2) = i by omega] at ev
      rw [show 2 * (i / 2) + 1 = i + 1 by omega] at es
      subst es
      have hs : set (up H f) (i / 2) (H w (f (i + 1))) = up H (set f i w) := by rw [up_set, ite_eq_right m]
      rw [hs] at hr hn
      refine ⟨by rw [List.length_cons, Nat.pow_succ]; omega, ev, hr, fun j hj' => ?_, hn⟩
      by_cases q : j = i / 2
      · subst q
        simp only [set, ite_eq_left (show 2 * (i / 2) = i by omega), ite_eq_right (show ¬ 2 * (i / 2) + 1 = i by omega)]
        rw [show 2 * (i / 2) + 1 = i + 1 by omega]; exact hp'.1
      · simp only [set, ite_eq_right (show ¬ 2 * j = i by omega), ite_eq_right (show ¬ 2 * j + 1 = i by omega)]; exact ht j hj'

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

/-- The place of a key: its low `depth` bits. -/
def depth : Nat := 32
def slotOf (k : Dg) : Nat := k.a.toNat % 2 ^ depth
def slot (k : Digest) : Nat := slotOf (nar k)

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

/-- The leaf of the ledger's tree at place `i`. -/
def accLeaf (H : Comp) (l : Ledger) (i : Nat) : Dg :=
  match l.find? fun e => slot e.1 == i with
  | some e => chain H (enc e.1 e.2)
  | none => Dg.zero

/-- The entry a mint is registered by, and its blocks. The first word is the id of its asset, and the entry's place in the
registry is the low bits of that word: while one mint is registered no other can be whose asset has its id. -/
def assetOfL (key : Dg) : List Dg := [key, ⟨2#64, 0#64, 0#64, 0#64⟩]
def mintOf (H : Comp) (key : Dg) : Dg := chain H (assetOfL key)

/-- Every mint of the ledger `l` is registered in `reg`, and its asset is the one of its entry. -/
def MintsIn (H : Comp) (Q : Asked) (reg : List Digest) (l : Ledger) : Prop :=
  ∀ e ∈ l, ∀ n b m d, e.2 = .mint n b m d →
    b = (mintOf H (nar e.1)).a ∧ wide (mintOf H (nar e.1)) ∈ reg ∧ ChainIn H Q Dg.zero (assetOfL (nar e.1))

theorem MintsIn.put {reg : List Digest} {l : Ledger} (h : MintsIn H Q reg l) {k : Key} {v : Account}
    (hv : ∀ n b m d, v = .mint n b m d →
      b = (mintOf H (nar k)).a ∧ wide (mintOf H (nar k)) ∈ reg ∧ ChainIn H Q Dg.zero (assetOfL (nar k))) :
    MintsIn H Q reg (put k v l) := by
  intro e he n b m d eq
  rcases mem_put he with rfl | he
  · exact hv n b m d eq
  · exact h e he n b m d eq

theorem MintsIn.cons {reg : List Digest} {l : Ledger} (h : MintsIn H Q reg l) (x : Digest) : MintsIn H Q (x :: reg) l :=
  fun e he n b m d eq => let ⟨a, r, q⟩ := h e he n b m d eq; ⟨a, List.mem_cons_of_mem _ r, q⟩

/-- The leaf of a set of digests at place `i`. -/
def setLeaf (l : List Digest) (i : Nat) : Dg :=
  match l.find? fun x => slot x == i with
  | some x => nar x
  | none => Dg.zero

theorem setLeaf_cons (x : Digest) (l : List Digest) : setLeaf (x :: l) = set (setLeaf l) (slot x) (nar x) := by
  funext j
  unfold setLeaf set
  rw [List.find?_cons]
  by_cases h : slot x = j
  · subst h; simp
  · have q : (slot x == j) = false := by simp [h]
    rw [ite_eq_right (fun q => h q.symm)]; simp only [q]

theorem mem_of_setLeaf {x : Dg} {l : List Digest} (hn : ∀ y ∈ l, Narrow y) (hx : x ≠ Dg.zero) (h : setLeaf l (slotOf x) = x) :
    wide x ∈ l := by
  unfold setLeaf at h
  split at h
  · rename_i y e
    have m := List.mem_of_find?_eq_some e
    rw [← h, ← hn y m]; exact m
  · exact absurd h.symm hx

theorem fresh_of_setLeaf {x : Dg} {l : List Digest} (hz : ∀ y ∈ l, nar y ≠ Dg.zero) (h : setLeaf l (slotOf x) = Dg.zero) :
    ∀ y ∈ l, slot y ≠ slotOf x := by
  unfold setLeaf at h
  split at h
  · rename_i y e; exact absurd h (hz y (List.mem_of_find?_eq_some e))
  · rename_i e
    intro y hy q
    have := List.find?_eq_none.1 e y hy
    simp [q] at this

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

/-! ## The state -/

def vaultW : Balances → Word
  | [(_, n)] => BitVec.ofInt 64 n
  | _ => 0#64

/-- The hashes of a header (`SolanaSquared.Commit`), by the trees of this file. -/
def commit (H : Comp) : Commit where
  accounts x := wide (chain H [treeRoot H depth (accLeaf H x.1), treeRoot H depth (setLeaf x.2.2.2), ⟨w64 x.2.1, w64 x.2.2.1, 0#64, 0#64⟩])
  registry r := wide (treeRoot H depth (setLeaf r))

/-- The four words a statement holds of a header. -/
def headerRoot (H : Comp) (h : Header) : Dg :=
  chain H [nar h.accountTreeRoot, nar h.vkRegistryRoot, ⟨vaultW h.l1BridgeVaultBalances, w64 h.slot, w64 h.dreggBondPool, 0#64⟩]

def rootOf (H : Comp) (s : L2State) : Dg := headerRoot H (header (commit H) s)

structure GoodLedger (l : Ledger) : Prop where
  keys : ∀ e ∈ l, Narrow e.1
  accounts : ∀ e ∈ l, GoodAcc e.2
  slots : l.Pairwise fun a b => slot a.1 ≠ slot b.1

/-- A set of digests a tree keeps: none of them zero, no two at one place. -/
structure GoodSet (l : List Digest) : Prop where
  all : ∀ x ∈ l, Narrow x ∧ nar x ≠ Dg.zero
  slots : l.Pairwise fun a b => slot a ≠ slot b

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
  tree : TreeIn H Q depth (accLeaf H l)
  records : ∀ e ∈ l, ChainIn H Q Dg.zero (enc e.1 e.2)

/-- The blocks of the state's trees were asked, and its mints are registered. -/
structure StateIn (H : Comp) (Q : Asked) (s : L2State) : Prop where
  ledger : LedgerIn H Q s.accounts
  done : TreeIn H Q depth (setLeaf s.done)
  registry : TreeIn H Q depth (setLeaf s.registry)
  mints : MintsIn H Q s.registry s.accounts

/-- **One mint an asset**: two mints of a ledger whose asset has one id are one mint. Nothing is assumed of 64-bit ids: the
registry has one place for both entries. -/
theorem one_mint_an_asset (nb : ¬ Broken H Q) {s : L2State} (g : Good s) (w : StateIn H Q s) {k k' : Key} {n n' m m' : Nat} {b : Asset}
    {d d' : Digest} (h : (k, .mint n b m d) ∈ s.accounts) (h' : (k', .mint n' b m' d') ∈ s.accounts) : k = k' := by
  obtain ⟨e, r, q⟩ := w.mints _ h _ _ _ _ rfl
  obtain ⟨e', r', q'⟩ := w.mints _ h' _ _ _ _ rfl
  have place : slot (wide (mintOf H (nar k))) = slot (wide (mintOf H (nar k'))) := by
    rw [slot_wide, slot_wide, slotOf, slotOf, ← e, ← e']
  have same : ∀ {l : List Digest}, l.Pairwise (fun a b => slot a ≠ slot b) → ∀ {x y}, x ∈ l → y ∈ l → slot x = slot y → x = y := by
    intro l
    induction l with
    | nil => intro _ x _ hx; cases hx
    | cons z l ih =>
      intro p x y hx hy e
      obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 p
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · rfl
      · exact absurd e (p₁ _ hy')
      · exact absurd e.symm (p₁ _ hx')
      · exact ih p₂ hx' hy' e
  have t := wide_inj (same g.registry.slots r r' place)
  have k0 := (List.cons.inj (chain_eq nb q q' t)).1
  exact (g.ledger.keys _ h).trans ((congrArg wide k0).trans (g.ledger.keys _ h').symm)

/-- The blocks from the trees' roots up to the state's root were asked. -/
def RootIn (H : Comp) (Q : Asked) (s : L2State) : Prop :=
  ChainIn H Q Dg.zero [treeRoot H depth (accLeaf H s.accounts), treeRoot H depth (setLeaf s.done), ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩] ∧
    ChainIn H Q Dg.zero [nar (header (commit H) s).accountTreeRoot, treeRoot H depth (setLeaf s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩]

#assert_std_axioms broken_of_zeroBlock chain_inj path_opens nar_wide get_of_leaf accLeaf_put put_slots mem_of_setLeaf fresh_of_setLeaf
  one_mint_an_asset

end PanZk.Zkvm.SolanaSquared.Book

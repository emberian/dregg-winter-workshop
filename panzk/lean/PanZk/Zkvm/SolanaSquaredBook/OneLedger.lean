-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ChildIdentity
import PanZk.Zkvm.SolanaSquaredBook.Closed

/-!
# A node signs for the ledger that its network is

The name of a ledger (`nameOf`, Rust `step::instance_of`) is a hash of who it is above, for a network its vault, and of the digest of the step book. A program computes it from the book it was built
with. So a program built with another book has another name for the same vault: what it asks owners to sign, no owner of the network has signed, and what it proves, the vault does not take.

A node therefore begins on a network only where the name that it computes is the network's (`Began`; Rust `NetworkManifest::step_chain`, asked before anything is opened, and `l1::is_opened_for`, against
what the vault holds).

* `began_on_one_book`: all who begin on a network have one book. Otherwise their two books are two texts that the hash gives one name, and the statement has them.
* `signs_for_the_vaults_ledger`: a leg that such a node takes, makes or proves is a leg of the ledger that the vault holds the name of, and of no other.
* `another_book_is_another_ledger`: without the comparison it is not so: a program with another book asks for another digest at every leg, whatever the leg is.
* `a_vault_is_of_one_code`: a vault that takes its committee's word holds no name. But its address is of its namespace, and that of the ledger's code. Whoever signs a header, which names the
  vault, signs for one code.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## The bytes of a name -/

theorem halves {j k : Nat} (jk : j + k = 64) {x x' y y' : Word} (e : x >>> j ^^^ y <<< k = x' >>> j ^^^ y' <<< k) : x >>> j = x' >>> j ∧ y <<< k = y' <<< k := by
  have b := fun i => congrArg (·.getLsbD i) e
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft] at b
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> have t := b i <;>
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  · by_cases h : i < k
    · simpa [h] using t
    · rw [BitVec.getLsbD_of_ge x _ (by omega), BitVec.getLsbD_of_ge x' _ (by omega)]
  · by_cases h : i < k
    · simp [h]
    · rw [BitVec.getLsbD_of_ge x _ (by omega), BitVec.getLsbD_of_ge x' _ (by omega)] at t
      simpa using t

theorem whole {j k : Nat} (jk : j + k = 64) {x x' : Word} (l : x <<< k = x' <<< k) (r : x >>> j = x' >>> j) : x = x' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < j
  · have t := congrArg (·.getLsbD (i + k)) l
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft] at t
    simpa only [show i + k < 64 by omega, show ¬ i + k < k by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel] using t
  · have t := congrArg (·.getLsbD (i - j)) r
    simpa [BitVec.getLsbD_ushiftRight, show j + (i - j) = i by omega] using t

theorem spill_length (k j : Nat) : ∀ (x : Word) (l : List Word), (spill k j x l).length = l.length
  | _, [] => rfl
  | _, y :: l => congrArg (· + 1) (spill_length k j y l)

/-- Words moved over by some bits, with what is left of the last, are of one list. -/
theorem spill_inj {j k : Nat} (jk : j + k = 64) : ∀ {l l' : List Word} {x x' : Word}, l.length = l'.length → x <<< k = x' <<< k → spill k j x l = spill k j x' l' →
    l.getLastD x >>> j = l'.getLastD x' >>> j → x = x' ∧ l = l'
  | [], [], _, _, _, low, _, last => ⟨whole jk low last, rfl⟩
  | y :: l, y' :: l', x, x', n, low, e, last => by
    simp only [spill, List.cons.injEq] at e
    obtain ⟨hx, hy⟩ := halves jk e.1
    obtain ⟨ey, el⟩ := spill_inj jk (Nat.succ.inj n) hy e.2 (by simpa only [List.getLastD_cons] using last)
    exact ⟨whole jk low hx, by rw [ey, el]⟩

theorem xor_out {a b c : Word} (e : a ^^^ c = b ^^^ c) : a = b := by
  have t := congrArg (· ^^^ c) e
  simpa [BitVec.xor_assoc] using t

/-- **The bytes that a ledger is named by are of one identity and one book.** -/
theorem instanceBlocks_inj {id id' : D50} {book book' : List Word} (n : book.length = 6) (n' : book'.length = 6)
    (e : instanceBlocks id book = instanceBlocks id' book') : id = id' ∧ book = book' := by
  unfold instanceBlocks at e
  have e := (List.append_inj_left' (List.append_inj_left' e rfl) rfl)
  have ⟨e, last⟩ := List.append_inj' e rfl
  have ⟨e, books⟩ := List.append_inj' e (by simp only [spill_length, n, n'])
  have ⟨e, over⟩ := List.append_inj' e rfl
  have ids := List.append_cancel_left e
  have i := spill_inj (j := 8) (k := 56) rfl (l := id.words) (l' := id'.words) rfl rfl ids (xor_out (List.cons.inj over).1)
  have b := spill_inj (j := 56) (k := 8) rfl (n.trans n'.symm) rfl books (by
    match book, book', n, n' with
    | [_, _, _, _, _, _], [_, _, _, _, _, _], _, _ => exact xor_out (List.cons.inj last).1)
  refine ⟨?_, b.2⟩
  have t := i.2
  simp only [D50.words, List.cons.injEq, and_true] at t
  obtain ⟨a, b, c, d, e, f, g⟩ := t
  cases id
  cases id'
  simp_all

/-! ## Nodes -/

/-- What a program that has the step book `book` calls the ledger of the vault `vault` (`step::instance_of`). -/
def nameOf (P : Permutation) (vault : D50) (book : List Word) : Dg := headDg (twoBlocks P (instanceBlocks vault book))

/-- Two texts that the hash gives one name. -/
def NameClash (P : Permutation) (x y : List Word) : Prop := x ≠ y ∧ headDg (twoBlocks P x) = headDg (twoBlocks P y)

/-- **A node of the program with `book` has begun** on the network at `vault`, whose ledger is `named`. -/
structure Began (P : Permutation) (vault : D50) (named : Dg) (book : List Word) : Prop where
  size : book.length = 6
  compared : nameOf P vault book = named

variable {H : Comp} {Q : Asked} {P : Permutation}

/-- **Who begins on a network has its book.** The first may be who made the network, for the name is what that program computed. -/
theorem began_on_one_book {vault : D50} {named : Dg} {book book' : List Word} (a : Began P vault named book) (b : Began P vault named book') :
    book = book' ∨ NameClash P (instanceBlocks vault book) (instanceBlocks vault book') := by
  by_cases s : instanceBlocks vault book = instanceBlocks vault book'
  · exact .inl (instanceBlocks_inj a.size b.size s).2
  · exact .inr ⟨s, a.compared.trans b.compared.symm⟩

/-- **What a node signs, proves or takes is of the ledger that the vault holds.** `held` is the vault's name of its ledger. A leg with the digest of one of the node's names `held` too, whoever
wrote it: an owner's signature that the node takes was given for this ledger. -/
theorem signs_for_the_vaults_ledger (nb : ¬ Broken H Q) {vault : D50} {held : Dg} {book : List Word} (n : Began P vault held book)
    {tx tx' k k' cm cm' b b' vk vk' i : Dg} {d0 a d1 d0' a' d1' m m' t t' : Word}
    (h : ChainIn H Q Dg.zero (legOf tx k cm d0 a d1 b vk (nameOf P vault book) m t)) (h' : ChainIn H Q Dg.zero (legOf tx' k' cm' d0' a' d1' b' vk' i m' t'))
    (e : chain H (legOf tx k cm d0 a d1 b vk (nameOf P vault book) m t) = chain H (legOf tx' k' cm' d0' a' d1' b' vk' i m' t')) : i = held :=
  (leg_is_of_one_instance nb h h' e).symm.trans n.compared

/-- **A program with another book is of another ledger**, and it knows it before it signs: it has not begun. If it went on all the same, no leg that it asks for would be one that an owner of the network
signed: the two digests differ whatever the two legs are. -/
theorem another_book_is_another_ledger (nb : ¬ Broken H Q) {vault : D50} {held : Dg} {book other : List Word} (n : Began P vault held book) (size : other.length = 6) (ne : other ≠ book)
    (nc : ¬ NameClash P (instanceBlocks vault other) (instanceBlocks vault book)) :
    ¬ Began P vault held other ∧ ∀ {tx tx' k k' cm cm' b b' vk vk' : Dg} {d0 a d1 d0' a' d1' m m' t t' : Word},
      ChainIn H Q Dg.zero (legOf tx k cm d0 a d1 b vk (nameOf P vault other) m t) → ChainIn H Q Dg.zero (legOf tx' k' cm' d0' a' d1' b' vk' held m' t') →
      chain H (legOf tx k cm d0 a d1 b vk (nameOf P vault other) m t) ≠ chain H (legOf tx' k' cm' d0' a' d1' b' vk' held m' t') := by
  have no : ¬ Began P vault held other := fun o => (began_on_one_book o n).elim ne nc
  exact ⟨no, fun h h' e => no ⟨size, leg_is_of_one_instance nb h h' e⟩⟩

/-! ## A vault that holds no name -/

/-- What a vault's address is made of: `space` makes the namespace of a salt and the ledger's code (`ledger_name::namespace`), and `address` the address of the authority and the namespace
(`l1::vault_address`, for one program). -/
structure Naming (Code Authority Space Address : Type) where
  space : Word → Code → Space
  address : Authority → Space → Address

variable {Code Authority Space Address : Type}

/-- Two codes with one namespace, or two namespaces with one address, among these two vaults. -/
def Naming.Clash (N : Naming Code Authority Space Address) (a a' : Authority) (s s' : Word) (c c' : Code) : Prop :=
  ((s, c) ≠ (s', c') ∧ N.space s c = N.space s' c') ∨ ((a, N.space s c) ≠ (a', N.space s' c') ∧ N.address a (N.space s c) = N.address a' (N.space s' c'))

/-- **A vault is of one code**: a header, a deposit and an entry that name it are for that code, though L1 may take the committee's word for the batches. -/
theorem a_vault_is_of_one_code (N : Naming Code Authority Space Address) {a a' : Authority} {s s' : Word} {c c' : Code}
    (e : N.address a (N.space s c) = N.address a' (N.space s' c')) : c = c' ∨ N.Clash a a' s s' c c' := by
  by_cases one : (a, N.space s c) = (a', N.space s' c')
  · by_cases two : (s, c) = (s', c')
    · exact .inl (congrArg Prod.snd two)
    · exact .inr (.inl ⟨two, congrArg Prod.snd one⟩)
  · exact .inr (.inr ⟨one, e⟩)

#assert_std_axioms instanceBlocks_inj began_on_one_book signs_for_the_vaults_ledger another_book_is_another_ledger a_vault_is_of_one_code

end PanZk.Zkvm.SolanaSquared.Book
